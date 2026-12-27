import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s30316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886007872) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 116555346772008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 720650715021967368) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 828752501322055700) (lf 2023655) (lf 2023655))) (node (node (lf 684626317392527492) (lf 1008926172627337306) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 864788446912544912) (lf 918839882200645684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2040033) (lf 1103490771094913056) (lf 2040033) (lf 2040033)) (node (lf 3260681) (lf 792721500716531744) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 11543150636) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 1008906379203444790) (lf 17114341567) (lf 17114341567)) (node (lf 14967070879) (lf 630578719991365640) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 7305766433879904206896) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 1035940071327170636) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693645) (lf 891813890416492552) (lf 7315693645) (lf 7315693645)) (lf 3457383))) (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 1144050653250650152) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 134699569823756) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 909808493958610964) (lf 2105581) (lf 2105581))) (node (node (lf 81000834017446539126980612) (lf 112160387203096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 112157300195380) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 1103512761596231716) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 7453250307880231714852) (lf 3195157) (lf 3195157))) (node (node (lf 10182981044251920580612) (lf 13690830900) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187619047604256) (lf 8265096213702441074752) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821409) (lf 738665108095549448) (lf 17248821409) (lf 17248821409)) (node (lf 3211591) (lf 1071964470836330564) (lf 3211591) (lf 3211591))) (node (node (lf 106113677861009) (lf 868452) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 1008922871877861460) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958125) (lf 1071931485487497224) (lf 1958125) (lf 1958125)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 954857684640038923) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 9150404810258172526636) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 1103475377126588436) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388959) (lf 107764488110102) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302673) (lf 900803493190074392) (lf 1302673) (lf 1302673)) (node (lf 136901614297241) (lf 123152013983796) (lf 136901614297241) (lf 136901614297241)) (node (lf 999920078253867162) (lf 134702523875376) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244321) (lf 891802891542118436) (lf 3244321) (lf 3244321))) (node (node (lf 13745439023113) (lf 12214681654) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 918844281857867848) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 6051252706886319079432) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 11476967587) (lf 94564711235624) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 9150593986731289870426) (lf 120410416455883) (lf 120410416455883)) (node (lf 111830139851395718072385586) (lf 6272631652368769122316) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 1144019867529101376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 9371927868729675431980) (lf 16040452267) (lf 16040452267)) (node (lf 14295916741) (lf 134702925594646) (lf 14295916741) (lf 14295916741)) (node (lf 3162371) (lf 765696604417376282) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 1116976278525476888) (lf 3288473613) (lf 3288473613)) (node (lf 104466222563482) (lf 864791190724673590) (lf 104466222563482) (lf 104466222563482)) (node (lf 14832804045) (lf 134703328395332) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7305793449980110340134) (lf 3309867) (lf 3309867))) (node (node (lf 1270031589404983306) (lf 123158724870216) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 42336097181763) (lf 8043735291414593568844) (lf 42336097181763) (lf 42336097181763)) (node (lf 2040039) (lf 828753600028393480) (lf 2040039) (lf 2040039)) (lf 3162463)) (node (node (lf 88255274378863047984037892) (lf 100062672109608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344237589254090412032012) (lf 1117015860944126048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2040053) (lf 7453277316283856453644) (lf 2040053) (lf 2040053)) (lf 918817895927611416)))) (node (node (node (node (lf 548869) (lf 13690830859) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 119853479051304) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 738665113934135304) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161204) (lf 828759098391920660) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 900803498022609030) (lf 1035951068658057312) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1499315) (lf 1116998268757737524) (lf 1499315) (lf 1499315)) (node (lf 2039961) (lf 1103475378200330276) (lf 2039961) (lf 2039961)) (node (lf 3195149) (lf 909828290536620064) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 112161729380396) (lf 1812127763) (lf 1812127763)) (node (lf 12819292335) (lf 1116992771199893558) (lf 12819292335) (lf 12819292335)) (node (lf 9371954918371161129118) (lf 6124985639985762959368) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277119) (lf 8191246178216592326704) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 9371981929517390020684) (lf 56629748359235) (lf 56629748359235)) (node (lf 1941677) (lf 855758701360300040) (lf 1941677) (lf 1941677)) (lf 3457387))) (node (node (node (lf 1204363) (lf 94560953106443) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 918828887084269612) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 1103473177566429196) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007261) (lf 101165807435798) (lf 2007261) (lf 2007261))) (node (node (lf 774698310208405636) (lf 10201366552) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512780695877238806) (lf 1008922871206674484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961290) (lf 134702523793446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 792723699739787300) (lf 3227927) (lf 3227927))) (node (node (lf 954846693886673028) (lf 819252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691389089) (lf 9150539929242110165056) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 882780298318888968) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 1008894837821472912) (lf 136354877866086) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646791) (lf 116555346903124) (lf 1646791) (lf 1646791)) (node (lf 2105521) (lf 891789696731103244) (lf 2105521) (lf 2105521)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 123154362794036) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 8486421102795223040044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 882786899080019988) (lf 1728659) (lf 1728659)) (node (lf 1153061708849987774) (lf 891820483057057814) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1433739) (lf 819738702179123224) (lf 1433739) (lf 1433739)) (node (lf 1116998273120780440) (lf 1144037459110920244) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810525) (lf 134701986218032) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 828755801064947750) (lf 3162407) (lf 3162407))) (node (node (lf 1261025489527685128) (lf 112163071557696) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5570617411) (lf 954873079279550536) (lf 5570617411) (lf 5570617411)) (node (lf 65427854647335) (lf 7231844327605877866504) (lf 65427854647335) (lf 65427854647335)) (lf 3342673)) (node (node (lf 12013854883) (lf 100059182432296) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300426) (lf 1117012562409193562) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 7305649320498383061004) (lf 2007219) (lf 2007219)) (lf 3359103))) (node (node (node (lf 319495) (lf 109958276907019) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 94565114347564) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 134706147213334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 828752502127362080) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 426024) (lf 5435957257) (lf 5435957257)) (node (lf 1581245) (lf 7822338321638029361206) (lf 1581245) (lf 1581245)) (node (lf 69825498701915) (lf 1103492972668338246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 8191246172719034187814) (lf 3457325) (lf 3457325))) (node (node (lf 14698111123) (lf 136352864600136) (lf 14698111123) (lf 14698111123)) (node (lf 55530505183301) (lf 954875278302806092) (lf 55530505183301) (lf 55530505183301)) (node (lf 16644882632) (lf 747672310303211528) (lf 16644882632) (lf 16644882632)) (lf 3342687)) (node (node (lf 11074289796) (lf 1116998268757737512) (lf 11074289796) (lf 11074289796)) (node (lf 121509793849541) (lf 1144040757645852772) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 101164465651724) (lf 8121147495) (lf 8121147495)) (lf 83571944226840)))) (node (node (node (node (lf 286739) (lf 15033171975) (lf 286739) (lf 286739)) (node (lf 1333091880732508196) (lf 123152013983784) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 134702523547656) (lf 6375989319) (lf 6375989319)) (node (lf 2039993) (lf 101165002522644) (lf 2039993) (lf 2039993))) (node (node (lf 614411) (lf 139646433263627) (lf 614411) (lf 614411)) (node (lf 1466515) (lf 109958276907060) (lf 1466515) (lf 1466515)) (node (lf 14295834777) (lf 1103486373316771876) (lf 14295834777) (lf 14295834777)) (node (lf 3326221) (lf 882793493264105504) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 11543543852) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 8486403099391829803072) (lf 17114325151) (lf 17114325151)) (node (lf 53332555735073) (lf 7231790284410349322248) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408193) (lf 891820490707484740) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347334) (lf 8265123246295321624660) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1648378493627318350) (lf 8191237149027105013768) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3211631))) (node (node (node (lf 1597587) (lf 116553870016523) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292772) (lf 94564711301164) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502292496) (lf 1103492968776024076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1810621) (lf 882795691481792534) (lf 1810621) (lf 1810621))) (node (node (lf 918828891447050372) (lf 139648178307096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 855785096552530086) (lf 1117009263874179124) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610379350219) (lf 1103492970520854566) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490073) (lf 909828290805055524) (lf 3490073) (lf 3490073))) (node (node (lf 30238650343447) (lf 17046683700) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288670369) (lf 9150566950839874437184) (lf 106115288670369) (lf 106115288670369)) (node (lf 126459072495778) (lf 999873890375352328) (lf 126459072495778) (lf 126459072495778)) (lf 3195211)) (node (node (lf 1008911880453030032) (lf 139654620758136) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495625) (lf 9150621005030519259220) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 954863185621057590) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 954857685714108460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995625029) (lf 134700107169812) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105599) (lf 122052099571734) (lf 2105599) (lf 2105599))) (node (node (lf 1695879) (lf 900803495069286424) (lf 1695879) (lf 1695879)) (node (lf 12685041835) (lf 139646433263668) (lf 12685041835) (lf 12685041835)) (node (lf 6510321749) (lf 16443179088) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 12885721152) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161584323) (lf 9371927884122838220872) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 8781370829800298774536) (lf 15504007367) (lf 15504007367)) (lf 3473749)) (node (node (lf 8338730055520019054755) (lf 119852807651368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 9371981937213971415130) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 8781388846397831544844) (lf 1859795) (lf 1859795)) (lf 3539327))) (node (node (node (lf 1630343) (lf 112157300195339) (lf 1630343) (lf 1630343)) (node (lf 1369129474381381648) (lf 1116987273641803820) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 2023647) (lf 1103472079396962336) (lf 2023647) (lf 2023647)) (node (lf 3416479) (lf 8191093047033168429088) (lf 3416479) (lf 3416479))) (node (node (lf 9731940489) (lf 13690830888) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956087) (lf 954863183272247350) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 1103512764146368586) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 7453367404769078444074) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 13691027532) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342723) (lf 981896875664425036) (lf 112713432342723) (lf 112713432342723)) (node (lf 109412288176133265261609002) (lf 765686708812726280) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3514795)) (node (node (lf 30239321546787) (lf 954875276826345512) (lf 30239321546787) (lf 30239321546787)) (node (lf 121509793800333) (lf 1144040757645885542) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 101165002047508) (lf 7986798647) (lf 7986798647)) (lf 1143997877296545816)))) (node (node (node (node (lf 1106053) (lf 819211) (lf 1106053) (lf 1106053)) (node (lf 1342096881098178570) (lf 136347495727144) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 14966972619) (lf 134699301863432) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 882786896194338836) (lf 1007725) (lf 1007725))) (node (node (lf 1663115) (lf 10200973336) (lf 1663115) (lf 1663115)) (node (lf 1387172460461588500) (lf 981896874993221684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950489) (lf 1103492970386636836) (lf 16711950489) (lf 16711950489)) (node (lf 3260687) (lf 7231871364596804927524) (lf 3260687) (lf 3260687))) (node (node (lf 945853788618653843) (lf 139649520484396) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1581121) (lf 8486421113790339317824) (lf 1581121) (lf 1581121)) (node (lf 1585320401323032608) (lf 8191020976244990836744) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178821) (lf 999907981276201030) (lf 3178821) (lf 3178821))) (node (node (lf 10625756950164884619280) (lf 15033253984) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646665) (lf 9150566961834990714964) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 8191246156226359771144) (lf 16040911023) (lf 16040911023)) (lf 3309935))) (node (node (node (lf 872488965) (lf 136348502523944) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 1144008871808237612) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 134700106694676) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902529118) (lf 891803990382395414) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 647199) (lf 83569594925080) (lf 647199) (lf 647199)) (node (lf 1107989974287311014) (lf 1035947767908483124) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245066907) (lf 134702523826218) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 7305793448880598712356) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856673923078) (lf 116560447045686) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9445602264933595545760) (lf 1144019866924908608) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134604257418382426148) (lf 7231817306008113594376) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375437)) (node (node (lf 3422855203) (lf 918828887084204072) (lf 3422855203) (lf 3422855203)) (node (lf 58829979623499) (lf 9372062998708729348180) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007667) (lf 828750301761896460) (lf 1007667) (lf 1007667)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 918839886160166976) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 9371900847131911159852) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879316) (lf 134701180551190) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018049) (lf 828753601236353050) (lf 17249018049) (lf 17249018049))) (node (node (lf 7600842271574581133446) (lf 981868288362102808) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819259547) (lf 139646433312820) (lf 12819259547) (lf 12819259547)) (node (lf 14832853205) (lf 134702925742142) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 101166210482214) (lf 3162411) (lf 3162411))) (node (node (lf 12416458905) (lf 139650862661696) (lf 12416458905) (lf 12416458905)) (node (lf 15235342531) (lf 1144024264971419720) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 7231862342004387381256) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 55528357437477) (lf 136347495333928) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140421) (lf 123152416669792) (lf 51132727140421) (lf 51132727140421)) (node (lf 991349) (lf 747674509326467084) (lf 991349) (lf 991349)) (lf 123154362793995))) (node (node (node (lf 40134926082057) (lf 1035944471588290644) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751766673) (lf 100062269456436) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745097) (lf 134702523744288) (lf 1745097) (lf 1745097)) (node (lf 3383707) (lf 828755800662294560) (lf 3383707) (lf 3383707))) (node (node (lf 11879456905) (lf 819240) (lf 11879456905) (lf 11879456905)) (node (lf 1432213954964668446) (lf 8265123229802647207990) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 140202833862863) (lf 5460866824533992112136) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424565) (lf 855785096081817648) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 139651667968076) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1008918473428697164) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 7305703361494888349704) (lf 1941613) (lf 1941613)) (lf 3457381)) (node (node (lf 10847144904496058220550) (lf 112157300195368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062962225558880396) (lf 1103463281693196296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130743) (lf 6051225691885624573972) (lf 16712130743) (lf 16712130743)) (lf 11543085067))))) (node (node (node (node (node (lf 90117) (lf 12885426187) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 1117009263874179112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 1103469878763061256) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 738671708118220820) (lf 16577781943) (lf 16577781943))) (node (node (lf 7379382255801213173892) (lf 119853479051275) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 954868679756480564) (lf 1466419) (lf 1466419)) (node (lf 1843353) (lf 134700912476192) (lf 1843353) (lf 1843353)) (node (lf 3293449) (lf 855785095008075808) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 100067101294636) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117047) (lf 9150593966940080570422) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612367) (lf 666607513118081032) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 7305793455477668479024) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 14227947604) (lf 10805829787) (lf 10805829787)) (node (lf 954875284410613892) (lf 112157300392012) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315693613) (lf 101164197216264) (lf 7315693613) (lf 7315693613)) (lf 3359083))) (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 819749693805723692) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1071978770998051014) (lf 1103466580496564236) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105565) (lf 999880487445594132) (lf 2105565) (lf 2105565))) (node (node (lf 112709673787525) (lf 116558433779736) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633159703) (lf 1117004865827602484) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 1103475378334548006) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925))) (node (node (lf 83572884127876) (lf 14227767348) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926222913568) (lf 954868680830386240) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564941984) (lf 747672307484508168) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227975)) (node (node (lf 123708011454617) (lf 16643981412) (lf 123708011454617) (lf 123708011454617)) (node (lf 1477224663142137864) (lf 9150593983432754987092) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2105583) (lf 8781650052977196253192) (lf 2105583) (lf 2105583)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 94564711235595) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 7822284272944942678060) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691)) (node (lf 140203773386943) (lf 108863999754262) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433745) (lf 83569595023384) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 1035951066443415604) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 1103489672657010736) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277089) (lf 8781541981979301953572) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768329) (lf 136351656640566) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 918844282260521032) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 6125039683181291503624) (lf 56631493189671) (lf 56631493189671)) (lf 3211601)) (node (node (lf 12013838499) (lf 1035922479140667432) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 9371954915616207143002) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 6493992581253686394892) (lf 2023669) (lf 2023669)) (lf 3473789))) (node (node (node (lf 1105927) (lf 918844284206678088) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 1008900881242652716) (lf 12819226791) (lf 12819226791)) (node (lf 14295916693) (lf 134703328296982) (lf 14295916693) (lf 14295916693)) (node (lf 3187075) (lf 891813891624452122) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 1143997876692353048) (lf 5435957261) (lf 5435957261)) (node (lf 104466222497946) (lf 9150449851752004452406) (lf 104466222497946) (lf 104466222497946)) (node (lf 1008927827197329612) (lf 107760394567748) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3375405) (lf 882796791798988838) (lf 3375405) (lf 3375405))) (node (node (lf 10404368998033136959498) (lf 13422592072) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530236715075) (lf 8265096220299510841420) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892553) (lf 7231871349203642138632) (lf 1892553) (lf 1892553)) (lf 3244383)) (node (node (lf 94569074278532) (lf 1116992771199516712) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114947084) (lf 1144037459111002208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007253) (lf 882806691430170636) (lf 2007253) (lf 2007253)) (lf 954846692946640920)))) (node (node (node (node (lf 155659) (lf 14228185172) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 119853881704488) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161204) (lf 792714903646765076) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 918844280247222324) (lf 12282388643) (lf 12282388643)) (node (lf 15101239497) (lf 1103478676735262756) (lf 15101239497) (lf 15101239497)) (node (lf 3244301) (lf 101165807829024) (lf 3244301) (lf 3244301))) (node (node (lf 3422740499) (lf 116559775957036) (lf 3422740499) (lf 3422740499)) (node (lf 12819292319) (lf 1144014369366769718) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 6493920521460625080328) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 891817192172601406) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 14630551642) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 1117004865827848268) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906480301) (lf 8191210127429340741640) (lf 15906480301) (lf 15906480301)) (lf 3506539))) (node (node (node (lf 1335435) (lf 9060122664) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 954857684640104492) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 134702523580428) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007229) (lf 891800691847462934) (lf 2007229) (lf 2007229))) (node (node (lf 918813498284261508) (lf 126454038577176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091751) (lf 116554944118836) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 101166210834470) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 855785095276511268) (lf 3277079) (lf 3277079))) (node (node (lf 116558232961156) (lf 15435874356) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691323553) (lf 9371900858127027437632) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 891787497707847688) (lf 7181492323) (lf 7181492323)) (lf 3457353)) (node (node (lf 1008911880453079192) (lf 139653412798566) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512009) (lf 1117009263874310228) (lf 13490512009) (lf 13490512009)) (node (lf 140753462198448) (lf 76971182833676) (lf 140753462198448) (lf 140753462198448)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 126452897726516) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 918828889097732140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 1103490770289606676) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708313116862) (lf 107757508788246) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1695883) (lf 7822284261949826400280) (lf 1695883) (lf 1695883)) (node (lf 136352328261784) (lf 126450683117620) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321755) (lf 134702926594110) (lf 6510321755) (lf 6510321755)) (node (lf 3211559) (lf 828759099599880230) (lf 3211559) (lf 3211559))) (node (node (lf 1261025489527668744) (lf 116561118134336) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 6644359235) (lf 9150539933640156676168) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 7305631303900850290696) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277139)) (node (node (lf 15235080355) (lf 105557411659816) (lf 15235080355) (lf 15235080355)) (node (lf 981896882577490058) (lf 1144034160576069722) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 7453223273088327909388) (lf 2023651) (lf 2023651)) (lf 3383707))) (node (node (node (lf 581639) (lf 1144024264971190283) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 1116987273641754668) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827027) (lf 1103472078994309146) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 7231862355198526914592) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 12214255656) (lf 3288604689) (lf 3288604689)) (node (lf 1548461) (lf 918834386655871030) (lf 1548461) (lf 1548461)) (node (lf 69825498701903) (lf 134703462613062) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506477) (lf 828759099868315690) (lf 3506477) (lf 3506477))) (node (node (lf 981871590588432522) (lf 116561923440716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 9150539935839179931724) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030211084363) (lf 8191102041038283653128) (lf 61030211084363) (lf 61030211084363)) (lf 3408225)) (node (node (lf 94569074278532) (lf 1144019866924613672) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886871749) (lf 136347495776356) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 7305793435686459179020) (lf 8121147447) (lf 8121147447)) (lf 1035911486239457304)))) (node (node (node (node (lf 548883) (lf 15033491552) (lf 548883) (lf 548883)) (node (lf 1333088032240467976) (lf 123152416636968) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 1103489669972656136) (lf 7449731143) (lf 7449731143)) (node (lf 1040507) (lf 999900282278887444) (lf 1040507) (lf 1040507))) (node (node (lf 1155211) (lf 139646433312779) (lf 1155211) (lf 1155211)) (node (lf 1387172460461703204) (lf 1117002666804314164) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711852185) (lf 1103489671851704356) (lf 16711852185) (lf 16711852185)) (node (lf 3162383) (lf 891800692518862880) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 126455380754476) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833775) (lf 900825485704495168) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457348688) (lf 7305577260705321746440) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440961) (lf 909834889216999492) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 139652607492186) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106338197510) (lf 981901273710936148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1648386740300070990) (lf 8781532959386884407304) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3244399))) (node (node (node (lf 1597603) (lf 123154362794024) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 1035922479140732972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 134699570298892) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153055660864929980) (lf 891802890870751254) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 139275) (lf 774702701744554008) (lf 139275) (lf 139275)) (node (lf 9076653869361651925158) (lf 1144030862041055284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 134701315129382) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162395) (lf 101166076264484) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 105565330604086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 141300197695665) (lf 1035933474257403968) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531981545509) (lf 1071931485487022088) (lf 55531981545509) (lf 55531981545509)) (lf 3244363)) (node (node (lf 1335331) (lf 94561490010152) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 9371981933915436531796) (lf 13490495625) (lf 13490495625)) (node (lf 974899) (lf 7305604284502109274124) (lf 974899) (lf 974899)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 1008906381149601846) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 8486457131592242069548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995624981) (lf 81372115501076) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249067233) (lf 6051252716781923729434) (lf 17249067233) (lf 17249067233))) (node (node (lf 1433759) (lf 9150485864056349065240) (lf 1433759) (lf 1433759)) (node (lf 12685041819) (lf 126450951569460) (lf 12685041819) (lf 12685041819)) (node (lf 6510321741) (lf 134705074077790) (lf 6510321741) (lf 6510321741)) (node (lf 3408169) (lf 882806693175001126) (lf 3408169) (lf 3408169))) (node (node (lf 10268876937) (lf 126456722931776) (lf 10268876937) (lf 10268876937)) (node (lf 15235326147) (lf 9150593976835685220424) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 6125057697579801018376) (lf 15504007335) (lf 15504007335)) (lf 3490133)) (node (node (lf 1351717) (lf 123151745187880) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1117012562409242714) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763)) (lf 83571943604235))) (node (node (node (lf 1122313) (lf 1117004867103031372) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 1144008871808679980) (lf 106114751783085) (lf 106114751783085)) (node (lf 2023623) (lf 1103473178908606496) (lf 2023623) (lf 2023623)) (node (lf 3449251) (lf 828753601639006240) (lf 3449251) (lf 3449251))) (node (node (lf 10805715085) (lf 14227767336) (lf 10805715085) (lf 10805715085)) (node (lf 69823216672799) (lf 8486457137089800208438) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195727) (lf 134705073340496) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 891806190077001770) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 126457528238156) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 981896876067078220) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261412394) (lf 8191120055436793167880) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375461)) (node (node (lf 56628540153895) (lf 981896874993221672) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 1144050653250650218) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114800375) (lf 891794094777614356) (lf 17114800375) (lf 17114800375)) (lf 327691)))) (node (node (node (node (lf 1138821) (lf 15435874315) (lf 1138821) (lf 1138821)) (node (lf 10994736873683535806474) (lf 139646433263656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16040714443) (lf 1103503963624030216) (lf 16040714443) (lf 16040714443)) (node (lf 893021) (lf 7453376399873705295892) (lf 893021) (lf 893021))) (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1008918473160097844) (lf 1499191) (lf 1499191)) (node (lf 1117015867118911640) (lf 134701180911652) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3293455) (lf 7305658340891777351716) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 12214255668) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 918839884214009920) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 8781316786604770230280) (lf 15101321437) (lf 15101321437)) (node (lf 3195205) (lf 111063023091786) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919787536) (lf 136354475212896) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453701) (lf 9371927890719907987540) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718415) (lf 909801896888844296) (lf 17114718415) (lf 17114718415)) (lf 3342703))) (node (node (node (lf 1409359877) (lf 139646432772107) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470404363979179180050) (lf 1103469879568367636) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 14093884496544902529086) (lf 91264834125846) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9961593097067841011718) (lf 774702702281457688) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1107989974220161190) (lf 119853881704500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245001371) (lf 1103489672254357546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 882795692287361060) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856606773254) (lf 119858981978166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933595480224) (lf 9150620994035402981440) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134604253569890156580) (lf 7305604282303086018568) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391821)) (node (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1008926170010091610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 7305631306099873546252) (lf 811091) (lf 811091)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 1008911878707740736) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 134701314785302) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105569) (lf 6494019610548032061466) (lf 2105569) (lf 2105569))) (node (node (lf 1187857) (lf 9150566928849641881624) (lf 1187857) (lf 1187857)) (node (lf 12819194011) (lf 1144050653250650164) (lf 12819194011) (lf 12819194011)) (node (lf 14832853197) (lf 1103490773510832196) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 999900283486847014) (lf 3195179) (lf 3195179))) (node (node (lf 12416393353) (lf 112163608428616) (lf 12416393353) (lf 12416393353)) (node (lf 14161633475) (lf 1117002666804592712) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 7305649318299359805448) (lf 16577781959) (lf 16577781959)) (lf 3440987)) (node (node (lf 55528894308389) (lf 139646432870440) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928820162629) (lf 1117015860944076896) (lf 59928820162629) (lf 59928820162629)) (node (lf 958565) (lf 828755799320117260) (lf 958565) (lf 958565)) (lf 10201653272))) (node (node (node (lf 79790579942186610048679940) (lf 116557293109332) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12953460909) (lf 1035927976698888244) (lf 12953460909) (lf 12953460909)) (node (lf 2040021) (lf 101165808181280) (lf 2040021) (lf 2040021)) (node (lf 3178761) (lf 7453250305681208459296) (lf 3178761) (lf 3178761))) (node (node (lf 11879587985) (lf 868392) (lf 11879587985) (lf 11879587985)) (node (lf 12953575607) (lf 981884781036519478) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862815) (lf 5903588682303826657288) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473717) (lf 882806693846089776) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (node (lf 954875284611965122) (lf 1008918473831350348) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7315742821) (lf 792708306576998408) (lf 7315742821) (lf 7315742821)) (lf 3506533)) (node (node (lf 10847144912192639614982) (lf 1117004865827602472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062970472097464460) (lf 666607519896076296) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114783975) (lf 828750302298767380) (lf 17114783975) (lf 17114783975)) (lf 1105972))))) (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 1144030862041055272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 720650715424620552) (lf 5436465223) (lf 5436465223)) (node (lf 2023607) (lf 828753600833699860) (lf 2023607) (lf 2023607))) (node (node (lf 900799099506311300) (lf 119853881704459) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 105559827677236) (lf 3691421747) (lf 3691421747)) (node (lf 2040009) (lf 1103512761327796256) (lf 2040009) (lf 2040009)) (node (lf 3326217) (lf 882806692772347936) (lf 3326217) (lf 3326217))) (node (node (lf 3422724115) (lf 105564659515436) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117039) (lf 1035927976699265078) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587343) (lf 5682263782215928414216) (lf 17114587343) (lf 17114587343)) (node (lf 3424567) (lf 882802289357127728) (lf 3424567) (lf 3424567))) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (node (lf 954875284611965060) (lf 1117004865827799116) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315497005) (lf 7231979435594699227144) (lf 7315497005) (lf 7315497005)) (lf 3391851))) (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 864785690750517292) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 1103469879031496716) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105533) (lf 1071938082557263892) (lf 2105533) (lf 2105533))) (node (node (lf 112711552868493) (lf 119856968712216) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 1144026463994478644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1103478676869480486) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7231916400593078714404) (lf 3162391) (lf 3162391))) (node (node (lf 954846693886673028) (lf 14630469684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691421873) (lf 8486457142587358347328) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 792708304429301768) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 123708011454609) (lf 17046683748) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512069) (lf 9371954912317672259668) (lf 13490512069) (lf 13490512069)) (node (lf 1958065) (lf 7305577262904345001996) (lf 1958065) (lf 1958065)) (lf 3473779))) (node (node (node (lf 4630618117) (lf 94565113888779) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 864785693166534700) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794259) (lf 101165002874900) (lf 1794259) (lf 1794259)) (node (lf 1153061708850118878) (lf 12348686358) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1695889) (lf 8264961083723387158552) (lf 1695889) (lf 1695889)) (node (lf 1116998273120780440) (lf 123152416636980) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 990912328639266970) (lf 1103490772168654896) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326241) (lf 999889283538616356) (lf 3326241) (lf 3326241))) (node (node (lf 18143619751945) (lf 139650191573046) (lf 18143619751945) (lf 18143619751945)) (node (lf 5570601027) (lf 9150503904843137646664) (lf 5570601027) (lf 5570601027)) (node (lf 65428391780423) (lf 6493974564656153624584) (lf 65428391780423) (lf 65428391780423)) (lf 3244369)) (node (node (lf 15235063971) (lf 1116987273641295912) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 1035947767908565082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 828752500785184780) (lf 2007267) (lf 2007267)) (lf 3506557))) (node (node (node (lf 73735) (lf 109960223293512) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 1008900881645305900) (lf 16040452263) (lf 16040452263)) (node (lf 14832804037) (lf 134703462531094) (lf 14832804037) (lf 14832804037)) (node (lf 3195139) (lf 882790194729222170) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 1116976278525526040) (lf 2214731785) (lf 2214731785)) (node (lf 103366039781530) (lf 9371810780636921724982) (lf 103366039781530) (lf 103366039781530)) (node (lf 1826911) (lf 1103503967650562116) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 7453376409769309945894) (lf 3391789) (lf 3391789))) (node (node (lf 10404368998033136959498) (lf 126457259802696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505150531) (lf 954875277900152908) (lf 55530505150531) (lf 55530505150531)) (node (lf 16711999689) (lf 7305658325498614562824) (lf 16711999689) (lf 16711999689)) (lf 3277151)) (node (node (lf 11544076450) (lf 981890277923356712) (lf 11544076450) (lf 11544076450)) (node (lf 100344827939107644646129676) (lf 9372063005305799114848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023543) (lf 891813890684928012) (lf 2023543) (lf 2023543)) (lf 981868290710913048)))) (node (node (node (node (lf 286731) (lf 14227767307) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 1117012562409111592) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 1103475376321282056) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161204) (lf 882806691967041556) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221195) (lf 1117015862219309152) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 981894675969933364) (lf 12282388627) (lf 12282388627)) (node (lf 15101239449) (lf 134702523777060) (lf 15101239449) (lf 15101239449)) (node (lf 3260685) (lf 999900283084193824) (lf 3260685) (lf 3260685))) (node (node (lf 5570224147) (lf 119858310889516) (lf 5570224147) (lf 5570224147)) (node (lf 17114325175) (lf 1116992771199942710) (lf 17114325175) (lf 17114325175)) (node (lf 53332690051105) (lf 828743704423596040) (lf 53332690051105) (lf 53332690051105)) (node (lf 3350935) (lf 104465953325118) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 126458467762266) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 1144026463994724428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1957999) (lf 7453367386077380771848) (lf 1957999) (lf 1957999)) (lf 3539307))) (node (node (node (lf 1597579) (lf 112159246352424) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 981879282806980652) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 1103489670241091596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941725) (lf 87966299193366) (lf 1941725) (lf 1941725))) (node (node (lf 7527046280383705464964) (lf 10201415704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841255) (lf 1035944469373550644) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357895706) (lf 1103489671985922086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 882806693040783396) (lf 3293463) (lf 3293463))) (node (node (lf 116558434312324) (lf 868404) (lf 116558434312324) (lf 116558434312324)) (node (lf 106115557171377) (lf 981890278594658368) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 909801896485765128) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 1008911880453079184) (lf 16643981418) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512009) (lf 1144030862041186388) (lf 13490512009) (lf 13490512009)) (node (lf 1007735) (lf 6051225687487578062860) (lf 1007735) (lf 1007735)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 136348502523956) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 9150503889449974857772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1103492969312894996) (lf 14698569875) (lf 14698569875)) (node (lf 1148553160883421374) (lf 108857020432406) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302663) (lf 8265006119719660945432) (lf 1302663) (lf 1302663)) (node (lf 12819341491) (lf 7114358836) (lf 12819341491) (lf 12819341491)) (node (lf 6241869909) (lf 134703329247300) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 101715631349909) (lf 119859653066816) (lf 101715631349909) (lf 101715631349909)) (node (lf 13356277955) (lf 981894677043822664) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 7453205256490795139080) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391829)) (node (node (lf 12013887651) (lf 112155286732840) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 1035947768177016922) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 738667310071709708) (lf 2023635) (lf 2023635)) (lf 3408255))) (node (node (node (lf 1122439) (lf 112159246549068) (lf 1122439) (lf 1122439)) (node (lf 11215908654132547092496) (lf 1144008871808630828) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728711) (lf 134702523695130) (lf 1728711) (lf 1728711)) (node (lf 3293443) (lf 7305649331493499338784) (lf 3293443) (lf 3293443))) (node (node (lf 5436088337) (lf 12885426216) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 9150503894947532996662) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701855) (lf 1103512763877933126) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522861) (lf 7453277332776530870314) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 119860458373196) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 9371900864724097204300) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 7231889363602151653384) (lf 61030076604459) (lf 61030076604459)) (lf 3440993)) (node (node (lf 11544076420) (lf 954873077803057192) (lf 11544076420) (lf 11544076420)) (node (lf 112713566560397) (lf 139646433312868) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 882782498147827724) (lf 8523800679) (lf 8523800679)) (lf 83571944275992)))) (node (node (node (node (lf 548899) (lf 15033171979) (lf 548899) (lf 548899)) (node (lf 1333091880732491784) (lf 1117015860944044072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449862223) (lf 1103490769484300296) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 855765298430066708) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 10200875032) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703188) (lf 1144024264971190324) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950537) (lf 1103490771363348516) (lf 16711950537) (lf 16711950537)) (node (lf 3211535) (lf 909815091028377632) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 11543593004) (lf 12013756563) (lf 12013756563)) (node (lf 140200551833759) (lf 9150485886046581620800) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348640) (lf 7453151213295266594824) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522881) (lf 107764488208452) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293649) (lf 15033204832) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503843527) (lf 8486484175180238897236) (lf 15503843527) (lf 15503843527)) (node (lf 17114718439) (lf 7453376393276635529224) (lf 17114718439) (lf 17114718439)) (lf 3260783))) (node (node (node (lf 7158066364012550996100) (lf 9060515880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 94565113954348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 1103503963892465676) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 90165322481686) (lf 2089087) (lf 2089087))) (node (node (lf 253969) (lf 83566373699608) (lf 253969) (lf 253969)) (node (lf 1107989974287311026) (lf 1008926169741606964) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510733373595) (lf 1103503965637296166) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 999900283352629284) (lf 3195163) (lf 3195163))) (node (node (lf 10256524826167014998022) (lf 109963377180726) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197695649) (lf 105560230625344) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930162274341) (lf 5903651732698609958920) (lf 59930162274341) (lf 59930162274341)) (lf 3293515)) (node (node (lf 2617548835) (lf 819749693805658152) (lf 2617548835) (lf 2617548835)) (node (lf 1646729) (lf 1117009263874359380) (lf 1646729) (lf 1646729)) (node (lf 1007715) (lf 8781343810401557757964) (lf 1007715) (lf 1007715)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 100062269456395) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 954857686116761644) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 1103512760522489876) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249067201) (lf 6272631660065350516762) (lf 17249067201) (lf 17249067201))) (node (node (lf 1695903) (lf 9371846792941266337816) (lf 1695903) (lf 1695903)) (node (lf 12684976283) (lf 1117019159478976564) (lf 12684976283) (lf 12684976283)) (node (lf 6241820749) (lf 134706147819630) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 891813892429758502) (lf 3457321) (lf 3457321))) (node (node (lf 12416393365) (lf 12885770304) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 109958277136456) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 6272631650169745866760) (lf 16577847527) (lf 16577847527)) (lf 3539285)) (node (node (lf 55528894275619) (lf 6711312424) (lf 55528894275619) (lf 55528894275619)) (node (lf 51132458688581) (lf 1144034160576118874) (lf 51132458688581) (lf 51132458688581)) (node (lf 1728691) (lf 7305658327697637818380) (lf 1728691) (lf 1728691)) (lf 9060024331))) (node (node (node (lf 40133852209157) (lf 116557293060180) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702701) (lf 900819985864507444) (lf 11879702701) (lf 11879702701)) (node (lf 135254830104774) (lf 1103475377931894816) (lf 135254830104774) (lf 135254830104774)) (node (lf 3514795) (lf 7305658338692754096160) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 14630469672) (lf 11879456909) (lf 11879456909)) (node (lf 1432179870104207390) (lf 954863183674900534) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 140202833862875) (lf 134706147213392) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 909820588586516522) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 13691076684) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 9150566957436944203852) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288167125515646877738) (lf 828759097586614280) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391845)) (node (node (lf 56628540137507) (lf 112156897542184) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062970472097464516) (lf 1103458883646619656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16712130791) (lf 81369229344788) (lf 16712130791) (lf 16712130791)) (lf 11543085063)))) (node (node (node (node (lf 1204357) (lf 1106026) (lf 1204357) (lf 1204357)) (node (lf 1342130965958639626) (lf 136347495776296) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14966972615) (lf 1103512759717183496) (lf 14966972615) (lf 14966972615)) (node (lf 1711434936395595868) (lf 891794095449096212) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 9887652990688889487364) (lf 105563317338136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307680279) (lf 112156897542196) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 90168208523300) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 747687703466000420) (lf 3326223) (lf 3326223))) (node (node (lf 46732801122323) (lf 12885426228) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028272) (lf 9150503900445091135552) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321377) (lf 693629111150755848) (lf 15101321377) (lf 15101321377)) (node (lf 3342661) (lf 909834882237677636) (lf 3342661) (lf 3342661))) (node (node (lf 106113677910169) (lf 139653010145376) (lf 106113677910169) (lf 106113677910169)) (node (lf 40136939708425) (lf 1008922871475208276) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 8191264170624869285896) (lf 17114718383) (lf 17114718383)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 900814488306286603) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 7822239236948668891180) (lf 103915460059277) (lf 103915460059277)) (node (lf 1745107) (lf 1103472078591655956) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902398014) (lf 891809487940616214) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187979) (lf 774702705502683160) (lf 1187979) (lf 1187979)) (node (lf 106115288719513) (lf 1117012562409111604) (lf 106115288719513) (lf 106115288719513)) (node (lf 120410684874907) (lf 1103490771766001706) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 8191237164420267802660) (lf 3178785) (lf 3178785))) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (node (lf 9445602263833815416992) (lf 9372062987713613070400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076771388835266596) (lf 693629114774667272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357)) (node (node (lf 3422904355) (lf 981879282806915112) (lf 3422904355) (lf 3422904355)) (node (lf 99740291179273090748661770) (lf 8486511200076538052698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 720652911562194956) (lf 811059) (lf 811059)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 105562176782400) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 981879283478380588) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 134701583253526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105537) (lf 7231889373497756303386) (lf 2105537) (lf 2105537))) (node (node (lf 1140957193) (lf 9150593950447406153752) (lf 1140957193) (lf 1140957193)) (node (lf 12013887643) (lf 7527136373262611120182) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 1103492972534120516) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 1071957877524906022) (lf 3244331) (lf 3244331))) (node (node (lf 828750302635262088) (lf 116561655005256) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235375299) (lf 1144024264971468872) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 738665111048454152) (lf 15503777959) (lf 15503777959)) (lf 3473755)) (node (node (lf 55528894341157) (lf 100062269456424) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1144037459110953056) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 7453250294686092181516) (lf 958549) (lf 958549)) (lf 10200743947))) (node (node (node (lf 79791760533807327459983364) (lf 116555346771979) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686289) (lf 100062672109620) (lf 11879686289) (lf 11879686289)) (node (lf 1745049) (lf 1103486373048336416) (lf 1745049) (lf 1745049)) (node (lf 3211529) (lf 828759099197227040) (lf 3211529) (lf 3211529))) (node (node (lf 792721505079361672) (lf 16643981352) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953575599) (lf 9150566945342316298294) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 6051162634893771505672) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 891813893100847152) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 9150593979034708475980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742797) (lf 855785093397463048) (lf 7315742797) (lf 7315742797)) (lf 3539301)) (node (node (lf 127005875298467) (lf 1008922871206674472) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 134699301388296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089207) (lf 7305631310497920057364) (lf 2089207) (lf 2089207)) (lf 425995))))) (node (node (node (node (node (lf 286725) (lf 13422362635) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 1008926169741606952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 1103472077786349576) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 747678907372978196) (lf 2039929) (lf 2039929))) (node (node (lf 900803497552822404) (lf 123152013983755) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3557187603) (lf 105560230330420) (lf 3557187603) (lf 3557187603)) (node (lf 1646745) (lf 1103473179177041956) (lf 1646745) (lf 1646745)) (node (lf 3178765) (lf 891813892027105312) (lf 3178765) (lf 3178765))) (node (node (lf 5570207763) (lf 109962706092076) (lf 5570207763) (lf 5570207763)) (node (lf 140200686117023) (lf 100062672486454) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 5903624711100845686792) (lf 17114587295) (lf 17114587295)) (node (lf 3522871) (lf 891809488611885104) (lf 3522871) (lf 3522871))) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 1144026463994675276) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 7305766411889671651336) (lf 1941709) (lf 1941709)) (lf 3441003))) (node (node (node (lf 1597575) (lf 17046683659) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 900814488306352172) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 1103472078054785036) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007277) (lf 738675003700232214) (lf 2007277) (lf 2007277))) (node (node (lf 112711552835717) (lf 123155503644696) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 981901273039798324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 101166210785318) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 7305703376888051138596) (lf 3211543) (lf 3211543))) (node (node (lf 116558434312338) (lf 15033172020) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691389105) (lf 954868681233039424) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 101164196741128) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 864779649745617040) (lf 15435907174) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512069) (lf 1035944469373681748) (lf 13490512069) (lf 13490512069)) (node (lf 1941681) (lf 666609716033650700) (lf 1941681) (lf 1941681)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 116557292929076) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 918828888695078956) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 1103489670777962516) (lf 1728707) (lf 1728707)) (node (lf 1153061708850118846) (lf 104458973855766) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1302667) (lf 819738701776470040) (lf 1302667) (lf 1302667)) (node (lf 136351858475160) (lf 1117015860944044084) (lf 136351858475160) (lf 136351858475160)) (node (lf 999919527894007962) (lf 1103492971191943216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 1071946878650286116) (lf 3195173) (lf 3195173))) (node (node (lf 1261025489527685140) (lf 109964048269376) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 5033746499) (lf 954873078876897352) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 828750301493461000) (lf 61029808136231) (lf 61029808136231)) (lf 3260753)) (node (node (lf 11476983971) (lf 1144008871808172072) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 119853881786458) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 7010501415318493364236) (lf 2007251) (lf 2007251)) (lf 3539325))) (node (node (node (lf 188423) (lf 109960223342664) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 1035922479141126188) (lf 16040583343) (lf 16040583343)) (node (lf 14295802005) (lf 16442327062) (lf 14295802005) (lf 14295802005)) (node (lf 3227907) (lf 6493992592248802672672) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 11543085096) (lf 3288473609) (lf 3288473609)) (node (lf 104465551409306) (lf 9150485880549023481910) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690034767) (lf 1103512763743715396) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440941) (lf 891803991053746214) (lf 3440941) (lf 3440941))) (node (node (lf 14698143899) (lf 13422641224) (lf 14698143899) (lf 14698143899)) (node (lf 46734412161093) (lf 8486457149184428113996) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040009) (lf 7453232278088559411208) (lf 2040009) (lf 2040009)) (lf 3318163)) (node (node (lf 94569074278532) (lf 105559827677224) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114897932) (lf 1117019159478976612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523817079) (lf 909828289194442764) (lf 8523817079) (lf 8523817079)) (lf 1008889888475185176)))) (node (node (node (node (lf 548875) (lf 14630469643) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 1144034160575987752) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1103478674856214536) (lf 7449731147) (lf 7449731147)) (node (lf 25233924212) (lf 891813891221798932) (lf 25233924212) (lf 25233924212))) (node (node (lf 352267) (lf 7114358795) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 109957874253876) (lf 1466531) (lf 1466531)) (node (lf 16711852233) (lf 101166076616740) (lf 16711852233) (lf 16711852233)) (node (lf 3293453) (lf 7305793446681575456800) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 17114325167) (lf 1144014369366818870) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 7010429355525432049672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 999903583229689918) (lf 3375425) (lf 3375425))) (node (node (lf 999903581619609754) (lf 14630600794) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 98531217785703672605851654) (lf 9372062994310682837068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 882780299124572168) (lf 69826438324327) (lf 69826438324327)) (lf 3162479))) (node (node (node (lf 1335443) (lf 116557292929064) (lf 1335443) (lf 1335443)) (node (lf 11068262641749675245580) (lf 1008900880973856812) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396576851988690042896) (lf 1103490769752735756) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941693) (lf 101166075904022) (lf 1941693) (lf 1941693))) (node (node (lf 918828891648401546) (lf 136349643374616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135802505322663) (lf 116555346772020) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 1103490771497566246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 891813892295540772) (lf 3326231) (lf 3326231))) (node (node (lf 30238247673875) (lf 16643981364) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115557171361) (lf 981890278997311552) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 74772159578120) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 8265006124671624741008) (lf 17046683754) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1646789) (lf 1035944469642133588) (lf 1646789) (lf 1646789)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 139646432870411) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 9371864818334892130348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 81371712847892) (lf 1744981) (lf 1744981)) (node (lf 17249067257) (lf 111056043720726) (lf 17249067257) (lf 17249067257))) (node (node (lf 1433735) (lf 8265042148516679974936) (lf 1433735) (lf 1433735)) (node (lf 12819341467) (lf 136347495727156) (lf 12819341467) (lf 12819341467)) (node (lf 6241869901) (lf 134703463465030) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 792724799251415078) (lf 3260711) (lf 3260711))) (node (node (lf 10805780629) (lf 123158187999296) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 9150566955237920948296) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 720650712538939400) (lf 16040911075) (lf 16040911075)) (lf 3424597)) (node (node (lf 15235113123) (lf 116553870114856) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 9150621008329054142554) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 8191093036038052151308) (lf 2023603) (lf 2023603)) (lf 3441023))) (node (node (node (lf 1368199) (lf 112156897542155) (lf 1368199) (lf 1368199)) (node (lf 1369121227708629008) (lf 1035922479409578028) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1827015) (lf 1103490770692259866) (lf 1827015) (lf 1827015)) (node (lf 3318163) (lf 738678305187987488) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 13422362664) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 8043735279319965663286) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 134703731048522) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 101166478917674) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 123158993305676) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 8265123241897275113548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261609034) (lf 7453250292487068925960) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3490145)) (node (node (lf 1368103) (lf 1117002666804314152) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 1144050653250650212) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800631) (lf 891789697402585100) (lf 8523800631) (lf 8523800631)) (lf 1116976279532273688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 126450683117608) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 7305793440084505690132) (lf 1007707) (lf 1007707))) (node (node (lf 1400971) (lf 94568200896536) (lf 1400971) (lf 1400971)) (node (lf 11363716796102272647188) (lf 954875276826345524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101141145) (lf 891802894427799588) (lf 15101141145) (lf 15101141145)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 136350985551916) (lf 14161240211) (lf 14161240211)) (node (lf 9371810785588483047582) (lf 918839883811356736) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457250336) (lf 666607517010395144) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 108863999836230) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808763408) (lf 126458870415456) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8486430125394151096454) (lf 981901274113589332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 891787498379329544) (lf 16040911055) (lf 16040911055)) (lf 3285391))) (node (node (node (lf 1089541) (lf 6711214091) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1116987273641361452) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1103512759985618956) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 101166210138134) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647179) (lf 819738698689347608) (lf 647179) (lf 647179)) (node (lf 1107986675685277862) (lf 119853479051316) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245066955) (lf 1103512761730449446) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 1071957877390688292) (lf 3244315) (lf 3244315))) (node (node (lf 10256632912558071889926) (lf 112162400469046) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9445602264933595545776) (lf 1116998268758032448) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604257418382426180) (lf 6272586614173472079880) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342667)) (node (node (lf 2885984291) (lf 864785690750451752) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1144030862041235540) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 6051252709085342334988) (lf 1007699) (lf 1007699)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 1035927978913873974) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879364) (lf 134700912082966) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105593) (lf 828752501724708890) (lf 2105593) (lf 2105593))) (node (node (lf 1695919) (lf 9150503878454858579992) (lf 1695919) (lf 1695919)) (node (lf 12819259563) (lf 136347495776308) (lf 12819259563) (lf 12819259563)) (node (lf 15101305051) (lf 1103490773108179006) (lf 15101305051) (lf 15101305051)) (node (lf 3522857) (lf 909828290939273254) (lf 3522857) (lf 3522857))) (node (node (lf 10805780617) (lf 136352327729216) (lf 10805780617) (lf 10805780617)) (node (lf 14161600707) (lf 1117002666804543560) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 828752500516749320) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 29140078370853) (lf 126450682724392) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 9372063002007264231514) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019663920054450) (lf 7453232280287582666764) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 100064618266635))) (node (node (node (lf 40133852274697) (lf 116554944118795) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953460911) (lf 918834384642424884) (lf 12953460911) (lf 12953460911)) (node (lf 1843413) (lf 101165808132128) (lf 1843413) (lf 1843413)) (node (lf 3547567) (lf 747685504442744864) (lf 3547567) (lf 3547567))) (node (node (lf 10805715081) (lf 15033172008) (lf 10805715081) (lf 10805715081)) (node (lf 1432213955031851038) (lf 9150539923744552026166) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 17114603743) (lf 1103512765488545886) (lf 17114603743) (lf 17114603743)) (node (lf 3391797) (lf 8191264189316566958122) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 136353133035596) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 9371927886321861476428) (lf 112713432342661) (lf 112713432342661)) (node (lf 109412288176132714901618730) (lf 7231916385199915925512) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3424613)) (node (node (lf 10846928731713944436742) (lf 1035940071326973992) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 990904631520952460) (lf 666607519493423112) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040055) (lf 999880487445118996) (lf 2040055) (lf 2040055)) (lf 11543830572)))) (node (node (node (node (lf 1335429) (lf 868363) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 139646433312808) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 1103463281961631756) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 8191246162823429537812) (lf 2105589) (lf 2105589))) (node (node (lf 9887797105876965343236) (lf 109961363914776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 30239992635415) (lf 1035940071326974004) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1103503965503078436) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178773) (lf 828755800930730020) (lf 3178773) (lf 3178773))) (node (node (lf 46732801155093) (lf 13422362676) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926223028256) (lf 8043735284817523802176) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101304993) (lf 720650709317632008) (lf 15101304993) (lf 15101304993)) (node (lf 3162439) (lf 999906875724660804) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454623) (lf 15435874404) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453641) (lf 8486511196778003169364) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712428351662) (lf 999873890375827464) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 918828887084204043) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 819749696892747820) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1103473178103300116) (lf 14698586323) (lf 14698586323)) (node (lf 141304358756543) (lf 96762392346646) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1187975) (lf 819738698689445912) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 1144034160575987764) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 134701583564842) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211553) (lf 8781532974780047196196) (lf 3211553) (lf 3211553))) (node (node (lf 18143619768341) (lf 12214632502) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 7822338331533634011208) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382180388) (lf 8191047997842755108872) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3490125)) (node (node (lf 11208532131) (lf 1008900880973791272) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 1008926170412744794) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 6125057699778824273932) (lf 679987) (lf 679987)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 1116998269764829248) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 981879283881033772) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509764628) (lf 16443179030) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248821441) (lf 7305676349792728727578) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214731789) (lf 9371954879332323426328) (lf 2214731789) (lf 2214731789)) (node (lf 104466222563498) (lf 7822284278442500816950) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101305037) (lf 107759991914564) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 7305766428382346068006) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 119860189937736) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9372062992111659581512) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 6272640657369000624136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139)) (node (node (lf 55528894275589) (lf 1035927976698888232) (lf 55528894275589) (lf 55528894275589)) (node (lf 100344827939109294114947140) (lf 9150621011627589025888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958517) (lf 828759097855049740) (lf 958517) (lf 958517)) (lf 83571943735320))) (node (node (node (lf 79791760605864921497911300) (lf 1117009264881107028) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953460881) (lf 900825483422728244) (lf 12953460881) (lf 12953460881)) (node (lf 1843401) (lf 1103489671583268896) (lf 1843401) (lf 1843401)) (node (lf 3227913) (lf 7305703374689027883040) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 17046683688) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 1008906378800791606) (lf 12953575583) (lf 12953575583)) (node (lf 17114587355) (lf 7231754255613330292744) (lf 17114587355) (lf 17114587355)) (node (lf 3522869) (lf 101166881570864) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 14227898452) (lf 6375596055) (lf 6375596055)) (node (lf 918844288368394372) (lf 9371954907919625748556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315742765) (lf 882806691161735176) (lf 7315742765) (lf 7315742765)) (lf 3408231)) (node (node (lf 819750800901554310) (lf 116554944118824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097415308) (lf 1103466580228128776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114783927) (lf 720657309608706068) (lf 17114783927) (lf 17114783927)) (lf 12214919222))))))
set_option maxRecDepth 524288 in
private def p30316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d127a5c0531e95081e0378206a0bb194c3194fed9fda01ea82dc22503c54166046810302c11ba637d879d0dd13fae0738feaa0af0bb4125500f8b16092a138c0eb04e105e60bc80690542403a82ac7410861414e0c3851d03514146284904f888a1312385c7670e151cde38687368d671edc359504d820204fc099504b83b63cda824c1bf0ecb0994037855904011a660df81e8817702ec34c87970eca13ba823c2610b3d129e03680510109128625384a10cf141162b18084a0870eb404250419fa60282816c71f0cf51a4e05d902d0d253eb602e8faca07f1c84398c7b90e6140f604b825501b10f2604c83c8a07709f406c43cd81320f3281cc3a1085940de0bc808d206d1b4615086d0a06f04241508668a06b151c34d5033879e10ba818c03901411a6e05d869b0ece1e642c9502f80ca0e7c1c746978d2e02ea816c7b70e8210ba34bc6970cfe01fa17cc63705f104d6032814302691a7634e80ba9e83143c7a0502b8cfe1d12814c693017507b60f681f88f431efc3d085c0a04f0554091502580ca082c01e807a8de719fc37950238286039410686d09fbf1a6405d4271863609c27dec50f08651b460328fdf0ece1b440fb8011000e3ef27efc0650d061ab47ef502180ca050c09c47098f2e1c227e2c0bb1f8a066a80fc6a90d6d3f2600b80bb1f921992370c7670dc140760e0824e8e531c343944fd39fa602ea80dc057047607040f146958d2a02ea7a0c0bb08663d043495019a0060c8a80bc0f505013fb67f68196a02b0c9c15d414d829a0b2a809c06501ba027403e90118cfe1a2a807c1090265086604782189fef17647fb46d58daa1ec2806c26b06451b563ce86d50421402e35486c0a013016c0df827b03c5401e3a4870d0d211a3e37087670d1d401607a823f0501400e3d68712a00324b47ffc8ad023e260a7fec25703fd182e3058ffb8c3a1eac3df87bc9ff31e7436a46758cea1d4a7fbc5e70c151d663df87588f5b1ebc3d64ff58d3602ea3a6c7bf0e9919c6338861c9fe7149c79b4ff181e63f523e4c7cb0f923e82364c0f10d913ebe06080c71f5d3fbe2cf855708e91b6e05d8fc90db51b663db86d89edf01447b746cd8f4e1b327f6c6c10cff1e9c33f4feb80d208347f54f9f80ce04d2334c0670cd11bc62ef82931f3e182a344c6890de209ba7f5c03b00f53ece3dc86889e733ecc13746798b82187479c879e8c7b19e431e4fe98bb219e47d04fe78f721b6a7ebc0bb013e3f4e34987b70d0d1c9e070822d04dd1b260498fd28cdf244c49581dd133d198e36486d10cc619bc33d87271fad3f9634b80ba9faf3f5c03f4fe381760e3c34b87238f4e1c8a7f0c6d10ece1c9a7efc07b000a04ca136c09d04da3f7634486f18f721bc27edcfdb01753f667ec80ba8d531e9c3544fdb8d521e9c34b4fd98d323d84099466981761a5c33486a902751bd633786f49faf00241c74fd581263eba352c7b70d493f4e02680a89f83019c7e04fb180ce00f4072814300f602ec7d8867a8d731e5c35c4fbb9f761b227e8c17702653f3e13182b69f9b1edc364408180da020235ac7b90d691c7e3db871e82c7058c7e5c0bb0d6a3f263dc86949f8f1af40cc4fc59f621af27e1c0c105013f060848fbf81761a5c33486a902691aae35587970d9d3ef6099807b0d4a3eee3db867a8d431ee43504f5581323d527dcc66f0da13ede7b684749f6b1f343c2c7bf0f0907b636880bb0cde1a6a0f2c1e5003e07b27d9c0bb0dde3ec63db86929f5f0154054408780da021a7d6c46702513eae0378263037e08027d4c5e70c763e9e79686089f4b17b43ddc63b0cf31f2433c87078f76187233bc6510b2a191a0e5c6770e0d07260e481cb0bad19d633a87b29f4717a43044fa18bce3e527cfc7ab0def1efc37b46738f5a19cc389831c9f3b09a418e4f9b838a00d27ccc5ef0c793e5e0c9831e8e031f2c3804f958c2618f27abc2950df318747ab86f89f27161c3194f91850a07cc15247a38f4617023a7c7af0e9d3e3e2f986468d6319d435847578f961d5a7c6c7570f961ea27c5c0fb05013e262e0875b0f5e1e8a7c3c2e105c60a3c1114f858f5e1be27c1c27f04ee03627c0c02f006214c27bfc1cf04c2088a7bec25d04453dee2898f798f5a1ebc3b64f778bde0bc41524f75838607041724f7386020b827b8c06d01f202027b7c06d076a021a79fc3551e7d3db604c841706aa0f327b5c2eb05c93da632a8f6785da18ca7b2c0c501aa06a27b1c7251ec31e5c3554f5f872e15442ad85d69ebb032c06880349eb7176c29f8f598c3a1ddc7abc7af0f8107160e181c50bad3d5620c83cc9ea718440ac849a9ea3108406c4f4f89be0fea7a6c40308613d2e07b806d02ae0ec40414f49829e126a3b0c7b70ec106c626f83fe835706c406081aa9e8f034c0d64f4580da03e40424f4380da0ecc0424f418f6e1d0279fc099082e0f12792c61d063a1ef43df87108ce31f0433986f90f7a19c43d58f249e7b133c30b83b90afa12a479dc61d0eae3ce63e587ba9e6f176430585391e6b1eac3bac7bf0ee908c6118861d0dd21e743e14f338b8e162c798c4df0c653cbe30b84cf077212ba796c7a91e571f2c3e44117822e05aa307c5d90c1d18362ec85eb0c193ca6220844300693c9e2ec8f258c1a16cc1494207838e09741034f2383e60842304c5d90c11) (ReplayFast.packedGroup 6 0x93a344c22d0d120282893c417224d37de6fb846f1be53f6e0b88fdb027144de23b847f06f944d612180f5015944ce7c28712a2630bec14482dea25f18347968f94a25b149c29c512b8cb218ca096c4dd0c65049e096801d024d44a612f8316a24f0d541cb51258a6e448e3bb8786a2430a5c39cc5bd0a790e1639c83e486f70dec0108384a23f195c319511d80b20fb41a7837ca2370a1437f8292a2331d4c3de511789d2132c28a51158af64382889c74d0eea14dc2dd8456a22310fc234473b8e761daa2b9c7070f0615ca887c60508e944363cf87890ae9442e3c186e2a213181415a510785de0b8239cc7830e71441627484aca207023404890d5086e1d6c3a78458a2031eac30450ff8cba18ca87dd0fb052943f61af8536a1f716cc30450f9888a130281dc275207543de1758632a1ab133486a50f58b3a0362879d003063d43c63768232a1df0b3c31950ed8bfa1922875c7890f3d43a6177831ea1cf18742d68608a1cb13fc32450e38382088a870c091011e435a86fc60921bb1eb43c350db8eb643663d68608a1af14a42ba50d5886e12ba869c5fd0c99434604980f301b1433e317863107e9433626d84c48b83152c3c085c0a197016405550c987920f341a781b0a18f0e3c816807ea18b010403380df013a1edc861c6a50d0d430607083d7008a028285fc03f073a0e3c85ed02d00f942ee26b84df02d6007405550b9809a02aa85bc02302d513f627e90b5888a12fa25cc4b9022d3d0e07c80531e8542ce18d81731fd942c60be82a1026542be071804507ba0282856c3b5010942ae07d81a6a153034c0d350a7848218ca1abc35906ae175a355c4df07e905e615081790d5607da852c59b0c89428e12c80fb06560a02850c4670701427e0da90251f7607da84ec3ab0105426e1d38396a133101c3b84fd581ea3f5284bc32d0c6542562fe865309ee1922849c03907420f7403e9091a022027a847c5a90c65423612080a8a117132c3a5508989c218ca843c31705120b92842c2ff01b1420e0c68f50a1030d041c646bf8332027c7d986bea0ff0d441c04f5184ce3d4283ec6a30d1541ee3508120a0f3408c03d507787ba027a83ac3b1010d41ce01981e8848f0a4c37b87110639091612382450c65065e8058196a047408c33d507185360b0a837c34d06f941b60f5901f80660dfa805d00b1f3d3f1e3b88fc69f333e7c80f81648d3f04847cc869ea0d71a3c04e5069804a078a833c1c503d5419633f807e9f5305dc7d45063844a02a2826c5fd0c8941160bb81091f3d0936020809c849309343178248a0870d341d38380a083190c1338316a0733d6429e5031805e07aa817c757095140a6084816f0d0e1acc0b050238d4a04d2809c34d07013fa63548f9e9fc3187438a831e86a30d4c1a885d69f7b05ec3b84fb18ca617f427b86449f5319ec7ccc6a51f3d3d7e027808084db0384021822d04d91b3e39f87bc82771b3c7b0813a8573181415d42b18562173c15c46df9fc20e3a17ac6df0e120bd2136c08b04d91f2e045904083db01a40f6463d8c2618f23e3c0711ebd198e03586628f8b05c47d847c381d240e23e0c4071f791efe3098fe88f73022c80947b782e241323d7c06d20891e9e0389042826b05c409a47a582e2408a3d1c405205d1e7604590308f37184c7d447998c263e6203fc06500fd01ee032807a80fb019403e45778c2a15da2b9c6150ae515d630a85748ae318542b8456f8c2a15ba256c617095912a630b84a88a77176c29d453d8bb614f20b0c08d02c107de03481f68143022c050421b811e086a0b2c08d02c90e3e035838e813b022c04e43bd81220ef21c6c06b07190e4e0358392872301ac1c841fb80d207ea0fcc06903f104ee033813a826f019c09b413980ce04e2099c06702650eee04883ba813f022c04f42978bbe0a5a14ac5df05290a662ef829888b7177422d445f8bba117a22ec5dd08b911662ee84588527177c149421d811e087231cc6130c7112be30b84ae8957185c25544578bba115a31dc6130c7514fe2ed853e8a6f176c29b45398bb614e23cbc7af0f451c163d787048eef1ebc3bb478f8f7e1e9239dc7bf0e751b963df86e48ccf1e9c33346a38f4e1a8a3b8c7b7205119863db86608e5f1edc3c747178f6e1cba38ac7170e291bfe38b86fe8ddb1c5c37646d78e2e1b5a3b7c7710edd1d7e3b8875e8ea71dc43a9473f8ee21cfa396c7710e591e263ce87888f031e743c0473d8f3a1cf2395c79d0e551de63ce87788cdb1f2c33647838f961e0a386c70d0f351da638687688e931c343a4471d8e1a1c723b3c7670f3110ee3cb843a8d871e5c36146658f72199238dc7b90e351b1e3dc86c68c3b1f1c30e47bd8f8a18723d2c7bd0c391e7e3e1861c8e971f0430e45c18f4a1702336c79f0b8110ee3a5843a802f19b400b466b8cd6005a333c667002d199633280168cc3198400b4fed81ca01947f64fd18212019c7e8506182de416282fc0f1009a02027fec06f1ff93dfe04b8f7e9efb025c7be43c581320f12058c093016102b604980ac83ff01bc0ff43c781320f1a1e5c0990795080e0378202840301bc100420580de0812111c09704450e5e0388396810701b4041408980da0222055c093015502a604980a8815f024c05744698bc611a2042c06d0109045e04a811682d702540b54f4580a2)) (q (ReplayFast.packedGroup 6 0x3474081808d02de058a682c06d1a6234d468281711a7f040409f90c69a63018c046810902ee058a10ec0d1019a01bc0368063004e14246b58d311b46087469f808d02ee1a7439483cd22e2367210ec0d1019a1424036806f1ad6368c2a38071043a362c6b984750c0a180442b4d7380e201bc2e685d10baa157c15d8856843b0334036806f1ad6368c2a380d1019e009c16d83171ae60a6c0dd81fb0d9608741e68d9ca04f0e6c1cf8427085210ac91680d1019a01b401192491afe36446c690270a12496431a806d1a5201bc6b18063011a05dc81b8d850c8640d46c950278046006421f84d9204e11a2923c0d1004e491a7e0c0230032048a6c6c06d07360e7c694839909363d4c09e81551a9234440b881011f3e1a9c3988fc1093a3e6469c84bb1b1a496e1a383ba9f8301b46948171019a008c7e0925982d634e27e0c08d1f8149269249257873248fa85bc0cd216d494603182a10fae3f6a924c39924961194924839b245a1fdc92852558f56494e37b8292a4a348b4927c47d05951fde2f1863305da20843fd87f70c1e1eac40b8775249b07742c1853ea4930e6c1cf85e3073201b46bf846708ca492432e91d72497009c00c858706fd4926213842b2492033405f813d035e3f22924c06d1a4e343408080cd017e11f486381af02e2351a83ec09f20fa0482923c587078d431e7df847d0fa500569218d80800f005400390c69e1f0bc47875245879e0e0a8dcc583237148de1d08e489a2301c4688839f0742385a688c07100da344c1cd8d109f9301b491b4131826204bc7e45243873e0e8478852418cf61c7c1c6523f804e00641c04247850a091a85fc341217d48f6038806f00da3594767ce9b041e3b3274ec06f00da35a474e820f1d9d48ee8d782928de71bcc137482b9056047c417522d80da48b409e847b245e184491992379be248dc686806d247304fc69352379be201b46a34df1a46e050c0a28df0a46f37ec91ac1411c5104ee09d81faa467008c00c8128a4630504722522f819a02fc0d44d8b80da34c41508d8aa45b12243ed47d185e21e6418e87150fa148ae00c80250b1607aa914c1011f7d489e0a181451be94896180922385d20cea8eed1dd0fb5488614482baa43f064c6a3521d80f2351a90dc07100da390c6c081431d0d4866106820b1d45485e10687dea42b01c40368d81041a3bf2909c019242300940f4520f8c564662906c3b5011108767f3856d0439482e3408725073e0e34004c00900f9198e33181f8a41317442ea81d0a40f088c144920585d60b82901c1b503f148062169065a0ca1d128ffc04d01e2020a83ac05320e9107e20f8396a14b194485251fd87da47ee1a783c4a3f303ec19591f78a3a06b28fac5ff0c8d1cd61de85910ece1cd269ec08f011a35c416d8d3c85f3060417c51f380ce05fc7fa51f181e602a2223c44706ba175a7ccc177021204fc7cc51ef81e202128f6c19323d743cc30751e9a3ca175a8f3c1a50a45479620d835d078d478e3cf87890add1d763c4875ca3c343247a7513185d244c28efc9291152047c4bf51dd8ff6047c40551db8f561dd429b51d98a5214ac5c051d785d218ca8eac5950bf619128e6c43d0c0a175a890c58123993d9e32f8f668eab013c043445b86d61d5422d85bb0b7e14f48d782948eab1d443aa87790dfe44828e9c36b23a314a429b51a18b6216cc8d051cf888a12fc8938474a39b0da429b51cb830a453a8e4c36b2225471e29385810a6e0f7c39f877a87cf1e7c39e83e6a24b44942b751c5899613a425451c380b202c28e0c77d0dae08428dfcec91dae15b476e51bd82360a5a8ddc5f10a5619e233bc5fb0ced376e1168ddaa373076429f45c183e617028dbc5dd1f4946d63a984568057024c00d8097005646628d9c093012e463c12451b18a7246be3bc86faa32f0bb4049809704f6465a8d6c285052946ae0ee8f36a35309a42d551a78a5214e28d2c43708b1468e1dc8574a34311648cfc2950dfe1d528cec03900f5466e2a785d6a33307a412851978b12093a8cac79f0ef214da8c9c7890ae14646128918f803600ac0f4518da1d615c28c5c099012a131e22284ff098d462621b84e91e79072e2f582a70c12072c3da518781320254827517d852a1bfc8be5185807201f4808879ca3070bb413d833ca303446422b517f8bb218243d587750f1e16d429c517d8f6a18228bdc25d038e08024f8c25722e927b64ff89f106d227b27d2c6130afe163c7d251798c3e07360e681cf0bad45de2eb81cf05c945d60df82008cc301a40da8660a1370d3484d517381f60cc41405171881e0d1c2a38392a2df0f1c1e684db21f145b6048840d0ee145ae07380e91d5145a607a82390159459e2f6863aa2cb03ec0c280d8a2c703ec0c380d8a2c30cc41948f008f931f243d4515f9e6a1822436c5290a7921968a780d9012a0b92431c86510c60dac436486586da0d9c4324f1d86d20ee478e515d9ff6183285ed0bd0719456e01c83d3013d456625283baa2af016c094468f8376027434782188d1b1ae4346809ea2ab05dc0848160a2a70964140515181d2100c7df514f812e097c06c514d8cca19f28a5cfb301393efe0338fbea29304048a3c1771fd21adc0b05145836e08ac10c51438ca619128a0c0f702ae020a89fc52d227b180c2eb513b84f20bb42c59139814a) (ReplayFast.packedGroup 6 0xf3c2184da5893a01c40368d131be605fc20380e900c6369405d432f865e069a6d2c0bf00e2006404580911b4a386c1f680aa9d230344038808b012236948fe8e1a90b321647114e4180e21744712c5cb08e90876072821c9c4701c4036925708ce3434707839f1c21387e2e784748ceb19d422b4e1581ce08343b88fbf0cf6001403d4df7853e1e6a6f5cceb1bcb0e8466d4dd5a35e14fa6d1c20b213d36766c880e700e201bc74d8dd5007a08b43ce901100f53646134820d24791f263e48ff69a7f137c1be4d1b817e0064055438b836a08b41c54d19817e0064054438b8f9602841c5868b0d9a07e20f6c20903d91f1601380190bc60e02151c4cd2349079e3e281e70545343e23b92329a133a2c1cf8e8697f73a3c1cf8e9090b3119c42c41e788ee079a42cc15524650496233815502491f161518399004e006485087c5054621645fd806d1a12342e6bf839b1b0534266b982a297f70e64013801921420e7c038883300f21f9c430c1551a71216615181e710b21f1423e886097ef18149104859854601c40368d908fcb16cc14a47d58f561bdc8d642a38faa0a8c038806d1a261f1443082a300e2387423e92571a211f56151807100da344c70e83a11a220e643ea848d247d1f5603680711a2637cc70f851d1bfa050c70786110fde11dc3f184f709e21fc43f28ff7099a1eac3a6845e85470a8c3e288590fa9222610688328fab0e7c3ea48618fce01e441947d58faa01bc703820b106521661cc82a3073a0e7c23b8d3e8697408c81242a385460d26240922c85471f140368d1905460e6401380191a2e218468842a380da0e642358471054611dc68b923f1a210a8e0368d0d0732222c68b840506920d2c15185410ad10a8e3ec82a311110d2e06680bf00da03b40778d071a160cc40d7434980da340c06680bf02fa05c468788591a0d0a8e0368bfb00de34246818bf717f2018c14f82a31a360a0c8cd42a39fca1c8c1c9801306960d2433482a31b190a7e2a38fe50e460e4c009834b069219a4151829f1b1b182433687a88f8b01b428581630f8a363468b4d958e4a1c8c7b08fe500163e7a6c6c50b1b1936466b98d809b1b3f040b187c500da05546c14d8b8a5215ec29c472d8c1e1fba2a1c60f07461cb43d941318b4e04362d48633065a0b2a085c0630d2a3fd40f686651f7215242a1810b021a07dc33681310f5218243f74d33819a02fc0d48e908f8b1f146998d7382aa3f026b5c2ed21fd359e32e91d69aa31bdc14c47c582c601c470e8d3302c61f143ead2131c051f160378e071bea48b41058d511c161f5441c860f0b4a1ecc712876f08261f1428b4d5180de381c105803d1c4637d49168d51063220e430787b30ede145c91381711fd935460378e0701ce06d41058df5019a215c6ff922702e21e9481286d1053619ec70a8fcd208207e42a38e2490af033405f8856905b20e4416860f09a63dea69fd23f1c3134ee0ac922e9a67058c7088d33029e48ba699c399245a34cc09e921b073a126c2338e4102863a12699cd330fb534e678b8d35873a3c52699c47d03cd1536769820d1df5079e01180190255058e1cc807100da009c00c816303ce3604921854d2142383a2a6c1e700e2058c0368d811e32390c0378ed5085210ac066811b02820404699867b0cfa1a0c3528fb30dea42c47858d351bca34e42a691f902b915360b1806d00e2079c6c08e430282153269cc07100de3b5405f80191dfa4854831826e9a6b01b40388d810076027a699c06d00e23604721814100de3b5481292131d5d087604580391fad079e21383a102c60e64916807103ce04f4699922f043a39240a18e8e9a67079c09e842702c6033405f8d3103523412698c145028637da682c0711c5605046fe41e7884e0e840b1842908560e64038806f004e00640128d050a9a11f41c08d111c923b840ac81011d1e04d43538f611f661a048128feb1d723c0c0f38225047e1e746f54d2d8faa1dc23f6c2d90bad15361d08163245a1fbc30787ab0f621ea43ba87811e561fa42a687eb0fda16342ca87f11a3b179c31c454d8bd2149c2a6853b04161f7a3f6c07100de18042af85250a6e15ec3f64d0582aa1f6a42fc2410501109e0b1806d00e2366468284270856217c09e815502b2344c6a5806d00e234ac0b892289a0b01b40388091011a365469d84bb216d217e038816300da033405f885f0352352a42fc06d02c601c46958171245a0e6424d842708563f0469f8d1290b30ca40d7451182b206a210ec15508ce126a0b1c42b0852109c1cf90270cba168c1cc86210c46194410e816310be144442c485f893a033405f806f00da018c6b08d6b1a4612ec6b38091068e0eec39b869d02e2350c42bc159035d1446222849d00da215c25d85111a66217c6964857819e0334038806d1b4611d42a386050c020c5c6c588568a23009c00c851110c311f41c04511893a48b406680bf00da126c0d784670a2235446a6885f868e45c481f83ba8a2314443ed806d032604fc42f886117f62fdc68d8d150bce151c1a387350ad6182a42cc39b073e109c214842b245a033405f806d1afe36446c684bb08fa0fd40d787e110b2064c6a44163873210ac213839f0736409c32e86510b46087424e806d02c634a46988d3882c7127406680bf00da018c91f846708fa06bc6828d1f1a06))) (q (q (ReplayFast.packedGroup 6 0x3b5403181631e3205fc20382b11dfa345c7f58d2d0cf50ac603b8bf700ea01c472181410202041478b80e902c63c640bf840703ee033405f832b035907de0388e4300de3b5403182b11e160a843eb8fd882c701dc03881051c863c5c0378ed509ca48b40b1888b03ee0d8417782a10562214a1b0c0711dfa0644785832b10b60c84801860e83ef2fdc03880771e2e13940b1806f11123b5203bc3990da21f1403a8bf7020a0d8403881590c22484c6a587d3028201dc71e8e3303ee1fa46d441f780e201bc0a08e3902b200ec0da826d0fc20c6434586cd03ee0a6c16247e9819a02fc00c81a7035202a4055851f07e63d9a3f0c22d01391f4e5fb8075020a0d8403886d12426352c308815900761fa4074807b0cf61a943e992171c7a040485891611e02215c431851d05363c240bf81328fa701c4909861106c200ec0378e391d9a0404038806f1c7203a40ac87d300c6352c03d867b0d4a341476f817d0ee2109420187e11b3a0fb47724d0580e201bc71c81590652218c42b829b0a3a04cc0bf8ee890c70ca416247e997ee0414038815906c201bc77392171e0d1b4608280cd017e05640d48bf700e204140ac8deb019a02fc28f85210da20cbe19786328da304145fb80750c22056436881410fde1fa423b87e28fd3183c3d585790732161c43187e10fd2135488946d180e248dc726436186621844121c1590595078e0be86d0820b2fdc03a8071020a3a1c0f18e7f06c2346c68c824300e2320468183f11a651a8e2d38d0286c301c4715810100de39d408d8d0500760e640318027003236ec04580dd0d461a2c04e809f044a0f3c6948e6d204a06d433e86650d420d840908e8f089e0df2351c0711c56040408d8d0500760e643518121089e48fc699ce8f07423a4a0f1c075020a2fdc0388e2b0202046c682806f1cea3fac33e86a1007604842278e9300e20e64013801907420e045fd410580ea2fdc01d839900e201bc072814503c634cc05c817102e6390c71c8e4d1c7a0e843478feb041a392433d867d0d0a18447e686a10e9237bc2278121002204140fb81cb111612343f74def804e006470d837c9a672fdc03a814500e201bc6998ee71c9a3c1c6d2c1011b4934ce5fb8075028a039401d839900e201bc1d0868f03321b0433f86a31bde3fac71c8d331dc137be0388f031c7a34ce91f8101089e048268bc07100de485476a468f8a16345a0f1cbf700ea05140f18d331b0d078e0388e4d00de3b9c0a280e5007600640128da7204a3b040f18225047e08dc6f7868f1de5369e08090229b4b408c7f54d998b4e423a6cbc46506f9364626d83fa9b0f345c4094d81817e006417580a883e31aa408087b703e2199a6bbd0111fd535ce83890c490bf033c05f885e9a973644038923d1a93082c7534d3f80e2006401281e9192934ce24187da9a5300648344333819e02fc199828097ef01c403680751b022fdc6a58d291b2e142c03680711a5605c4080813f1f3e1aa436080ed033134a603680711a5601d46c08bf71a9605c4080813f1f3e1aa43608d9701da066468bc50f02c5345605f8019047602a2689c08f03761992688c0411a1f037c04f4bf780e201b4695810117ed342e31a831697ef0564037807100da359469580cd017e414c0d38d9906620ca40bf8d791b0e365c07782a1080e19a45fb87d69a0f01040904cf9804e006426e8d3e88c7010406f907c843b15fc305412589c210f42344075824a01d4038806d08c601d40928d730439314e038806d1a92353c1cd8d4a989f0e6c6b448619a020e6c67f48599aee0e6c6bd47f78116038434e47f180e201b4231cd0b1b010e2e0368d29073634ba10ec06d1a22345a092c21d074204940388f171ae6387219ac22d014108760388075024a3c446b98e1683eb1ec430741e789de1da43574125873e0e7403a80711c3221840f384e5073e0e742088075073201c40378f151c96338c66f8ee30c2205fc687849b08c611d430285fd1a66018c07281430fa61fbc9288df70fe101d61cc8027003201d41be847d00320e6401380751c4618441be846103ce139403884750c0a0b1a03ace2300460064092833500da345c711861103ce216419a81f51bea05fc26f83cf08220e643e2806f043a0e2c6d383ed1c0e314c6278e0b1c4202441a3807487170e643e28411079e137c6fa817f043a0e2c705421d8b4e340c1998da70072037467c41f5866a079c42c84111c460e643e2806f0fee18446fa8e0718a6313c0bf821d1b4e0fc41f683f31c420d1c6818e0b012201d610680e700c638547f2813d00ea1c8c0858393002207d43344d03819e02fc19982810b52429a10ec3990f8a0f3c01c80dd0716382c2d3821d19f20cce199909699f3033c05f8063050208943e5421d879e018c2328f53043a37fa1c5c0dd007201bc703806300320094106838b0f96416c70147f780da345a19ac859073e388c0f383cf08220e64013801907020cd40368d0302fe034403187f71a0e03b421887410ec245b43b884ef1a2a022c24e91fd19f11fde0ac8477245d0cd6013801907320e042328e2310b201b41cf861106be079c06680bf0a16143c2c38d0702b206bc19a87f690b3388c0f3807110b23874689850b0a1e34ec6fe4d1380e201b46898df302fe101c074839900c6009c00c8da51d221a743a4837f1c37) (ReplayFast.packedGroup 6 0x414308804900ea042c2a486a306be1a3c1d1872b0f621cb2347c075007611dc03a81050092042c2a486a30c220e643474549820a18440858399009201d42a4803b028248fc23b868f8a2e3de43964549820a484c2a4861102160d7c024807100de01b41d18d691aba1cac3d8922f0a3a1804720855f0b4a183c6bd82091071152602487930fa648bc23b810b06be01d40a083a30e561ec4037810500da35a430880770d1e1524304887f023e21323e9c399020a1844085835f009201d43f787eb0bd218243d887b30e561dbc1d1803b10ae145a3c9c1050c22042c1af804900ee01d41cc86a30fde1fac2f486090f621ecc395876f074600ec28b8cf910c51afe266843708ad145e08087e70936145c22787d302c51a8e03681411a9d1a3e43c811f10951a2602487da884f1eac266843710b50fae7d3863883db010435f410b80ea042c09f804907321a3c42b87e6832f06d40f6410b80ee0e7c1cc87c50092041403683eb032e48bc67d86d10d46351442983cf07da353404883470f2601dc1cf806d00de350c07781050c2230046028405009201d40808047036a0824330810b0e8205fc2138430832f0fac03b83990092041403a8cf9032e14843e2924b065f033405f832e832f009c00c9137073e01b40cb80470f25065e036839f19f60fb46a6834707e60f3c1cc87c519f21014080809100da1a8c6a280ef0a16196c21886330e86484c0cb43eb809201d48ee83eb08ca0e64013801906fe026c1cc924b07f50fae03a8077020a01248ee846501c601041cf83990f8a01bc036882d07d620bc1e7922f1a86184408692131a8a35041048688905f0e6442943eb81a2009c1f583c6905b01d402487d988ee4772024c04908fa495a3c9d2131a8119d625d816a8697171c0f8c5c308e9065e037806d00c619940cb81f1037606dc6a941f180de01b46af81b51aa9065e0678025047a088a024c077069601b40f88859020a056462980eb02e204f403a81010f26065c036831b1b1234f40368d8f00920d040b886750202018c3ec8fb30d42344c3328d71036a357409083671a1e406c43047d98d4e3e7a3c9c077069601b40f88859020a056462980eb02e204f403a868f065b06640b88101201507c61a5810502b201dc03a8c530c2207c42d3806d0c5618c4196885f0666222443041f180ee01b41a58075020a16943c984130cea151c0ac8c5302e204f4080801903e2363c60980ed0d1e3664416808f01161f646b68cff09be45a2416c0cf019a01b40318fd90d3a0a6c150870d1b0a164c1938d0a83e301dc036834b00ea04142d28793082619d42a3861102b2314c134813d02020e6c1a08c191b32222c0f881631ec60e4a0f8c07707360d2c0368d9f0a3607c44198835105a0dac270882e911701b400c808f011602446b88d011b360fbc8b441f180ea01dc1a5813d00c607c441047939b420e6c6c941f18a8e104c0808341009207c43c985931fee1ec47fc8215036a19ac7b0816321621f2233ac06f00da313c6b14389811602446eb434b80ee0e7c1ce8075007604140ac813d07321fc433a886301ca0d2c1c48da700f61a8c9098e9c871303941cc839d073e1fc46d292131b4e40943518ea88697484c080838901ca0e7c0378dd9069637321c4c61101ca0e641ce839f0fe200ec080838920f2222c74e43898c220e641ce839f0fe200ec08083891b4e3fac754888b9b32169c1968333111308946b9486387320e741cf87f100760404038806f17f639dc4318dbd24260e24737486390c6484c737486380de39dc01d8063036a346c1f983ed1a063a547408091068e45347f54389836a082c04580dd204a19ec7e68661071207e233ac077020a120c1ce8159027a0e64038829f0cea2fea14fc399053e19d6232923e853f132403b839f073a041403a80cd0046184414f84db09c205ac7328f991042202c30784370ce9216e3a68456853f13240828077073a0e7c3088cdf19c601bc771817101ca02fc0318019015637b404588131042183c3d9876f0a26104470a829f1e0a169479047f18f8a33823e9d07b0d4d041603a810500da01dc3e98d27073e48c23e9c075020a05043f887d30732215e23b923e8fa7041409e8075023648bc7e4410580da04141cc8d8300ee0e6c6bf87d3247e033405f847708fa06a2429c02700320dfa3f4c48d034d1f5e1e7837c8fa704140368d8300ea349c0808d4702e203b43478fe900da349c0b886c10331041608280e700ee0e7c77f810501ba01dc1cf8399017e01c400c8d3919a237a436885a70b52423431946d1804e00641f88d96820b01dc1cf806f020a3b6481292131d65041633e81050da201d403b839f1c8a04041cc86a11f6600ec01380190fa60df468d844f1a0e37a23e9c3cf07da027c6f446d180ea01dc1cf8e45020201bc76c867d0cf600ec1cc8063004e006478d8091068e19846898eb31dde48fc232837f1a2a48ac1fd436182e20ac60808f9e83ef05d40cc416382fe3e7a082c077073a0e7c78a407780e22fdc03b810524863c5a082c07500e201dc7218bf7028201bc76a8019004a3c5c07481050cf640940f48eae820b01dc5fb807500e2390c0a081010732041478b80e902c6147478c817f080e07dc290851f199e1acc9258633059e4554731416397ee01dc03880751c86050478b80e900de)) (q (ReplayFast.packedGroup 6 0x62c33a482f8cba460a416c57b10d91fbe17887988fd7063482047e7899a440a3dbc0670f6d1e9e07c87a68f3b03743ce47e385d23dca3efc6550fbd1ebe32891d48dd701348f744b9831612e2371c64f1f1d12b605580590dc508ce3fe85790b1202be045808f103e1fe43f38818800f02bc003808b012216243fe823303ca372a119c5890fdd02de1e483c7087e02ce1a78468800f1ff42c480af0fc60f3c045808f000e03142d383c70066008405b4007800e02bc045808f0ffa16240f280b2816f07ac059c7ef1b81001e3fe85890fc60f3c00380b1803e008411180d7078d001e3fe8233000e15e430a8091011e1ebc40d87eb0161001e25687fd0b120ecc05787e3079e02cc05b808b044607ac06b826104aa0f1c1aa87ef1b9a37246e88cfd1b7e370c1cf8547041a001a256c7fd095a16241d980af0fc60f3c310808d011600cc0e083c70836105c3758dcd1b92374467e8dcf1b5a36fc1cf82db0a8e192c6e3881b0c6e158c43546eb8fde1ff2058c52b0ae902be3fe84ad105a02bc07980f1018616243f183cf0166000c048808f238602c400f805704463bdc7508ef11ade3bd473d86eb074241943e0482d8ffa1f8c1e780af018a0f1c0108589016102be3f183cf0b1202ba415c4c10baa0b923f7c8330dd7076c0eb884284671f8c2bc80910116023c415888f03ba08cc375873f07ca0db41b4887d08f221a2371c02100aa44441e545a7818603141118033078d12b63fe87e30c5a15e404680910116023c27285a71056223c0ee82330dce1b8c3758f850eae1cfc25683e5110a0d7c1b6887d087e1fba2d3c7fd0bbe15e4045808f0c2a20bc41a85a703a61874878882c8b4f169c04780911d42022c6ee87e30b120f3c776883d01e220e241ec08b011e02446ee80ad009a20e66b7820f106520d641787fd0b120ecc41a80c30446007c0e085a70122022c41c87e3079e02c241ac7fd0b120ecc41788350b4e079404580911073372c1c48de1041220ca41bc42104c2036241ac7e3079e02ba419c83703ba20a2417c7fd0bbe1f8c2c48615079e18bc2bc80b3001e000c05b808d0122022c0478419078e0f240198021069e0d741aa84bb03d620bc6d88e551cba397c056913501e2398472d8d370736083c03f867b0e3e0e3c295910c905f023404583b30446030c12f8261015a0b846da8db31b5e173c2a3855f103520b63f185790122022c2c4884321c21e2c39f83e506da0da44208479107920ae2c488448fe3173c16f47ef88d2046c14c47eb8bbe43aa3f1c7e30b0e21ba3f1c5870fc51f9e87081dd21e21e323f1c5890af2022c047883f03ba21c4119910b21c11f8614482b28fbf0c0c8fa47db83b2160c89647d984ae08123e9c02f003a07a23e2c2e105ce0bac7bf4793837e080a396c00f0719198e0738007800e198a395c421031a190c28446d189fe43e2357c6530c911a8e02d812a8d1f1334347469f86da21b2347c4d512d91a2603680f11ea118fe07890b88a932424488836d1215148607184090f95146e2eb83510a2f14bc01a43eb8bce0faa213c65d0b550fce2ab841e8767071c7be43a39d9e08346a4438b81ee4832199c41909761422197c32f066624040ed89108667075c0ec8928865f239c47c81dd11d10a7e12b820083f30164054413186821014857868b0e460e32086c0530766020a085c0f9241904162c0853680ef17a429391db0c1101d62c08f3680c7151c0fc404980da01240828077019a02fc086806300ea144468f4075873e033405f85111c59018e14f810d0092041403b8075073201bc197803b073a0e7c0a2813106660f3c031810b1c7636ac6cc8d0f1aee38fa085c4e1073248fc085406386660e6403186d10215018e1e78399073a04c40a280e5073e0344066806f00c6042c71d83f307da340c3198e4f1c7e024420583471fd619ec38b8771077605cc0ba849d1c8e394431f850886670e64013801906fe042a197c04900da0434197429f820a043469d806d009201dc03a829f1a3e0cbe6c38d2e853f34ec318862b0c5e046c037803b073e38ec9098e351c5a489c07290250cfa3ecc14f8e3f1a060ccc6d5822501390a7e3f08d811b5504c63e28c62821b0124086806d0262484c6904131809201b40868399020a01dc08587c519f2184403a8483026234940378d2304121f7c23b882a821b0e6403b8049021633e408280750236009c00c839f0c2204347169227053e12341c0429f809201dc1cf839902161f14082829f026238fa14fc04900ee0e7c03792171c75043667c87c50a42492c0ac832e82170e2c1ce839f1c95012603b807102160e8c1ce839f053e01245fd851d1e3e05fc2134049853e041403b83a3073a0e7c085861107321fc40378ee300ea050402481711b4a109c7828f1f0b4e146c086429f820a01dc1d1839f0216184403a81410076012408d839909361cb421e87b308d21dbc14f85168a87138423444278a1601d41d1814100ee0e7402481010822058c23b86af09021f8c3b487ef09de109c30743a380ea01240858689027e1f6406680bf0352314a085c049020a01d41af810b0c220e8c09f87ef0a860414308804900ea0e8c09f817102020e6401d85490936113c34f45498a160e8c0728075020a1844024813f02e204047cf86a90d82066c18c82ca87470e6401380190702) (ReplayFast.packedGroup 6 0x34e468a8cfd1a5221c455b8ad11a662b3a69dc437238934e65578abb158a2b5c56c8d33886e4714693c5e721b5342e2fe90a480c308dc06280d1044202642b085670a6217dc24481270112018401a82910892175a5cbc5f3214907c620d83bf01aa0344175870f03e2342c5cb4d1f8a52179c8254d0b84720ffc00e8d01875e0e025cbcd251eda05ac10f85a9172d33fe4388a8e99f314a468f8536972f0bac31985c70b924814570d10f062d1c3e85286511a6507c61758d431a4a08847b68099076e16ac30f865103e20ffc053870f0069287e17787c893c30c5c44ec449221d1f462c7879a8e1f0a4410f870f240a1f4418b4825823e22723e8c7d10226443a3e8c44902311c3e148821702be045c67f8e250bae17946a58d3b130517060ed8a1c83e30fb4129805f03d1063e11e8d25042e02641db83cd004e0d6c1ae81f1104a09a411c827d046e40ec8648d550c4618a42e0818f0bbe1f4417782d706220c2c2eb85e513c225544d7831d0e261c3c3d68f2b1f2a182467c8be08fa3088410f8217076e481490385cf058619243e885df13c32e5c57047d18442087c9038955135e26644f08a1f03b6263c2748eb4831f085c1db8d15031e0c441858d0a831f0f341ad80271eda34f40c745c1879a0d7411b826906b6349c2e08d01079a0d3c110821f240a481c14185670fa2085c1db85df1a722e5e4388995143f262c6a989a48fa3255450f8ba1176e2bd43e88b96943f26646af819113c20c8c3898f850526282e0ed89a093c3287c4f087d11415357e4b388fb1abe2f1c5f68b070fa313a43e84d5f86d6076c75e8e6b0a1e3aea2e0c3cd06b60d746938217076e33f449685c11a030b5c68045c190b6088410f8217240a481c14185dd0ac221c42ee89d5156e2b445658a79086e14ac2f6858f0b81349e2f98d269aab0f341a7823907fd2096110823d079a00840f488249a4f175c16b864899f313a45e94b27862234da412c3b7047a3db469283cd004e0d6c0188021025607c41758221104a094c1f78099043e029406c8d2719f12b862ef8b27050a21c45704d4d9e561fba685c92d1a52249449789311236248c21b860d1f1a4712593c5df1a162c9c30a85df129a255c4ac8951086e179c2948f892389349e175865b1a8a18cc8e58d2699f30bac12980a519f234f68e58e1f240933e617582530442087c10b818f05de0c4418581ff058633e42ef8d3d10e226544d284750bca262c4d1893f09d244ba6a4c0ef0d2534f669e8e09111238147008209142534f67ff815d090e1baa67ccd15042e33e455d8ac515ae2b6427487c89a73177c4388950904b350c1f781e904a507c611e83cd069e0d741ad83b702be0b740f882391a9a34e42ef821707fe18a42eb8d3d104a34f42f285df042e21c46a44d5389d21f4449f4d4f8646400c3044d39869e0d741ad83b707fe18a42eb85e5124a248c69c892e9a9b0f341ae835b0bc23402593cb2710e22c8a0f8c23d04420bac0f882531a5a0f326a1c5e1223d34b601081e883e308f41e682dd02be0d741ad82eb1eda085c1db83ef1a5a350c0f8861f0cae175c2f28d4b8bbe21c44bf8d49931634e44d14d458cb6148a6a1c1f10c3e195c2eb8d3d9306179469dc98f135a34e686d90d49a6f19443248d338b8618ca696c21703e2195c67fcd1519fd07c60f886329a5321c45604d2585d6087c32e827b1a460f340138031004234946948d2d04a534be2aa90469a5b08840f44d2984f6348c04c80a507de03646b582ff1a4f17249024d2585b605ac0c1833a9a47106c2134d218bc244aa68fd1230ae908f626d823d21f1346e295858f0aed1f563ea860c9a3343cc3064c53817e02946294d1790c6222a68ac5d90bba2ac2689c27b084d343e3d58ff69a17177c4388994980b019c7ed481d823e229a11ec23d103a3012683c6152219341686e860e9a07179c79b4d018bee175a67fc92d19f321c449448899c2237ec2878e12903b136c1ff83c10786085c0b48221103a222467c4c4f8092201240ec4db07fe18941e083c30132313c2ee822102d2136c1ff83c3042e02641db8377006a205c438881c99fb2aac5578cfb8bb621c2444c099076e0ddc4444cf98c4a0264627c3810032017c627888a99c7064c44c4cdf8be61922602c23d097a136c1e083c301320bac0b482210c6630144458c53806a0ffc02f8c4f84fa094a602c5c310c530062bd860a847b136c1e083c3014e029411e4bf784c216aa445c21f02ce036211ec23d1115209630a882512fd222e10b8099076e05a41108889806a21ec42385df10ea21c630a88258af621c211ec23d0472209243ccff71359217e22c85bf05292096412885e90e314a488648258132194432b85dd043e059c06c881710e2207430a882510d22082438c57b1039217e25e885f0c6521b64d7886b8c2621a62f3860a90c701c423a48619ff6183a42fc2db0b8619242d582611fdd15ce30a857290b7184c30a8ad890b31854305473581d24802207c40f0e6907b606f81ec90af189c907485381d2482a426c369238d1f162e987c48d3f15ec34f468981261a2219ac0430669212e0a292348fef01a43fb48458af6474a420c5e3239920fe0719076907b09648b248398212451a41ac4cb220920ce07190928f8303b43e047b980721ee21c5c15707150cce0c583328ceb)))) (q (q (q (ReplayFast.packedGroup 6 0x18417583b70c2a37dc6fe89a31bc225da6fec57d0af62e126f0c7bd0f3e0db439f877907ca37844164df78c2a01846facdeb1bd937ce1b68def820a3cd47fb4ded8bba21826f5c57d0af625c26f0c1d3013609426eec60308e936fe2c78dae99fb196c26b90f69893106c2d54ba1889a05a4260486d83b644b2426c42910991f8e32e83011a6e192425a84b38b9e1f8a1f7c21700c20bac1db886d09660fba4f0c36d00ed0fbe3d783ef13c233ec5d08bb516d22ebc29385e900ea076c5004ba199f625d41b68581135a1ebc67d8077134d27863d783ef13c237745d449e18bbe063e4b8818f133d0fbe67e83ef0bba278467d8aa115a60db42c08076896719442f085f319be350c32282d7096647a25a4c30d0bfe19224f0ca9d159a063c565486d842e01841db89e10bbe21b46248cfb16d22edc2c086130f7a1cfc67f8bb5090a12045a48ba106d236fa67fc5df10d531262ef8b65175a2ea40c786130afa2e9c68385af0ac236a45d5486d93c2085c03083b71bc233ec2ef886d090a0dec24481271ffe25d41b68581189233fa436ccfb0bbe25d42c0886d135937864f0821700c20edc6eec9711342177c30a818f0afa341c3de85bb0ea6115c1b389631bb3158c4cf4da98bbe182a0c7c57d031d33fe88c845e93c3085c03083b710b633f42ee8da9090a27842448cfe9b7f10a41ef4cff99fa24b42ee8cff10e21ef454e91df0ea60d9c22f4cf9924224a41b68cf89b530edc030821707de33f42ee8da9159a2b646df8aa09b5317746d44dd7851244fa6b4cd6915b136fe2c0886a9b5333fc438886b15a10d561aa8417078d33fe2be8cfb1539278667f8a9087df2b3c67d8ad6819f026420d82671b49018603080cf048a0344175809913c2188c1f7824f04a209d43e98dbf1b52374406a8189079a3dd46964dd182d6421a6d4c2df05c60a3c6d481e89b7f0bac3f883111b7e05ac85285cf05c91fc63f886489b9315ec3c74ae185120c2c16f49e1819e278406a83cd06b60bac0308f6d15c206246dece1f05c92b8617580d5079a0d6c7b68e1f05bd27861758061019e09144f082e305ca1724147828921ee194418b80d704ea0f34696824a93c30bac03080cf048a3db40b5803105220f3416f80d70e1e2782122c2eb0cba09ec125824f1a460fbc12283cd0b9200c47b582df10c706240b540cf80c2136c175882b02ce218c6d984bd1b7a01c40678dc915c20b7a6e4c2eb09b620ac03884bd1c3d36f604c80610782136c175882b02ce218c6de8169097a350c1e1903b1b4a36d412581c303a60b7c6df83090c3e07142f28dc90bbe37344d289a3127e370c7fb4dcd8c2a14a42bd8dcb9eb214e26e4c941135a371e3048dc3850a495205fc2eb0cb6351487b85c90b860b7c6df806f017e033c0d383171b83056415b4dbfa076369413385aa9b7b0bac26d8d4310c624b468a8931125224bc6ddc57b10d536d681d8035014e093a6d9c4db07820bac04c8d6b04f644ec2e385c90496093c26082df014e059c17e921101b1218e17584db0782018404c8b270ca234dc18790f70b8e170c4318da49b5f1854294857b23c5369681d913901b1212e060884a9a7b34f43044d9b8b7a15d246cc5d90c2a2276683874b0b5e4362162c2210132366c0688d271e520b12059c099006a048c05942c59b360b14270821f044234942f182eb0c66194469380d108fa227446c4d2789c20de405383fe91b3048c46c489d9eda00c4148889d079a481406a831691b30264234834f006a0a4408c42c58442366c06880991b523ca416248898bfa175a162cda51b360b6c27085e305d618cc10b865b058a060c0d6884b82d6031401883cc858b13842f186330cb6350c69b8da91a4e36bc1db8cfb1b5212440af8f6d09c211a41a783cd018a11d4887847d0bca0b1404189951b66182444487ab0eb22364425921f12a12366471883511b136ce5e48bef16122cdc2748f0e9a4f13842f186330cb6350c69b8d269b5f043c6d5c47d0245349e0af83b71332263c4d789ad1a4e20d26d4c01d0042369e0b580d5079936966cd8d249b430bb46904d9f8f0e1ddc8e84d9d8bb2176c567449189c20dd4248810f08d1366e21f84e109820f041e1809902d2365c21f80190922313a6ccc2f11a31219e0248866892313841ba84690922048a6cbc169044213844458035014a0de41ff486585d6087c06890a50c920f3416b831106b60d741a785d710ca18a405283fe9b2700c401081289b1f046c14a4d738bbe35ca6c4c285052d034601380d09b0f09a41914d858bbe360610b88709af715ec86b4d778bbe21c45f74d7390e22f226b8c2cb191935be2f782f10c75034606883cc8c9b0c342ff864c9adb436c69d4d6985e229f242fc6090f561bdc3a6885e907316fc22c41cb935a263c177830d12820a1430681cb0f561bdc3ac90d5052a047c41c4d63a4aa183a6afc5e721bd35563d5860e9aa71e3c3a587ab1f0a43ea6a8c41b088e0f326a5c489024d34e679d8d3a8ebb1d7469d4d298c22351a1f4c7871f0a0a6211ec11f116107c61ad85f708e9063e2958d0680c308f410b83b7031e0efc20d81f10c4618a426f83ef07d216ac0308d0b1a52177c69c887112fe177c4388995134a262c69989a29a73260c69c89989a7b35443d54d39935e21e64c78437238a1d6c3d688789a53) (ReplayFast.packedGroup 6 0x249c268879f0ef2159c422891e88ab18542ee89951346269448884d10afe1e7c3c4887e87d302fc72483e9135e24544d086130bce07742c18ded0c121eac3ba86f705320a4c22a87389b87370c30643e98a92136c1e080bf013239541f48e5d1a8a196c4a8881714f50fa672a8e490a9202fc72884db07d2396c268899d121e24f42f381dd1b8d396e2bd86150bba1e7c3a587790f5a21147d1881d1b0307746e6481d920e158c48943e98bba0edc6c081dd1b9a13444a78d6722620bec1f485c307661f8415e881c9b031774482890f226213446c04e559c92152426d80bf1caa35140c88e5b1cbb14a42bd860f1c9f1eac3ba8e4e9cb7269448885e70c121ed438a900d11f13956728857b0c2a37b4268899d121e179c0ee86090f561dd437b882d08aa0a62728c6150bba26544d2891109a20872724ce491259067e0cf8f829c9f0cbc29c4e49817e24a44808e4f1c92362a727c7790f6239367fb89309c9713444934e4983b223a237cc5830df129ee1748d6723ce29ea1f4d131042e0fa46bd4a7b8b92067c7c180d9084e0bf453d4e478af6354a53dc26105bd21ee7d1860d14f508762f3821c8a9302fc2a486510f5e2d2443d896b1216260c4c0893912fe248c2be81dd0a56390e8d88e189c7b18542ef8daf0e9616347c286450be62bdc7128a569c1717c479b4a698be2176c305487b817e15243288b490f5e29a443d8975122a269c4a084b513420db40ee8527050a48ec29e487b876e19445a487af10f6125c3d786511c7a38ac2948909126e25dc0ee82850be6382c1494e3d8c2a17744b8899f1346135471e4e2b89aa345a43dc4971c8238ac26a887b0bd225ca715c4970c2a17743a58d171f0a38ac4844e418c2a25c44cf893f09aa17c46d44a698bba2484496892909aa15f45344e3f8ef24742705ce0b0df51f8e17487e29c7b14ac3cf85f31c171e24322858d0add28ce5188a2913c228ca2a4c0bf0a92382c485892312fe07744b584d312fa261c4c1861b1a0612044c24d038a52340a705c4d51242382c26a897912ea38f424089769c7b13544b885e710f7135448481dd0a52186c79b4549817e15244c38923121625fc4c1857f0c26177c3a587770a52077429c485b8b1a16aa2a4c0bf10b615244ba89af122a26842c2887a9c730db471c4e3b8bba1d2c3bb853d0a4e15844d34e398c263d6a719c57d1b111f4648c87d1122538b62f4860a949725e45c189728a9302fc6fa85490c2a17746f5879f0f120edc5258db3134a268c43fcb8310fd292e30a8deb0f3e1e241db897712f22e0c2b089728a9337ac2ee8909122215245254e2b92e224dc712c1dd1c330a141494df58c2a37d242dc901125a216c1db8921125236ce1b6857d0bba1ef43a588710e7e1ddc1f2822b0d3d36263cf8789170535ae1748d2087df03141f74d178bba29a224bc57b092d314e06b80c5019d2e0e295858f0add29a61b68a4b8a5218543a587770209291e88d861c90ff15844cf487b8c2621d60ee836d1eb521465398b0f03ba3622415c2e905120bec17044b5896a160c2c08a4a896b29a42c28b82892f15fc2be8a4687df195c06b80cf8502312205fc3b705d60fbc30d84c91a8612d405f865116921f8c69b8b2721ee0bbc2e385c30982191416d858d019e125c43a887b10fe214429485eb0fff437c2b7449789921344400881310421ffc6a281911a3102fe25a83c107de13241758d430c36026424b882b02ce36cc05f8987130a260c40585e72076314c4bf40bf8992186c26882eb1a86026405f88131332266c4ce903b0bce2654629c24b0a52222e0e98f36892f12d41e083c307de13245d082eb0132088462984971016386224bc4b501320fbc26482eb17420f0c1108c530782125c6b585c70b86345c260449787de134425a809909920bac5d083c30442314c1e08e250cb6351479984c102ce222c0d38497189d38964098e19911643e225ac3ef09920bac25a86511a6e2c9c87b830f0b8e130416d8e191c27382c4b584d312f9382e26a84d112dd12d617583ef0992350c1db84b51c1638944c189851296186c175896b130e134c4be8cfd0b920b7c4bf82ef0a52384c7fb4e2585d613246a1861b09aa13444b7897512f225dc4a48cfd0bce172416f897105de14a43048e138cb61eac3da87850e2a15bc18e858d2351378602b80aa896b0fbc1db821705d613246a18de1130626144c385e7096a25fa6f0c2eb0992350c26a897512f225dc2f38971096b437c6bd43ef85d6026403083ef1bc2350c25a82e305ca0a3c1448e251c262e5c1e38027004240ec0f4824a9c27384c70583169c4b030406a83c7004202ac8cc4de19bc2018471287af1306261430a892312d626042be85e91b5138966f0898300c2378430a896b1246261c4c2857d1c47179c6d44e2185e23f8270fc1db13d137fe0ed8a2093d7076c4f54de185d60fbc6ff86510fe22d243f182ef1bc224b44d689551282183414287ab0f6a1bdc38a8293063a074c70ec2690495386604c84d70e1e0f1c013903b049e43446a24b178afa15ec58b485fa342217a70bc57d0af62a72709c0c301ae09d41e3824f004202aa705c65d04f63124125824f078e015c8394e098bce18542ee860a9c0f18546f64e038afa15ec5bc4dff80c237844d689a1135e25d42c08df78c2637b26f0c5dd07de)) (q (ReplayFast.packedGroup 6 0x13542688b6e96ff0bac5bf8ac115362ad41f2c43707c92dfe2f38b7f0a5235b46f98a9896ff179c6b68ab691c702fc49888e300c22d6626684d11785238e30a85dd076e0f2420088e317de2f5c5c78dfd099a1d2c3bb8dff0d3d238e4718e0317ba38ac5bf48e389a22d644718bb5823e217a5acc2250af6134430a85dd19f61d2c6d78f850f5a3e8c2c987911fce08640db8f2691c7134430a8bcb170e238c21b857d1c920d9c2438b5887cb15ec1b684570ea21de439e87890d3e0f946bd81d30136085c12848518066088a37ccbd517da29cc42886170df12ebe3ab8d3a95eb0fbc57a83c888b7085c22d4af589be2bd46a24a3385d2197404c84df1466359c6a280d701aa348c2e4832b1f0e0b7c0b58ba9805e088a57ac3ef0fdb0f343f690c895c318542ee8bdb14d62f24557c57f1a712a0e30a85dd1c8d295614482e515c205aa067c625019d15ce67d86150bba37f45c28d77166e2f242b984371e7a18dc7924a33879a008426f90c923ce02a23f6c02123e1116e0af828305c9067e0b58dd105c502fe05f85790c42189c31685890b0e067c22d87af16921fb4519890b124625fc4c08939130a07742948e0a946729545578ba9175e2bd45da81dd0be23fca22dc19f1306116c05f819f130e28cc4c283b712fe162448581dd0af22a0a519c97f0a52162448581dd0b0e25ac4f0c5e700e91e363c387772259116e491819f817e161c31686270c4215e422d87af0fda067c4d08975135a27844d3419f817e161c22d862d0c42189c3f6819f0f1a161c1db8a33134615244bb4a338c422d243d785870af20edc519852903ba15244b98e0b126d28ce3108b490f5e161c2bc8e408f1b162448b8d9b0f5e16242bc878d06da01dc489419f8c5a188431385870fda1ebc2c48579076e28cc30a8929033e2482519ca33146d169e2c392470b1218bc31080990c961fc420d859d0b4e03623f6c5f319be2e5c32283c723ca0d6c3f684c088b702fc2c385890af2116c4d789a1125a24544ba81dd09aa38e222dc3b70c2a371c22d84d51b6637d272dd19f08bd37d605f8587134a116c26a86150bba15e41db879f0f122e0c4cf8df50ac2268a71dc32f0525116e6e3845b017e161c1db8e5b1c76161c4b881dd12f2179c2c389710a5215e479b4e5b8b0e25c42bc897314961e1c3bb87db11e138ee2b089769b8f116c6e38e3b017e15e41db8e5586da135430a85dd0f3e21c43bc873d0d3e0f941ef81df228a038c8354e3b8f1a02fa6e3c0bf1b3716244884d03851244c417d85f9057e0ecc159493383b6271a3c6c5870b12242225ec01f1ff9116e22d8615017e0edc494819f0979152626a86151b6512f62c389208163180c04c882b226212f405881cd1bae00d222dc0bf0b1224020cfc4d51b6502fe2a4819f0ca224cc3c68b490f5e02fc6818a5517522ebc57a81dd1c32116c37d4d0389b619442e6858d0f5e340c6c3c3b71b0e25fc2bf852903ba15bc8918d8a9b0f294452b8a530af614a47d18af3a1ba15ba515caf7147a2bc4579857f0a52273e0ee8d8692671e340cf854909b617342c687af017e0edc5158aaf155a15fc295856f0f0e1ddc55587af155a1f6c4e742cf859e18ca3f1c4d112790b3e2fe86d1059e19223c6c549033e19445a487af017e1e3449689151342269c4a0858303ba149c721478d89b617342c686510fc62d241db8d9b0c2a17743d784530af614a42b787870eee1e344828953126607742f882851b5e20b422887968f1b15ec294856f0f1a1c543c387770f5a17743d786511b5e134471d890f1b8e351466f819121d138ee0ee8d8a9b8f244c48b89030be21822229c6150bba24444cf893f0afe14ac2f882850ade1e1c3c48f850f2e1e7c22982949b371ebc1db8929120224ac51885290ade1e1c3bb87db11d1361e2f48f368b9b194486986450b9a170c87784c09a07337c6a182cf0da128c62bd857f146121fe2bf86150bba1e3c3a587ab0eee21ec5678ad50fb627620cfc19f017e0edc491887f130e242c4c1897f0afe0774541c5290ac214e46e3898090ff067c4c180bf033e248c43f890a94f71bdc3c28d9b052921fe2bf898712fe2614423c1dd1a0520761778f9c8e73351432d884714f62a0a24ac7150ade16346c385aa88b71de43ed8a0088ab29446df8a52843b177c309821c87d30a2430182b6833f152426d83c1078602fc1f484551a8a116c39c881d10fe07740cf89ad1ad625520cfc5830cb602641db85291b161dcc3be87830dda15bc2c685ab04d208d404d83ff075e0e0400c819f12ae25642b08b8312a5116e1db8e3b1caa24b448a89ad0b06077424a849912ce3ffc22d4e558632196c6a2857b0a52395472d84950932397c0ee8d8b0ee61e0c2b7858d0b5603ec85482809cbf241c44b811f065e116a72dc191122e07746c5877d0e2a403447e4e558af624bc4988e510f0e1ddc1978d8a9ca32e0c2b0892a9c9317748c04e3b8902268a43fc9171ad6241240ec92f1ad6247239cc9511ad6268a22ac3e9017e11544d0892d133226bc48a89ad09a2184c0ee85831c760dac2b3896688ab0fa405f83b708aa0edc39c881d03ba21fc268899b133a37b6294857b0ac214e44cb8dc78ee61e0c5c1487f83ba17746e6481d8af618542ee8919121e13446d7879f0b1e1de4422881c8e7315ec30a85dd125e) (ReplayFast.packedGroup 6 0x17ac25484af052a0be4830831e949715ec8af91d0936f15ec2ef8615146a26dc5d98b9f0bce132c6d44a359736114c5ca484d817e047422d884d0b0e18545c98bad17562e742658e230afe0184528484d876e2132482c60102c12136426857b120a2e645dc8ba309d2132c0e589ed176124162bd8905146a292c4f6c5df0af618543cf87790ac637348e881db13d9292e26784cb16c528d65b08b91146a2e6a482c57b0bbe24144db8bb316ce2e7c51ac4d319fd26de2bd86150bd218243d587850f1e2e0c2658ba4920b2d845c88b9b172a134c6df484d97262eb45d58b9d16ca132c5ee445b823a248a229c57b108d07c61b48dee83972e0c7da86ba823b047405f8f6d03e2114c08e88750ca202fc42685870e1e072c26f8d4503221fb48528c490bca09a44aa8d4f1359072e05f811d08a621343d7865116921c3c22d887f076e17f40e5864891c7160c3c7487f95762b3451a8ad715a629f430b858314d121e60ee807488a7047422988758ca202fc18087f10c961c3c43a4453817e114c08e887f0b0e137c3878d4510f21fb23bdd1b50ef521fe08e80bf0792106c7d8845290eb106c1e44453823a02fc7b6845303e32e5c0f883cc90cb07740ed89b688a721d405f811d109a1c3c3f888790ca22d243d785dd076e21442c688e31b5e114a428c3cd069e00cc2c3865101a202648698645061e0c442e7822301b2212c2d582e501ea18c41ff470f8b0e194405f80d101320bac2a490f70e1e34dc59385c3061e21946d247f18ca20ba4180864b0fe2106c2ce8851079921d605f811d109a2dfc43a865116921ebc43f890090f3161c3288c5290eb161c030484d823a02fc3ffcd0b07911e5e7ac91d0823b02fc7b6811d0c5e16242c383c90796035c019822306b600c406a816b1b791d760ee8f5a8c77159c31d468f87963db40f8418f85be173c0b0c1ff0abd047605f868f02c2195c08e8f6d031e2bd45198d0307920f2c4968915134225d420d8c49006600841a781dd06da3ff40f585611d723afc74c8547134d1a3e05f811d076e063c4d7861308b617744cc898f122a268469d85831e7518ee5668ac515422b4c4268a908ae72f1c5df8b73179a21345a64161823a058405f89af031e15cc4c74459823e11622b9c4cd0c2624b42b98a33096a24544d0887512e915ce32d857309be351462987ec8ae7196c62983c8831f02fc08e89af131e133449680610c2626844ba88fb0b020db40ed8f5a82c302fc08e83b702c2063a22dc4cd09a22efa0c7c11d135d058643c8998823b04742f080bf076e063c2b98af505d2359c51984c907920f2c24b80d700661584111832f08b614a429c87730f06292c0b0843716dd116e4d2898b08b6267a2b9c3b70ae615ec31d868f0a5215ec2ee832f1bda14e42688773175e2a0a347c5dd16b2279231dc927126224943ae8e508ae718542ee8995134a262c48884d1155d116e21b86150bba14ac2c785ed1706116c3c387cd0f2e35b431d418f823a195c2f085dd017e0edc17590f7099215241e483cb01ae035420d80311a2615840cf821710e2063a2a4c4c900c1047605f811d0ae61ffc32d854909be35143f68c490d1e2414266899104d206447fb87b50e2a0c8c519894c920b17744828ae1922e36044d1490584d206442ee8ff70f6a1c541918a33120a36044a84a83921a36044c5468f95c22a0a2a4c3b70d1e2cc45bb8977122e15244d14b77892e37da5b7c96d121a15244c54b319506133426a8b76950717744f2c9a51b0224623ffc573017e2fbc4978931146238222b9c11d0cb602fc1db8a8316de15cc26f8d45032227942c680610c3613344c589910a52179c3ff49e5817e344c2d5826900c2186c26689e517922cc4506852903b60c8c29c87138eee1c4a4f2cff70f561ed43ba871506462cb44f28a618a52076c29c49f380be0e022b9c2250cb60edc1e483cb01ae035420d8c49006209a42b9861b099a135468b89f31a3e2dc22b9cd1305d633e453085729a2f37f46d98bc899f337ac67f4b6f817e2dbc5f7c4cd12492dbe05f806105d60edc1e483cb01ae035420d80311a26385c0cf821719f12a0e05f8a8315c313344c94a8380c221a45418bef1a2e2e3a541c8691c0d298610b819e90d315f42bd8b86908f357c5c1445b8a5610dc30a85dd0eb21e143d090d508b6346a35dc58f0bda18e21f2c2851b1908760ec8f3682c30db471f875108ad04761f280bf076e04740b086bb099a18542ee821d15c215ec38387571a76266a10ec4cd1a66366c10e8a628d771aec30d84d11782296c4238bba8d7726446cd821d14b905865bf8161146218542ee86bb1a722b1a35dcd33124d05865bf8a310c2a17744348abc823b0edc4988a61136210dc5ac86150bba26942bd8daf15061d2c383811d0f5a1d5c25490d5082a05ec0b086bb0ece3e8c2c94a6196b218542ee8bd7179629842bd867183ba19c2471c4cd09a226221f2c0bf11c60f945b780bf1a46018426689889adb0bbc14182de9a4713440304b6f844a0edc5b78d231bfa35b45ed8e5516f935b66fe82250c2a17746b68d391b6739545ba4d6d8bba2f248c48b849a472dbc6918e0319fd348e2f38d6d1a46366e2bd8cfe9a472dc45eec57d19fd0f9647180bf07ca01845bfc4cd09a22ad21f2c2eb076e2dbc5bf8acf15460f9455e4b6f899a))) (q (q (ReplayFast.packedGroup 6 0x162403084d9087e13040b382c5095211520cac589032912a62c484d90bc617641e083c321ee194421f84c102ce2e8430a84a90bce30042f7c58905d6026440b903b1b6a3694125828f03a60b7c18484eb9b8624fa254c5d90c2a26942bd886088ab0f042c484d90bc643dc32882eb01321fec4948931207615ec229c5290bce222c12541958496074c6e640b78b12018426c85e321ee194467e843f174218541db84550bbe02dc6fe82a7032a2cf459b85291a0e1d2c6d782171f0a1ddc2c78e1f167620b4254835f15c611a414291bc854f25dc269899a832b37f42ef82eb0c2a0edc3a587070f1e3e143828f2b0e22114c3ca89b11286268c41187ef09da0a1417885ef0a5213ac33c8295054e0c7c083813f032a3efa3cac5df0c2a2f945ed8b0319f602fc178821703a6387479244e788fa2382229c5e30c2a177c6fe87070f0610fc1db828908a6085c25489b1170626a2254c28905d6136421f85e30c06375c2eb83c70a5e03142738f5c88a718542ef87070f0635dc4388d1b1a0e2f9c292913c816f115403085e30b1233f405b84530952018430a858909b2178c87b8453162e194471185df0c2a2ce4572874b050a3e144f5829288a7162403084d90bc643dc3288cfd08a6186c34785e7095a14a482588f709a624dc286c2f10c1a36643d4850d1e561e62256c99509a625c2229ccf90b12018426c85e321ee194430a88690bbe45744a240b78bc6162467e80b708a612a64a784d31291114e26c8ba10b1202dc1db82eb0bc643dc328895909520a2421f80991002114c4a986031bae175c1e3852f018a00d4256845b1b0a0942254cb170512177c26c85e305d610fc30a8099076e2174383878317062ccc3018dd70bae0f1c292852f018a341c01a84ad042e12a205bc58909b2178c87b865119fa02dc2f38cf90c361e544ca85290f9f412c47b47958c36179c26989710f2314a482588f08e73180c28d40b7816e1a3e4ce84d312f102de43482890bbe0bac30a83b70e961e3c7c28711134a33ec10b82df05de0c74134824b049e074c2568299018a046c05b445580c2178c2c48cfd0a92367422a4549924e134c49044e7895a12a622d825088ab385c03084551251116e26c843f00be016c23444558a5218543a587771242448423c891e84ef13a43ad87cf106a04767d0815f220d018608e8061130502fe2ef8a4680c3152413b8061023a116c05f88750ac20ba42c38d2109920edc2ef845509cd02fe22d854904ee018408e80bf0ac2161c32b8af509520fbc1e6835b06ba063c2ef83b70d1e163439c8cdf05de177c30a8daf164629444ff857f04d63c9239ccdaf175a2c8c5d38af114a20bc47d2468f8b0e0fbc4288587130e177c1db8af50952115622a857f0d1d152613b858700c2195c2f0854921ed1a3e2ef861509ce36242ef8ba71b02294a339c58f17063ed48b344e78bbe2eb46c08a5884ef02fc3478060848b15f42bd8b64831f178414485f90bad01860c7811d017e139c2c380610bbe0914519827717322eac52b8ba30996360213bc0bf0b0e0914519811d04ee106c1e68033006219cc17480d305fa09840b582e28ce7088c89884a90bbe18543394277817e161c1228a33023a109c13b84a90bbe185439c86738ce617ac30487ab0eea1e442bf878e8f2329444dd857b14c11ce6898882b044600bc0198da6848b161c692824480c3139c2c3818f10ea047405f8aa71a2a2ac45598aab00c228cc55484cb1b75018605f811d154e161c32e8319013209ec2a48c4900c21ce42658aa889cf063c43a811d017e3db41e483cb01ae106c019803106ba091c111892309ce2e645d58b6b099e091c52b85df1b01139e20d8247092e0edc06b913112460354174861502d60b942e781610f2217ac2738da9099e25aa3c8c5df15e22ba45778a3d099e36023afc5df0f1d1c3e1ee8dce8ce7177c5788d811479139e51a8b92848f1624689418f823a116c0c78247165204743288b4915be1ebc592852b0bd602fc591857b0ffe1c3c8d58a42848f116c0c7811d017e1ffc387865116921ebc51587ff0b0e19cc26f8d450fda106c8528c4921a6179413482ef09ce091c5d581dd14ad19ce3288b49076e19cc5cc8bab174615ec2658e3c8ce719445a487af14561ffc2f584e70b1a361a254c4a912f5139e2c3865121a621441778495989209a417cc6730c11063e08e894b023a261422d84e70a5215ec05f82f90cb604741db818f0b0e137c6a281910ebe179c30487ab0f6a1e1424a475f823a261a384c1db1919063e2bd865b1eda0edc1e483cb01ae106c019835b06ba1c242f384530ebe27b42648d45032218243d587b50f0a1c546bd8323063e085c13482ef1892189c3178dd7031d1d7e5ca8b67099e33fa384c57b0bbe18545cd8b6d099e1d2c4f687ad1f462eca273c11d12fd0be608e845b017e213417c8b2b16522c842f3811d017e2c7c265857b0bbe216217cc57b0bbe18547b683b705f22e645dc8ba309d2132c0e587bd0e0e2ec43af8f2b238a1fbc21a8ddd15ed12be14482e685f325ec1db89b705f212a6265897c877f026406b80d5077e00d418b829105bd0be62bd85df0c2a36bc3a587ad05f23fdc5d242f98bbe1d2c3d68ff70bbe1ef43af878f0e221d2c7c285410c1616c417c84a909ce164a17cc7950e121e4435a85b10b66) (ReplayFast.packedGroup 6 0x17646a9449795fe132c57d445589220f2420d8247079600cc06b822306ba00c406a82e91eda02641db816b1f0e20ac17282ef0b9e058422a84910836091c24b85d90c2a1e446c087d08f2317643a587ad1fee18242f48be888ab125c25684550d1d12462f1858709c2359a058c01901620f24685801901620f240308195003202c424846798852144a248c3cb069e0d6c01883c901aa035c2ec861500c20edc06782eb033e085c2488deb11391246264868f0bce1e42058c01900c2178c2c384e1004e12442bd8529016219443d790f70cf21f3c265890d139e26323e7c90f139e265a058c491003202c229ec1dd137902c62bd8061004e13842c3861501621f3c16282970a7a169e2ea84430b4e218c7b540b180c2009c3e786150af617643a587ad1fee02c23e7c5290af61fa42f3904b0f9e1fb626588f48fd3267426589928923018400c802709c2161c2ec86150bc6124432887af21ee17bc4c58995133e132c716402789c2161c2f180268923254400c84908fcb15fc52e4491876e265424882eb134a262c2748ff70f521eb479582770fde0a2449f44918f2a176430a85ef0e963e143d684908f2b2654265898a8f23186c234811b0c1229ec3d5478d833e085c68347398bb2182a013c65b21ee009a33cc6510b0e17641db8daf0b1a314c42845cd85de0b8a2d3c5d50882110c6d382e68a7b17643a58f8508d2046c3f28da8832b035426e8194895316ec79e42cd9bae2412067c3cb00660f2406b822300620354062819f0c5e033a14bc2eb0b0e0d3c1f683cd04a2035c06a87d3033d07c61e68649059a111a05bc2891081009e27085871a8a1fb406a81948033009c497802700c210fc26c80190bc6359c2c385890af218541db85df122e268c0ee852908ee0a9c3a58cfb016e085c1429131128502de7c28777052e02dc29e402780c210fc26c84c102ce00642f18d670b4e176401381f1125236ec49843638bb237340ec89da83e3006401380610bc613646b3857903e2179c119c5d910b107c621f84d90982059c2f18d670b4e1624058c5d913c9009e030843f09b213040b385e31ace169c2c3802712521524294848b0162247c0f889308163018421f84d90982059c2f18d670b0e009c49485290b4e16242bc8aa51452179c30487ab0eea14e40ec89cc804f018421f84d90982059c2f18d670b4e161c92382330b1215e45d083b70952122c01380b10b9a179c33c8363220119e649f82850c121eac37b8e3a8cdf01741bf45cd934a25e448c89450a5207742f58074804f15e41db80270b9a19e4294873903ba19bc4838b832246448239cc52913c119e6423899e8b9b26944d589190a5217a443c44a980c210fc26c84c102ce178c6b385a70b0e16242bc84ad0d1e179c3c884d3121e077425444558b9a134c4878455132d17364b9890908ab077422a40278af2476401385cd0cf22e048d58a488cf315e41db88468b9b009c8ec8b872356293a2d3c3010b4d12a63f4910088ab1e345c1431f8c2a2df45ef8e3317c902be1ff80551b55012632890ef0c91009e2f385e917110066030843f09b213040b38ba10092006449784550c36268c01383b709b210fc2608167015e245c0ee8529063e15bc2548786863f13642c3858d0b9a26c42c789a91336245c0ee8957087e178c3f4871108fa06ac457860103260c7c31b8e7108b7116c8334027804e0a9a254cf850eee1e5222ac049003224bc167c5df15c102be2c385290cb619e46a2401980921154167861b00c202bc21f84d909822e840b384a908a60edc00c8d5506c7136421f87750dee1e143f48d7b03aa07740ef87f5120e086436e91d106be0d8c234866702360a1c14a4019803218247d185e7133e1ebc4d24019887e136426080190c361eac19787850dee161c26c8ba1087e178c04c83b705323864149811b127e16f414184690ade0de42c685cd134a2e0c39c899e8fd3136421f87e88e0b075c50844a9887e136401384ad0a52186c38284d3121e077425480748e0b24240ee87048fd31dd437b8795905a02dc14c47059e6e12a62d98d62859f018421f84d90982059c5d084a90bc613642c382cf126224a4294861b1c9e3fda33cc48d034e03ec07985ab036216341af91248953009c2a44455809211542f785d90c2a1d2c7c287ad095212422f7c57b0afe2442167c651059d12a67d18cff1e4e077433787af1231124667f8da91e4e26942f487af0cdd11562ec80490c2a0edc51889290e961eb422a892b0f5e393222ac6150bb21c1c3c18b8314d224c448d86511691114e2c38375092211a402a83fe804f06541e38033004e008424680b2832b03143f48d44816f0d7c08d84688093018421f84d90982059c04c858905d602dc1e183c10092065430d892f134620842948d972076093c12583ed03a611a408d91b10531065602480b70782162403084d9087e13040b382c5125e177c17580991346208481d8194809302dc03084d9087e13045d0845508a6186c1e083c30b12178c1758167087e026400c8d97207636d42f7824b0a5212a200cc0190092124440244a983a607142f28f3688a7247430d83c10786162426c85e321ee194417581670132114c3fd89311b2e36d46d2828f05be0c24286891a88a7162426c85e321ee194467e82eb02ce21245648ac11b2e40ec2294455816e)) (q (ReplayFast.packedGroup 6 0x3e1405b8b0d0b823862056c049015e0f240568019019e342c00c8049016202cc5ea8bc716e6057e30985e70b021ce2059c019009202c41e5835d06b601842f1861701662e345f685810e7217942f585d705122c3a059c0490792106c00c83b70162091c17580b302be2c6c2c08b3482bf13a47fb87c90f561eb417887750dee1d6413b91c505060a242dd8293160e2bac29a81048167179c05940cf977e2f645bd86170b02133c39c85e50bce42945f140ad809202bc1e5802100660f24062801900c202b40f580cf02be1fc40ca847b03e1065623d8be082bf12d42ef83cb06ba0d6c1e481950162057c3288b9716922f4c5388beb161a185c0ee8a4682bf0f241e5835b06ba065405884b501ae031401080ad0bbe0d3c06a8099076e07c41f78561031e18b4317831708d23e1c08d848f02be1be42b988350c263cea0f8c0b1096a2f4c5388beb17162fcc30b81dd0eba13a43878ec4832b12d45df8be114ca2f645bd8617031e077426780bf1601033e057801900920f2c25a80330792035c111835d0062106c06a8f6d019e0ba43f89131032a02c40b587f503e22f5452f8bc716e62f342f381dd0a4e01d20f8c5df0c2e1e3c3d585df10d63e8c5f84195896a177c5df8a6517b22dec580861703ba133c52340cf815e006402483cb096a00cc1e480d7044600c420d80d502d6266416680cf0ca2429486985cf0bca0bbc172862f092a2cbc059c6170e7102c626984cb16e502be00c892d00c2012427085870bc602bc32886330ca217f485281f0815f00640308049016226b40308049015e161c69380b300320edc1b182cd058a0a5c4d7849105d61384234811b0bce065469e845383b623ea1b1c019133102be2ef801900c20124058836317e62f545f18bed015e29cc30b84cb0ce10d8e4d6899906c60b36265898e832b179c5e38b35032a13a41448609160e35343d441958bce2f1c86c82768167034404c85a704423ca2024c06108ee02cc02440af94e6160c5f64049803224b40308019009213642f180af0ca206540e5c58921ed06564d687af134224544ba89a703ba149c2f48074815f006402489ad133226bc4d089750c26179c2c084d31b51012603084d9087e13042f18587015e17f402440af80320184248843f09b21304229886707820f0c5d08099133202bc1bc83ed006a0a3c166892d06be10fc2f189af0396065424689ac8887160c221448d86c6255428689408397184c0e5836317d629c42c1875c86c733fc167c9a10b062452166c58702ce0bac81d8d97049d02be03084d9174210fc2c380af08d1072e30d89a7134224544d685270bda46aa059c47b00c102c606885e30b0e138405883cd006600c4010835b092602ca058c6571ace43dc1f7401980c211ec00c40a983ba076c4df401980c2006406880a9004f13742468027079600cc018802106b602ca013c491004d02a600c80a90792342c00c80a907960d741ad80330792106c06b80b11eda01842f183b7059e2af45518ac715b615f427481cb059a2b5218fc31f099e132c5be431f9782134c5ba42cf803202a41e4841b059e091c17585df079600c406a80d701620edc0d1819f042e33ec6fe8d731aee2e145ed878d09d212a2167c019015202c41e58031079203540b581a31bfa00cc06b822306ba106c7b68099076e033c17491311f0e1fd417783630bbe18543c7831f0f9a26c44d484e90d7502a6058892f003202c403080a90b0e178c32884e121ee068c167444383ba02fa1b1cbcf0ce62f5a0cac6030a5e175a054c06109c2161c05880190c2a0edc0d181950af602a417582c50b4e0a5c234811b0ffe068c2ef874b0e0e3e143ab87bf0fa226c427491c5106a16c40af85cd0c7902a60d184910bbe161c1db8daf19f6163410b80a90882110c1e680d7018a03540cf8625050216aa054c3b70346177c6d7858d0c2a15ec3a587770a520d8c87e849109c2161c04c846907fe01547d780a90186212c07a83170b5618947c347d1a35a2c0a3dfd1ad15f90d8e1db81a319f6085c2ef8daf0b1a15ec30a874b0eee0d8c1af882d077f07740ed89c486c713842c384690ffe18941ff8fd50b550a5e24882968347266c2658990832b268c058c019077e0f246858019077e0f2c1ad8021006200cc05880d100c206540d183c901ae0f2c019841b048e088c8988e1705d20d7401880d51eda02641db845502d63e1c3fa82ef0fa20d8c3398ac3157213a43df436386c628e23e8cad10ce62b2a0cac019077e0f240308195016200641df87d10fd214a42bd82eb079600c41e480d501ae17641db84550f191fa600c80b1077e0f241e580310fa21fa417580d501ae067c70b8217076e23623e8c019019e0efe05885d90032185403085e30b0e13842488027077e19443d78b4921ee1154518878f0f5621ea1dfc061092200641df802f00660f3406b80d50fa20bac110819e877f018404c801901a2161c3e88d271e52138417584910162009c22a82c5052e11a43ff83bf079a00c423e80b28fff0a2452a810f05c91fd612f85cf0abe05841d9826305c5097e17282e104be088a3f4cab709962b023e8c061092202c400c80270c2a28c422a87cf8bb2218222ac92709962492058c01901a20184058849107920f2c20d8033006200841ad824703461fc422a41a389ba35140d180b28f23) (q (ReplayFast.packedGroup 6 0x2b3a511ca2314f2075c51f4a2383b60764511407b807a01ea58fc03d00f92c6e0848164962f154c2eb407b841e01ea589c03900f92c461db84be961b00745864b0f811e02346d84b0d80620dfa38ec71d0d2126764cb88ab0326254a12ec1c704ba07fa4acc04f025106be07b81ae916325644ce81931161144e1a7867285531054204851280d3019c03482a8960f162482b44c189ae13d4260426584ca0812024c4d90da1009e02485af004d012602486088de7039c379807e87cb177c1f24b01880610ba57ec5db22fe16bc2d68dca8c7317a42c7863895b310641e242f58b1a091a0dec1bd05ea08623c4c5290ef21e2456c8538913b0bb413d889c95f7017c53447f18bb61fc257bc5891acd2bd65f5858117151a5e03286968407072410146b58076040c07281650d6a01f2578c17f05612bbe205834707192ba668890c30f6d2b962c48f688c770bbc31d4ae389a61e3a36fc413036a1b7a570c5d30b960ada56fc57b0eea1e148968ad98ae2074c10b824a90a710144294361827e0d82325c6510c9515be2bd856e8ae315ec2b84ad78af64742344c18d0d110cd60708334849b037c12644f189ae13c256ac5df1b392b4e30a91ba959b019c7ec43f980ce36521fbc3f90c5a0fda36fc5470dbe018a09ac3a1007e01f2002c14310a60e7c7b081350026001485e48e380a23e6a13cc5db11c509ce13c827301b113de32984f70a452b26267874a8107013c0414ac789f6148a1f7c64704c20fbc171811502d50c1e2cd90f484b7096c8b14305860e0c1406c4ac5834a0cea3ccc4e90f312b0e89882fb046e0cea55dc053010d2ae6049809907f92ac6588858f16251ad635a867c955f28442d544f189e243e2367cdf11a8e48e468645cd812a025c17243df885213442e683df0b6e1b3a555ceeb1bb63a7a534c09914d12a9e2848333154b06341704aa1817a03241404a97a0323fda548d051098529f606b8a7c950f09ac10a4a8381a63f0a53ec0c5050120fe022883e94f720ac1634a69869e00d2532c27b04a5298662483cc94b315b410d4a578bbe345252ac2670b3d294e6848d468df3181437c4a5193de285421489fa948f180c51a85d6881f15b420749ed93da355c90c8e969487075c1084a3d88d611c40e24a35851628d2508c0c3018a167a4f6ca1113d928d61468034946709941004a3180d23852515c19309a61466214851887cf10a41f34a11841e08246b049ed9d9648646ba49eb80ba04a2089c1110226175a4f2c2c1056527860f98f76939f169412542fd85fa42124ddc36b0f2d02b60ee80ac862f030c06083168adf14a42b749b784b20c5a4d5c30d0ced252618690949267184c30a8bb692330bc418e48d986da2362482c3012129238680384308ddb1bb411a48d986d62d1245ac3692371192e187859d0c8d13e627c864a87df0c3c1f782de913b197419d47578eae3eda445c4091fbd009e01385388a5b18042eb85178a5a145a10ec5eb043921fe1b9846890f7017c836411d8f561ea43ac8f2b023a12aa10ec5290af608720fac1f50a7121e62c383fe90eb160c2bd8a7090e3401c216486b81de10ba434c6510c911c5e38b868690cf194432341f58ef207d2431c65123e921866cf857087cb17ac1f2485d8ca23e4a42cd02f0ee520e60ee88388a7b076c29e476d8eee1db2428c29104bd20e64998a38892b047c3a584950e9e20e2426c5871a8515c62948570900b076c4024849a2ee097a3cbc6150f2d1bb6376877c908f076445a481786d61afa402ce19235e469a400c1dd0fff48ec8d347f58c2e18545e347f18f3e14a48c947e99f2e44cc14a454b83e6152a39dc73b07bd1f462ed8dcc8d3f18542ee8f590d3d1efe02a81288f23047c72d478d8b1a0bbc371475d8bb221aa3abc41907911cf630b861516e51c3e15582de8df30b9489482e08de3134c2688a968dbb1e3c3e68638886b0c0421a46bb8c2618545f9467388320f1a151c11f054519c614284948c9b06dc33386dd043118f615e91088c771394324460b8bfa0f2a2e6c3670852115c1ef85c18e7a1d422d3cf7b0c1115ce2d88e48832b18540ca448f891e1bfc14985b90b66182a29ac5b905250a9614285eb05491436135831c89bb0a3c16f44b585c20b8c04b828e8967025404b82e2851f0a3c1488034895302448a8443585c60b8404b85cf086912562ef8f56892712cc1e5448f8f6a439a246c255044510d632a83011f0e0b8c1f7c2610c8d0f2e32a83010c910d8e1a783c686bb179c8be42cd859a15f42bf8a4c859b29c42c28b8a83e310d42df81f0858b075c149429787660b8a0f8cd8f08d107ae0e986f0832b184c30b8bd481a30a2418682de819f17ac6d440b389a625d2058c34f079502be3c885ad0b7245f2056cff700933cdc3d585bd24a5009e2d9923a8033018402480d1004e012400c83b7015e02b455d8ac5099602cc00c80af015a2a84566858100920f2420d80b1048e2b1455d84cb0c2e0f2c1ae8061019e2b643d7864d15a629a453e40cf8bb22a1c2f384e90c6a132c31e80b71ad102c600c80ad158a012455d84cb015e0edc05880b395ae158431d40b1815a006402480af079600cc1e480d7158a0d7420d8f6d00c2181c55d84cb016e241443f40ad809202bc00c8061015a0654058847b0bbe0f2c1ae8beb17a62e2c2c086170e96) (ReplayFast.packedGroup 6 0x33d46758541046e32fc031c35500c633ba207c03f0bc205e464d90af0d1619fc1d2c07d036b04f46b841798f72053e2f1813d028a455c1c74137807e17846388c83200a0e8461290af0d1619fc03e8133827a0b2c63c406386860f5c20740298c5609f42c4903b207a024c8c840238bc209ec099802302aa0b2a011c137004603a466840238266317c09b87d3191a05e401180292076053c63c814301fe00c400e85e319a2018c1c08ccd204606d20a7c14f0bc6049a0bcc1330bc605e40ffc13d024d05e606a813318be043c63687d3191a04dc0118029005e09d40bc818d107a334c63c83a503fe33321d2c0e5006200742f18381074a333c5d68cd083ff04dc011802904ea00bc09987d3191a043c6368179107a31e40728c5f01fe3ea40dac13519a105e662f85c30b920ad466581ff1952082c0da8178826710742f0827b02660b2c3e98c8d071e1b1e2f18661a3be22640ed8894883b04dc13d85e102660b2c0f0c38f0282317a099c275005e04cc2e485c7023206242e1827b0bc204dc039818302ba0b0c15d820103161574887413381fe1f4c09b8023005240ec3618401027a00c400e85e30266326c61e8c59007607841cc807d0cf61a14352874902c610bc64f83cf08320e0c64c83d11925078620085c30bc6171c1c08c93074204d43428749085e0f4464c8419082e11d2099c0ff026e09d4011802920761b0c09e8031003a00bc2f1841d00c60e0420085e10b4a15a433081330cf62c7c8128135073e32b42ae8cda826717842b4854108021a9439781e10d8e0e542a085c50b86058414d813302fe05f42c987c910620e7c6f248318bc22d5c4f781db15251b1e2a08ce7196e42fc2ae8cec8cc315046318b7d026a157433d8c5b03c33f34105920280c704dc01e840101fe00c400e802f0bc609d41128399075201f433d867d0d0a1a947e68749085e0f3c1c185a50ac608040318c6918ca316c2a38b7c80c7018c656816307a232d420c8cb080c71b1c01e80650bc6082c0da81e100c6336c1b6836510621992031c16300c6339c67b83d1083233c220ec137007a03fc13a8023005240ec361813d006200740178c6717ae19ec352841d075233ac0b18cf30832158c677820101220d1c3308cb2883b100403285e10bc60e0467085690a8242fc6758417083a33bc679817f22d92f5e09b8031003a17842f18b1f204a0e6465983810ad215746708bd3873a33aa361c0e901ca320c0ac8cd0871f17841658c42826f007413e90ad026d07de2438084826f306400e80310bc6340436181f704f609f413a8c13003a02043a3802f0b8617242d28c1d081204dc2b182011b8104de00e80810e8e2ff414d813d01fe17842b4854117a630541a0838f0e4a3d8409b4bd3804600a42e185c90aba0aec1ca883c8d8707dc13d827d003a02043a380310b8617242f085e307320e042b48c13073630542ae8dc083ef09ec13e801d01021d1c5fe829b0fa6301c09e80ff006217842f18c0303ee0e641c0856902e204cc60985410d5a0e6c7dc8c150aba302c0da81fa83ef09ec13e86c303ed1d1e2f082c318211b0e00e808102aa30420fbcc0301da1f4c603827b04fa007401885e303ee169460e84090d861d0c21783cf0706304c1ee80ab17e91b0e60e8bf9006217242e382251fce3ecc1268bf5047230340db821b0ada305c7aa84bb023107de60180ed003a020409e8c1b0f82143c3a386c303ed02060408bbe979f401c2174bcd8c56178c128885713e52f068bd89f104a12efe2f082cb1821215e019802110ad2ee68618138969b01645a64bb78c52178c1bd805f07f60d3c1c04bb387fe30b466d83550f3a0f4c66e41a78bc604f409381a7059631e40a28c4297633efc1fc8baf80260e325d6c40700092e9e7b5818905bd22ae4558981023e24aa11ec23d1261279e4f38894974b134447949e791ee064c47649cb939621944f34ba381f202225d0c01f00660e02548c099012e025417182e70c62175426240cb8196031c04c809515212e7e2ed8dae97331a2c3918aee8b9b0a242e64b97812e025418684ae972b025c04a82e905c52e4e2c48d42900b15ec4024b91930a13444cd4b8d8c362cda5c5c4d112fd12d601a816909690b7616e85d6971313fc8264b81a0221e725bfc39f19292df66338c6518c603a485f4b7b8b9218ac2e64b778b02009a560c0e901ce3322531c9a503b623fa517c3ed2195274e4e98ac103b228ba382c05f20e60e02054c0a90e0a298a3d3c1db11f916f62de8292875b18ac31383ad0f4e1bac1274b75a05a2bba59ec58316792dce05282528e331c7c38c4b6f87da0e0a5b6c17d05612d9e293919496c303a409a48598bc2178c4d689a31322261442c89768f2f15ec3cb4b598a0a42925a6c5e32025152e4c2811f125d12de2f8854a8927061c0c1849286b70d6c25b83cc967b07740134b3ba2264402156c5d70abe07241564b39803e407a156c263055a07fa59bc1db004d096e210825a966b17f42838648954b062c5524b3189b612fa597c06500ce01ac6954b2b96563b0c2048ec0965710142098ec684db0c6c13640ad8bce160c0564b298bc613643194b2789d23472592c62d0c62093a42cc4cd086e14a41b6810507722162591c0dd00fd2c860b980ed0d392b3e32a83050c9129e650c89d903ba271251fc1d703b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0403e83990ad2157465f839f197901c613d85e104860182031c08f1599018601280090046178c13d8063083a01c41c78c5f0356050466880e900c101c62f18023004a018c20e82391972002413e827b1886317c0db808f027a01941128cd10d8601840d6816d030e334c20386db04310186285851d19a6101c038867b0e82386c030407199a605fc35282b080c7009401185e300c61074621406380c601cc08d815c80c7178c01180250f7e09ec63c838f028a1b1c00440618bc62c7c09a839906f63332012c009007a09ec012806101d2018c03e867b0d4a02e461581b50bc20b0c038829b183e056461287b7184101c62f082c3053605346108071184902e6012806302f101c60b8813880c7018407480250b1218ac004803d0bc209ec112813d059606d404e868b0e4619fc03f820b195216945e0855d19aa15046678409072101862f0827b00c204f41658cd080c3009411287b9186500962c4862b0012074c12880230c5217842f1827b044a0e642b48541004a30cc0308cb300de15740e3825d19d60a6c1ce8ce106f60f3c1fd8a6900ba314466882cb02b2319c5748c8280c3037401e820b2406452c36540258bc20e642b485890c5600240e982510046178c13d822501d20e841cf802500c201c409e82cb00c6069a038c5e10ad2178c81280710aba097466d8ccf05360dec165815502b20f3c6328c4b15d23202038c5e119520b2c161815502b20a6c61f8c5b218a31ca030c39f07420e642f182250cf619f43b08fb30f3a0f3c214842507a60dec66e8cdb082e3cfc038846f00521274672816d09dd00962a081b5185e04f42ae8c29041640947dd9202801317842c480cd0266018400483990742169405c85688013018407480cd026608dc42b918f004a09d413d81bb036a04f40f08009185a04d43428749085e10042038405186a34fc8b14009819a04cc11b885700c206ec13d81b503c204f407485e300be07a40df8c290b4a30dc2049043085e30bc3a285470e4619fc00487a283c3178c1e781e1074b017c1c141e1879e04f40748c2d07a204d4618867b0b4a1c7c61b83550812420461741bb80c20334099823710ae008c13d822503c206ec1ee81a7027a1ee20d3c5e1034d06ee07485e10bc606ec8c241e181d217842f1805f07060f3c8c2813d0596018e4f581e080c30334099823710ae008c2f1827b0b1208941d28061179a017c1cc8383079e30cc06e918480c301840998237019a18a42f08589073215a42d28541017230cc65f83ff19ea0e740318cea80c30334619827b004604cc1d2822501ba01848c243a58bc2178c0ddc13d0596455c0f04061819a018461941b58bc20b2c6154061879e0334099823710ae018467783d719c1069e1658ccc80c3178c339806082670334613813304f604dc09e8179844a1ee209bc5e11ae104ce0668c2701ba022c2c4862b04a2019431485e304fa08941cc85a5193632841d0839f0812324c64a8d3f06f60f3c1fd879d082e1a1c81e816d0ee1033611f8137019a04cc1cc83a1169a324a099c0cd026e04cc11f823902f2029c02c8c930b4a32246508355081232641a181b482f303340388137026608fc11c8c89011e009403286290bc609f413a858901560f3c2d2904319420fd420484170d2605b486840cd8b4a04dc11f8c95073e10140998239191209f465080cd029e32642b6834721960f3c0bc842e829f01642f1840e819b08fc11c8c89194204dc64a839f080a04cc0478093004a178413e827504f6324c01f8341036a32640a7806f019a321c2a381a7217d053e0a7841922c506d61e8872f0ada05e63a187310779053e64f814f192220f400c8422829f01942f081810ee219ec1d24137847e326a099c23f01d2326a012c27504f6009407280dd18e2401461240258bc2162409b8025073216942b48133047e324c64d8b4d16fd04ce1cc80650bc6089405c8c93193632841bd839f079e32542379043193e309c01b852102ea31c205cc3990c52089411b8bb719c20ffc65d8ce7073e336c5d9855d06aa1a1c6568cdd0db206ec52c4025826e008c2f1827504f608940128c9b19c2320c802823700be053c6198857248a4612012c137004609ec11283c9036a009463f81791859009611b88570c5217842f1827b0b12089402f8383079e0fec0128c2502664612012c05f03d200942f1823710ae0e0c1e7802304f608940a786a3230a307c01d807d0d0a1d243e0842f0cea30d405c8c231eaa127435a46758f8210bc61a8401031600a20dacc27036a1ee2095c05d02550f2609b85e3047e324c02c83c9081f0d3c5b743c9826e08fc649805904f606d401185e319320f2403e803b025630f21e4c4030bc61a143a4842f079e0ebc1bd413784ea09ec112803f026e103c11f8c9b074206d403e867f0d0a1d141e4872f19310f2613d823f036a01f433d86b31936008c2f187490f82327c20c88310792029c0958675187a41846354831893a12ec4188c6a836b17840da483182de178c35a8c3d083b0154095440f844a09ec13a8137007e0d7c01186290bc616241ff840f1866309c1d08237029e215c03e86850e921f0461a841d08421cbc61883c5093a12ec611816f0d6a1a8c60f472f87a22c0220ecc37081219cc21783d11861103e01185e104f60894207839907420e742b485a51936) (ReplayFast.packedGroup 6 0x140e28190a48f6f162413d87b714c916d639c86090b6a476a52cc7db0e264032527c2df03fb45ec15c41d183fa0742507c7750a4a14da503c4df20b90ad62ff8289061a0ad24f7c58b21ed27ae29384b693771844417498d8b123d9a4acc5db0a4e16047ac9120825b178c096441d85da197420e488b86f60e0402c8f4e9103176c2ee8b4690cf119c374485980ba428242bc4091a9120c615a82b704c60722416ce730fe338dc0a18d608f7f17ac39c433986020ce41e547b983b614e238ec405085d1876022836f0e3a027a29cc5df0f3e18743bc86ff0a7116f62c181dd0eea1bdc29cc5bd0a71052603380650291125626885df09291ede0f281e90b1240723d1ce971d560a84717476187620dea33cc4d30cf1001620280048e8f05c40cc473b823e252a384c57b13751bb61828025060d0ce632a8339066e096c32346e980ba364c1c046db813608a455546d980b241fa366c20f21651b2e20691588d8f06fc20292408d870bb42c48b288d6b043c0c1816a8d6703cc02a80aa8d4717f4433451989a610a439d85188cd3076c33482988d1b17ec2f9856881bf011406f868d02c91a6602880868ceb1bb429c45e5831a19da2d9c5870cb63cc2096c65b0259150e2bd87f08a770de42a144bd8b6a3cda18ac56d0a7617a45de86770ada281c2b685b3177615e42f5856d15f214ec18a8881102612f42f2858314b619445ac903b0b5516ce2b68ab50ada2cdc5dd456d8a7612f47d8453b8bd2179c2d985af17862f445e58abf141e076c14986fb0ef214ec2b6856316a119a68d7853a897b12f42f38bd50bce2afc5e585e7141e15ec2d981db0ffd15b61b58477173514862c581fa879b0ffc1fd834f079912f62f485951319109608f89268847391470881411b05107613d8336882f022c1148f38881f08bc3748292880303ac79c43f983a620b21e4c6230c420fd21d6c40703021dc21c8c13d024e1b3a027c04f21390e3e076909886b718441614023807e0e8401141bf873e06fa137cb7500fd07260e4820082f30d340bc424da40a0ecc173423982ea08e2121c55922f507ee175825282770fe41c6407b87364202008c0e700f500360748696801705f403382a100163f9433486cd002207ea005c00b001a04ea11fc22704dd08e62038f40846f01b407c80d8843705cc3b841f7811e3f920f0c1852155071e00e9140837f03a403f41bb897a02120dac41906b506ce3218a54834f15548cd4179874e0fca0a6c50d22660b1209ac651060e16aa099c5830b02293a05cc47308da175a040c60d161501c61758ba680df28d48844029912e242c08f8900804b194459a402381d24194397400984f600240118025177e300c0ac80091822009613d807100460e2c63c40238012008c2f1827b004a0a6c3a3806104f61784012829b0586310c11280291856317c126804d8d161aa41b0402984f6009414d80090e8e09f40268080804b0024112813517fa00945fc90c50f6e2fd43538239047e3f9c6068c07036e0862012c025004618ac2c480290aba02e45e040298b86172413d8009026a1d1c5df8155056a0094011862b0b1202e45e081fd0052016c0f44029804a09ec00481350e8e16243158bf5183203b45fe806f044a301c1288043026606340148419182e0f4c16d80a120522ffa09ac0230bc6018401280cd04f601c43158589026a09747fe8c5f191a310c1288cb90366019c08087b7008e1bac04786a707560ec43328ccf0682333209ac025019a09ec038806f001218a42e185c90c56171c13e82750b120ad41778081003e013402982010aba09441ff82db026613940c680290832131418688590f9223fc4988709134904ce2e3910e810307dc04040cd80a21a6205cc5e3083901c62f080b8804b009400485e104f6089403882cb019a2ff45fa90c502aa2fe2066c27b0bc2009403880b982b60b2a038c0090046170c2e485e304f6089415b87471856317c8628c4300c3054c4ac402580c200242e185c904f60adc012874680c3018411c85a50012178413d82cb019a02e403840cd827a2ff46068c19011e03b42048c04817301341d64071827a17142e185e10abe15a40aa83b517fa303460c8bf902e2023c076840902022b32030c5a500123074012c3b50dd5002601185e104f60024012823900c20b2c161813d053602e4155807101ca16946d180e500ca328c62d80cd196632dc04781711ec2222a066c5e318b61edc20e8c3e80e3018413d85e1058602e4155807105360b2c09e800918e6368c0748c82817301c403085e104f60b2c0668c5702aa30ec0808c7d02fa02e4161829b027a169464186c3190a102403140cd8172023c03085e104f60b2c09e8025001200f403280e5019a31840b985a518ce31a42048fe50cfe01f409a8399073e318c5a68c64819b039400480b9036e09ec2f080610596055409e8025044a05c4066808f00ca16946288c5508121a547f28fe70cfe086c09a856d188e053c62640cd82e2039400480b9036e023c2e485c304f6178403082c305960aec037829b027a0094049803d00ca008c08087b70d4e3d843328681067e01f41cc85690b4a07f42ae803500b2033467a8ceb0826018a066c135073e336a05cc5c90b8609ec2f0806105860b2c15d815500e20a6c09e80250472002401e8c5d188231d43db80e51ec2)) (q (ReplayFast.packedGroup 6 0x134c49e40b38166266252acc4111e527f66238ba513f9217e26b885e860b0c1452a485f8b96217a625c0f3049d100617884010f911abe2c58bcc8b6f13d416c86ae88af16dc22b4c4789a223da5ebc4450a592f065eb824a923312b439c44018c1a1ed438a8bc1082a366448c817508012d362f58285023e45f2585c7d51615217e2e884f5169a217a5ffd17b17fd310e725892286270c4c2ce8862970713fc85a4b11970613945884c4189aa23c25ffc20104ae092a339c67300312f5e6f0824e977716344314a4f8512293a5b2c4d70c652d5e8bd917504952d561978e0093a314f44e847b785da1eda5a1c5e3087e175a5a0c3090616036259fc4db1b2212fc051844a8db30fd436c83fa9507002454145a78bce132c27485a688b710fc22d4ae5899a262a146c28d056d116e2f1845a958b134c2688b648f77184c3dd495d8c2618545f646ed8dda25723bdc77b17762cfa0f5c28503d525863cc911705de064444e47898af61e22468c24f038a2f5a440c2890316093415d44958bb64652221c49508f625a44b18b8b0ee6110c4b184951102247c59e890691031b0c4af444388861dcc181888088872344562896317f224d44838961123e132c22148d18ee612542f18ae509922fe43df89348ee725a45ab8b4105d62ffc24a877308fa23425a0c5790ca212545e68b430ca212542bc8bcd168215f45aa4b5792c6247c59b88ee8ee719443b98ac512d2251c4b084cb12be47b417787838bfa43923b9cac515aa258c4a389610bfa19445fc8b8b16ad15c63b987830ae1046608c853b006930fe4b084d312b530de0618f46986b141406c4c2b985630b661683d307a2378a616cf1307ba379a615cde91e360f5c78a4c2986be30960f883e496af1e3c28a4ac588ee125227cc65509f613e45628306910319dc2b444f984fe195427c46a391c61a8a27ccc01060e13e224ac49512b920de0ec87db04d61df436b8f22892b22045ab89631716122424a4349869220da226c3490899112e1a4844a96fb0d245be433986920ce2037c34900dd145e1a485168a5b0d2429646a386921a8a57dc34915f504d61a48134948f0d2452344b5869212d2567c349159d13761a484dc84e70d24139430586920c12183c349060d096e1a4825a94d30d2453442fd86920bf2147c349051d146e1a4851a98470d248e54c218692458a60fc349229d20f61a4883c98370d2481d4c0d86924342602c349210530061a48f8281b30d2406c4035869200d2440c96916ae22044b186ed17162fe43a587ad0c1a3e8c49a89ab12c92ed63bf84b696af1204241889f16ae25a45da891e96af13245ab84f5180112565fc891f12c2125444f4c018f5e1fea5a1c5810af62d0a3bdc4d512b51bb626889608b63162c6d0410589aa0db437685af0b621dec0824bff8b06241a5c5c57b12cd2d5e266895e96970ee45c5433d85da0cf246ccb4b11b22d5a5fcc61512cd217e27a91428ff717f48e741b18b0e06c20f0c32b03c10d261a487fa90430d041b746df86821b7a409c58717991fee62784790ff5202e1048c0a8ff711fc24388131042477440584d110be1fea5f9c143027e2fe25f8c39d1d252fbe26c911097d3188c2d54ac98c2e2b225f3c58b04a52ad62bf8ad2816b02d403e46ed8b022ad22a3ceaf1d2e151c75b433985d20c0425983388d471bb418286a297630f4c3ce4b8b95ae274e891856e844f2e2c4ca40a98152274a09dc2271b89003e5d8800f0275164e204859297c70bac16f4be188060f4c216900701412f7e1a0806b08263f8a226c5d708971134225803496fb17445be4bdd881210ca031c17d00c52f6e02881e887e30fc48654bd780ae07a25eac4d311ed106e0b582e6878f106c1e34837812e20da5e8c08d1f79198e1cf8662979b178c8444bc385d20b7a5e0c60d1e5a35ba51cc83913b7276c0ec81db14712ef632885aa977713544ae4bb7930a13544bb4bb3963e40fc57741f987f607e41fa487590ea29ac2bf8bea946b149c89049878bfe13d435747978bb61e5a1e6c6310c5e0f32393c56312c118ee19a8fdd0e4d14563b5871103263e5c31d85148f97038c3e5423d847a261a064c477024d01be0648a3500dd2eb602f904280df18147e7806e974f03748ce47cb87a6100c3e54b9b8aa2426a2a5c54b115d2df608c85169063174c418494f929613444a7435786ae1f1a5bad1ff15760ffa5b7cb0d08d11b1e7428e871a8e39a47458a530682012c3634b59915a26625a8c0870d9d2d368f284be968f15f44964475875211d259dc57d13412cd630085f70ad12c962598f86964705c4810486b881221aa58fc40b24b51b0e32e86c280f7101403d456d8a1615b20ddc0f90375013e0a9804e90ff138443f46ab8b0e1aaa589c0dd16252c1e13d8b06961f00e45914a658b122992471c5fd16b117760458b0e87df184c710430f861e0fba036c06d11c50f7e2ee83de82630e6c0984aa788322a9a3ffc57b0ffd123e2ef848e8d3f160434f4ac385da2b0a400c57f100129961768a6490c315ec430443585d210d20f3c1e705612c060f281e903822c9257cc0f321952af62ec85df157902ae07980aa959b0fb431f4abf89763d524aac26121c51a6e0c086370d35005600a8f1684c7098c10248ad915a064c4aa4ab589a60db459d43f387520fca52dc5950fbd) (ReplayFast.packedGroup 6 0x7425c2c4ff0c152e0607c825296fb1f3c5bcc61512592dbe3ae893096d72e045d34b659e163c341cf8d7c96c72fe461f87ce88af115c3c74b5b8cb62d92387d17b0e1d27d68bd89ec9383197c5b245858bce184c7fb87390f56161413c8581137116164e0858513e9079e0bf81e6969f417c1fb4b31a0ea18c4317905f07fd236e46d83b911ad08261d18d65041235e257acb8517920ee45f545718ae2362a038c07102d52b966fe8af484eb162413a85aa95bf2644267897695af174c5be4ac583b22192538c52915be2ed2444c4451111236646588d8948f176c81c4449887a11e45b7414b8892052a512ca710f2e29aa324c1850c9106fe01e81be9417325c5fc8c9d073e3022099c1331415283604c80bd03f1133648584cd1219266e4ab81931335282e5c3858514d9274e2ed8b66930f2fa41fa43ef962a2d7c1f78ae692332fec1d08bf0922b2d6c5a283b9169d062616f818905c9240e2c289708dbb184c36e48cb9196240c5d546b18d622612481c36706d62e12465c36906d62daa434c4d1114521962ed8dca8cd719ac6a34825973a0d9c5bc46c786d20dac5b1439d873a3b02005c0ed001515463638a1c8173154405c47bf80620e023d0c7a11ac10cde7d589f1066d0036006869701ba37a23d0ced5073e3b6239dc05d07011c26757839f1d6519ae3358e8a8de3030c06981a88dc3356c6ae839b1ab11aae4e98d8a833703940cd4015802a1aac69a8d828d8f27ec1dc8a0c8d6313344c846aba4860e6c6bf466b87423a12326c5db0e11183636982148adf134c26789888a67249426689228a2f0c344c3449f95ca25fa22ed13f0a2e291a0fac5ff10d1005e0fa80171281100659e890283eb005c0fa4345967a2452152c4df0b6d005e00b834484a30be447d42338b7611720a4c019088a2cc20a3c2eb0b0e051c04b809304a1051e17585870bfa238c012864b18362dcc06c41078dd6358200bc107028e120c2f5861508fa005c2f78738828f041c2418107028e052411285eb0c121ea438087ab0dee08cc2bd849f1252100415289a4880317ac1428069103210044d2449f85d600ac2c385fd11c600943258c1b01b2029412981d31b8624a2119c47d0466005e6218017044d052608384830292253c30a85eb0e7215ec4a842458a56163c25b4147820e120c0a3402b8b1200aa0a4c47d020d051e2f581470c2a384c6f58738828f051c4b8860d0f561bdc30a85eb0af6292c2998148828f18542be82450f7e051c2648549174a12b2122c615093d051e30a82450f7e1bc400b8146898344543268d7a893f15f426a87be854b0bc415244519242133c492443b8982175a1f2c35f0f2d08ce2f58232820f041c4a08107068b17ac30487ab0dee24b470c8a0b11f50be60ed8e18820f041c0fac91b127e23ac294857b03b607d2152c5eb1c320be410482a4864705bc7e342a19eaa006214ec8250e76232a120c7d904ca16aa0d8c20d0de5041e2f58607059218243d586f7053a041c0d891df235a24a20d8c9290bd618243d586f7235a046c70c87b50e2a181c21e8477123214ec0d58bd708f2021c1918d991a32351c2b482ef041e19dc50d4147958a2e72083c29d0bd618243d587750c0e0b246c58107065e181c2f586090f561dd46c58ad706be051c120857b0f0a18540d887be8483049c0e982c903562f546fd849b0ac60ed41d488ab1a8e1b1c0f9820f1ce61f6473e41078bd618243d587751b162b5c025835f0af61bdc30a844f08ee14cc08381ab17aa0894175847917ba049440987550b523a2c6a38e7d0742083c37941b18b12196c26484c50d5606c41db856f0b1a16ac12080090c65051e0ed814711e5005e2f586090f561dd46c58ad70f0a15ec3d487010dee18546d48e25028e005a14ec5eb0c121eac3ba89511b1624740ed88ec843318543e741d590ca272c0ec8a2482973e0444441498a921efa0a3c57b0c1a1ea430a85eb050a11446d4412f8ca2072a083c43d0bd618243d986b10f561e1437b87750c2a17642bd8529222a2b5c6c587bf06be14cc264847708d22f540d58455023647ac24e88990096051c0a58149025e0a8414e8073105a1e841d98345087639e40db866a802f012c88a85290c2a17ac14291ad03aa0f940348345020e005c33586e10876127c10c8d7a923318542f58deb08ee24625eec57b0c2a17642a4878e92df141c61a45338f7e1324299488192de25b2299cdc306be14cc612430b8616220243fc0ef17b912f62d684bc800b039400244c18b9e1302220c44110fd2a4630a918c882f038420b46758b0619d236dc4d10e710c3e069830e87bf0d9c1ef46cd807a1b322a1c6150a8512f630c84bc843709a436d40eb81d6086a1c7c175071d12d654884b48d3f135434f44dd896613725ecc18318192d665ac857b17af2544454819313292f566718926974b183c3d586f70eea18542948c2915ad16de32d81ca898317542db84c088a317642948a4b08a219b2554d18717ad265e4c784cf12e918863108625049526064c084d1132d25be265896e898b248c26a89208987380c5ec416782ce131426185d5154913160b384c4953705ac012c311004913e632184f890a305a442846f18de22aa426a8a9a8fc71f8c49c48f197aa23c234dc97f09aa25c220ac4150d3526662bf8bec859f17bc167493d926e))) (q (q (ReplayFast.packedGroup 6 0x16c22e6d0070de107560ea89cb150a075c522445d8b9a11722f3c5e70e711c660ec89e28e1f100c1e887c28de30e6c38e44118d4a1c7c2088baf02c51b8e01f807d16c2039473b46db91be231417888cc8d1f162434746c3803a1efa347d05f17020222132c26304ca1b8a2dace111c1a0e6c70744cf8bb6133a146cc0d04a501be146806f040116c66258bc08b5b136c2d8428d8c0a0a322c2c52b152115be3098617179515b60ed87d08a7b029407e448b8916243a29bc9d10a7a076451644c1898222cc0ed88ba8a2f160c0ee886489f33ae475d839f0dc110062ff840089e713841fa44cf8f2e3d6c5b3892d03ba29ba261cbe509a62e3a260c1dd108d122e268890a88d3130c361445d8512117222bc7191041114600d802d07022ae2069c0d301aa167a21dc7d11259100618687e087ab085c430436d806634b2055c1e5015509462c18ac48463176c2c181dd046101d603a8016843b0bac3574075843a124403a421d80ea08741b6860f08761ec210ec25106da0f541b6891b12020874474425184a2114403a425188020db412889450a5217ac2bd8a631e6d114617483010966197c2d985c3079613e4323440184a2241449843d58af6185420085eb050a200448786db12150db6496894108a6370a128cff704a20db417680750b160f543d8443b85da162c1eac27b0b0909464a0892d1fee1eac37b825086db3fdc3d58775065e362c1a2c34512590d963f688f6862b2434265890e8433158c41786f11eca167c12341eb806205aa0d2c5eb03d601da03ac1a500ea01dc0e98dc3126d069603a8920816711a402d9031024501d603a807703a62dda03ac91b0bd601dc0e9892d0a5201d203bc07712e202cc0d2847700ee12b410c89a083bf185c3e740b383be01dc34d831516fa02bc05991de862b01dc27941df80ee1a6c0d28929015e120c8ef41a580ee2cea059c07712fe115c2438b6280ef069403b81df01660c5459b88f10b5a02bc1af811b17de1cf43e740b380ee02ca18ac0771241077e23b81a580ee069470989750c2a15ec3e741a5834a01dc2da894912f1069603b81df0c36069426241df8eba02ce2bd897480ef02cc2da8077061a16040ef84d3062a152459b88f6862b133c26985ff0b02194c21d856d23ea265c18a86090b1a14a41ea8af283bf02ac03b86070b0216b41b4877308f202ce2da80770166133c26a8e130a2e25ea059c789098a16d403b830d0b0216b449686150e7217a433b890280ef16d4144858106da134c267870f08a202cc03b83150ebe077a18ac997062a292a0efc9af134e3fdc30187ab141e2d0a059c581004e077c59e84d306be0da41b283d5091614dc347856f016620442f38ff717de1eac08d878522fa0a1c26045378bc613242db448b921e122c48344518b0224c42a484511fee1eac3ba883100ee14dc49585250c062d0a418c36915591c3e4188a5486db0db43878581015e16b408d835f17de20960ca87ce8e1f16045b7436d8e1e16043ae8b370b5a0db450247898b022cdc2d6836d11e51d7e52585e708ee1a3a21dc5e3087e217c21d470f8b0213143ae870f0b5916d605580168b5b17642da85af0b5a4652361c75d13b62bf2331cb47153914be3ae823d015d130e3ae883915f911063298ac685eb15bc440415f841a057a0e8c52f03a104662208118848702f459f423981da08e20afc4050cc5037e0b780de82672c1c5328301043e22742498c0d0b36091a055c0ab02661f7c2ff830322620a2412182ba826702ac3038301172a0ba432a85fd11c61a8c012833918020b1c0d0833a815702ac099815f12f223fc2c08b36826702ac4d2410589aa0bd2055c0ab0266181c5838a65020a1b0c163821f09851b0e417841d1eca03cc61144c385f620ac44e8f6517b1041609980ab1fee1eac37b85e70c26057c3af81050bc62bdc26484c30e7215ec2c0882513f1130e099815f01561d7c08285e315ee13243618ff70f523cac2f386130e72162413d865d0986216c3c48b7090b709ec32e85890afa2f1c3c4c85b164d04167fb87ab0dee179c3098e130f121ce42bd8581020a209617c8aea8f13384c2f3861309e61ce23afc2bd05f61072279cdeb13410bd62c0875e815704cc5838a65090602aa0d2cb3714aa1d72055c27b0b12197c303821f05ea0b1c17d882b113a02ac0c181a5181a007485d8c4902d616dc27985c7097d0bd620e82ef05ea1e6a387c36d1565057e0af89308b0b091c2c68788820b284c4fc81051401057e09989290b0a15240af458585da162409684c502bf057c4904133904a16143878133167a2cdc4e3470f926216164128585015a1c3c48489b88e1f02b44738581015a1c3a2c2c825149e16147fb8ba50f5516164128585149e24847fb87ab0eea23a445a8aad8916247a527ca290b021c3c4d945858b0a2092481ca9f06da2ab22c2c585120602b4484c70f0b022422481c8311fee1eac3098279120120964d28911149e3fdc3d586130bb2240c23b8824974b184c2a48278973b46bc926458594aa16125c3c36d0a7d293e34d89030eb920c65c684c4904b12b43c7470f966e2402363c6c7104917463ae89a488af13541b384568ae7038c5f042b585761c3c15a44578bb2115c3d586090b5a15ca22bc74d08ad0e8e1868a4e84130e8c1048d5a8517174441841d18516) (ReplayFast.packedGroup 6 0x11476c83dd00f61c847d98060817b01b47698ed908de3b5406280c1018620b46068dd307ba0ea2036ced900da102420286cb1db902ee16e8ec880db000c76c806d08de3b5471b80bd01be35844298f610175037e05e8ed50172036c07b8e73001f05c400740bd827a41d409e80031ac2050470281111f5902ee82282d91cb101b676880bd018a030c05d8e73184201b46e980f71ac200e4032808b000602e406d846f1daa38dc0be800f0d3a1a5c0a0872913da381457781c302222bec76b40bb9da202e406d8173017635842378ed51c6e003c09e90748177001476c406d9db203c40798d611ce6001623780051da901860788dd301b6027a001c00301763b540898dd3037e01b47698ed907ba03dc73980f91d9602e40308edd10d61d0c7d986e480c301ac76c840507ba037c76880b901b60184395850b071210b206fc0f71ce6022c05c8ed901b605cc34940619db20f741a080b9093a018472c84bb17663b5a030ced907ba03dc73980b901b6037c30e80ff0206113c0308e0480db06fc07b8e730226374c76c80bb1daa000c06d80c500a60ec403683cf07a63b5c1a783c506fa3964233816f1c0a05941e38edc80db06fc07c8ecb0226374c76c80bb1daa101405c80db00da3a5c5e7833480db06fc00180b9018a030405e8ca90762014c238846b147a0d44036844320fe0dfc42c8477023205a428441bf8226374c76c80bb1daa000c05c80c50182030c05e8ca9065a39cc28e8c2106ae06fc1d48ed3075e0d8c76b84430a1212745d943a99db2036c37883898e8a1c8c03d41bf9d963a5c0df901106690d8e1a783af0a3a017c4f98859088611841bf8333147a04621abc3cf0006044c6e98ed907a63b5c1ee85131da50cb66b080051db1044e76c80bb1daa03c46b080f31ce600160028e36817711bc001c0c51952000c05d8ed5075211cc23683568177030406180c51db23b6c2878e73181a374c0898ed706c6030406180c51db2143c7398c0d1ba603ec76580bb0182030c0628ed90a1e39cc6068dd301ee358420380b901b62f3c3ce41139db2143c73980fb1d96030406180c5181a374c07b8d610172044c5cc8bb08227030c05dc225045a08a474b90e31d91000e76d80031daa02ec6e983891ce603dc07d832d02263b5a196c0f71ac200e407d8ecb065a3b6420380b901b60d8c21687350e8627b47d9879d044a08a433a43639db203141e783dd06c63b4a1c4c08b00d60e221e3c3cf07ba0f1c1a78ed2865b3b741968ecb01f601ac739808b07133b6405c8238865b022c0358ed9080e02e406d887f0e821dc40e2c17f1c6d02ee0018ed501763b6a0dfcd6113da06fc74b40bb9db2101c05c80db086603cc739806b1db2101c05c87450e821c8c396838e80073b6476d84070176374c07880f3038a35847398ed90172036c41680650e8a1d0433f838f000601f20e2c0b91db2036c21940bb9db23b6c20380b901b6022c71b806702fe02ea089cd6100720194765808b1db2101c05c80db07a615cc21682290e823b245e883ad1cb20b6c76840bb8ee202ec3a0849d085a0f3c1e98f3f1dad02e631c83991db2031405c81790aae11bc23191271c6e3b6c07c80f101ee30b41c480671d96374c73986e5071e1a1a05cc63907323b6406d80c519523b7434a8edb0df63b4c84d834d1736150405c855b08da38dc033817f0916071476580fb1ce620b4287832d1c0a119c089812a838b02f40e28dd300b20a3a0e2ced91dba09a476d817f00ce102406d80c51952022c8f984150ece3b442c882d71d9246fc20b916f038a27b2245ced90812036c07c80f101ee3b2c6e98e7301163f4c24546fb8d2a3b6c76c840901b60e846b080f901e203dc7658dd31ce60f74372850f11c11a56237863987323b6406d87a11daa03e407880f700d610141cd8ecb1ba639cc769808b09163ecc31c86948ddb3b6406283cf07a60d8c76b448b80a61b941e98ed7069e122a372c3351a223a5c70281531edd1b2e0bc8ed48ceb2554764463982e238da245c37f10b20f3c6888e0488c7358476c87a10742426c769444b8e261f6a11ac4ff0f5d085613581d70c361eac3da86e50dee085411a431da3821f6a143c5f913c9089e2648e13050e089c03a8b910b0e350c18e8c4313fa0a1c113807517221f8c17c86fb0ef21f6c2b089808583132430d8b110c710a1e709822709920a1c4268b9118862e344fe428798860c7422582c11302384c1e789fd04d6075c11385270fb619d43be86ff042b0b1414c828704d61c5436b850d201a08540a2817308c613440f642c18582112e174894e85830b0418ec2eb09150b064fe822708961344621861b166e2e440eb826b0c0616f43698711042a290c18e81ef05de1f8416088a700f21c9a225cc4303ae09ac112897d18860c6430d822703ca2cdc4c284890aca06ac43486ed00f2064c6a0810b1ccd104e8669209089508ce3a98232878b12ec56c41658082040c046806b08263f7c34a86b91f66059404f849d079e0f121a1c34307ae1b2c38b809e88c311841c043bf94f21efc51f83bf146d1efe50c8a3f14d51e264ae87c90f9e26645364515835637ea22cc28505e21fa214ac4d1023e145437b874d052a16fc22c477385122f8a3afc5db0bbe2a3a39ec613047a311238ec28f05cd07162eb81c5022a2bea2d8c89d05da)) (q (ReplayFast.packedGroup 6 0xc00087210e4a1cc47b083bd02c641145b68edb1cb23b4404a8c05009b0b6c8df403b9c6e3b540078ed7000a38140018d6100761e8457787250e523d8434280b5056100e676c83cf001e3b5c0098e7307a60f446e98af91da5004e0308dd3009a004c76c850f001e3b5c00180391daa01b476980bd07563582036c039010501360078ed7002610340ba809100da38dc7b08067009a3f7a057c71707750136072810680273b6c237804d0026018405787a0817709c407586ee815f1bac6e940139db611bc76a800f1dae00140098e04809b11bc76a8039801e3b5c0028e050732004e57780bb1c6d003e00780611ba5003e0578ed9007239cc0078edb0a1e101c07683cf009a4152007c0df1db2004c769839b080a00e473980ed0006003c71b40bb9ec60d82057ced900263b4c001863f1ac22d84026867a80733b640098ed30006013433d8b611ac2055c01c404d80263b4c38f86a500f602bc76a4013809a004c6e940af88de01b476d40619db2038c0028e05008202bc05d8ed500c23b4c7a580131ce63b5c71b83d306c2430c04f4061880a018205dc0e3000a38140208003075611bc76d8e3700da04043538fb30d4220fc04f81211da60f3c227805320dd01861ee839b00c102be76c80051c0a01040018d6110663b4c05780bb07a6004c76b40af9db2000c6b088331da6038c3d080af08de3b5c76d915b0d161aa4036c0051c0a000c063404d800228ba009c3af069e00147028003002602bc2378edb1c6e05fc15886a71ec23ecc3408b131ac2014c7a590751ce611f43eb8d1080273b640098d6100da11f483a401381c6013476a8405000a3814020834f000601f433d86850e3e1d241c680131c6e000c4298f61080a41140b18e591db640cc1e2406da23a374c026834f1daa1014029837d079e001470280031e9639cc71b8d1102e201b4343404d869e001470283990f42014c5668f4b20ea11f41be8dd31ce60f3c688804d1c6d02be2378edb01ba3cfc24e8ed9000a38140018001080e38dc0f3842b019202ba06ec3ed1db2374c07184071c6e032604580051c0a000c080817f1f7d031e5788e3681830eac0ab8088817b2d84815870e800b001424180c881772c4c06e9090813b108406c4083874e3b52036c71f0d4a0e340098f9e800b0014243806d024d0016002806d1a95013e0a98082800b0274769806d09363d240a98e731ac2013c00240b980ea25a2027c09d1da6013c76c4005807e0394001807d0d0a1d2476c80050f823b6a04ec09d00da04aa057d0cb1ba5027603686c2808b01ec02283dd08ad01b623c8ed9013a11ec23e806c813b11f476c84671da6013c22780030002233c0418d61007e2d8433d867d0d4a1c6c410836f1daa004c221846f11aa3b6c2768f9f1c6d013e000839b07423b540278d6080db119c769811b00060f641ee83db1ba647fc6b083a1118202bc469400d845a2daa001ced90006003409e905f1c6e04f46b0814101923812001c00d027a417c0018e73000204f40d48e37030a06ac0068d610282381420e8ff0801b01b471b800d1da635840a08e0508ce07fa036c00d1da604f4000810c80c3038c5e7809e801b04f4000800d07320e840448d60801b374c0018e73027a018400680c703c22e54855400d800639cc00683dd01c610bc3a18fb3107d01860308d611d96374c03683dd0d161d143ce833510d608941148e970cea3b72036cecb1ac20f74045813d0e4619fc58789ed0176381402d81231c0a0194018810f1c6e39640bb88571dba0fcc03d8ed480c304f401cc0012419003620484071dba096c76d4003827a00040018d611c6e04fc7af8e04800701cc3f84001801a00046e980f1105a00046e980f11ac2018476d800d1ce63b6405c803900063b2201cc065011e08e2001c0011ba603c46b0806501ea3b2c0308edb001a39cc0ba8ed90a1e101c00185d30b9e175406d8ca905ba0b5c72c8ed1011a0c6c7e2400180c23b6c0068e731db2143c20380b901b6022c01c842d0e861d047d9809f00020e3a01cced907ba1bb4769400d80c23b6c06280c10186303407d8dd31d96003470280bd0d6e00e40368e5902f6416201cc0bd0d16030406180c5181a374c07b8d610072027476c80db215e2ec40508ed31dae0f3c8fd40bd801a381406080c3018a30346e980f71ac202e433f8b130177050471b400d813a018476d80030d6a39640bd80bb001a070c0f4400d8182030c0628c0d1ba6022c07b8d61007203ec76c80611db6101c05c89ed001902ee07d8ecb0182030c0628c0d1ba603dc6b080b91db2016c02e89ed1d2e3b4c587822d202242ba04ec49d1db2018476d840701b602f46e9808b017639cc07b80fb1ac23b2c032803901fe38dc0888b1b1cb201b4081809d1da20eb4343411180ca022c7e5410385b2000a07fc061038a3b6a05dc0bd1ba63b640308edb080e02e406d81910a1e05d471b80ff1da613bc3b187690d521b141b081991c0a02ec41640ff87ba21c441f40bd9db2018476d80f31ce6143c07a8ecb01e2358405c80db018a38dc41687470d821af4362867f08221d243718ed510fe3b4c84d85571db902ee1d881530ea901b600185d30b9e175465482290175018676c806d1da602f40308d6116c219ec38f807b01bd02f605e806180c2037e2378ed480c301b476980f11ba6) (ReplayFast.packedGroup 6 0x7e4062905102d2111406185a30cae00cc1a6837106a615a459a845d02c1040626d86250c3e037c0b381f9018a41440b48445044e032c14780350a5a426c08084dd076607048bc82090c0a005c4d489e91442271450e8a0313c60bc48db410189b607e418b8605075e1b6206ec05d0182196c26d865101961974312861f0b0e1b241fd80dd003103fe00c80df89b6032c06ec4450a020f0c55f828f0df2212202ec05d01820792063c0171285018e00b88fc80bb136c2c380c701fe0f0c00c8abf036a03746b3805d00c60a2425782af06122c5c06f4063803206d403180dd0202173c2fa826305cd04062b0820281ef288c4e489b503ba277202ec0c1065e0172041ca39143629b40eb8ad080bb136c07b8879075e136c2c380c7018203fc1e083c300322afc0da80dd00ba12bc07b810110f2020c5a080db051217746b387c70ad2180c0d382ad0b5614947a190a31416041c1f482cb08fa089c16787cf10ca268a083cb2b05360f3c2858859020e0b2c5978ad7027a00dc0848dad1ca637e45748e268213042404f83231b6d042634586910d521d247e884311c69041e7348e571b8a355c700816f028a07b2041c2890ace17e40c785610a62007c0414063802e040a02ec0f709b6161c06380ff00320f0c55f80dd1ace0f04060810110f2018c3f5871d00ba014c00b81070206158427f859f09e230da083c5a50fd6041a031cb8900c5040e49789ad1346250c40288fc80c7161c2d584db018e03fc00c83c3157e03746b380c100c60c5c8a940638b0e136c07b8879018e03fc00c83c3157e03746b380c102021c7402e858709b621e42d58f4306b61e8c72b8eb31d563a7c75b8e2f1aae380408480e90812050403140f7820603fc2c380c700320f0c55f80dd078203040808289095e0c345a080f7014603d40e88603089a153c2d541038182161c06386c901fe040c26d801907862afc06e8d67022203d48a98fd505ce0a0c086835b0f461b3c0ae88c9118e1ffc45f410d87862afc08641118182161c06386c901fe040c26d801907862afc06e8d67020216ac3f5871d01460154083810d89e206b2083c35b0f4627b4367815d116d040e07f8501003103fe06080ff0203161c26d8a0c8027130400940ff89b62e0c2c384db07f6030406381f901ea16ac07f8559020212fc90482428203161c26d83fb07ea016406380c103f203d42d580ff0ab2104c0b485550a8205e436484b9020218cc1978c9b180e322c64a815f190d040631582d30a3503fe2c383fb03f203de07a8aae81db1c6458440dd8c56172417240c781ba0b4431580c7003206d406080ed08f203dc2468b35039903de1e081b508f2011c7bf81a70bae1a3482340ed818e0064280858701ba18ac0638019036a03041e183c101da09545fb40ed812e088c00f81cd01da190469740ed81b2161c26d80ec81bb031c26d80c90da2204c26d8587018e0304064863300320f0442683c3076e13c42e4825f003e2a941708c1f0b0e139406e80ed8b5603d4680887881bb163411385c905c20bbc06e879b0f1211a45cf858314e5037635d8875077e00144d140c989760062063c58709b6031c31982d5209d031e2c38d910b8e030426d84bf0b0e07e41fa80c3018a03d405185870b56178c11180330702158c27f90468183161c26d82eb029203040b380c70c6600240648253049602941a485aa819303042c384db05d6031c3198149019208ec6c840c980121724175802b0b0e093c5f180a5180a16aa063c4db05d6196c32880c90c3e030406580c702ce052406e8c1b201e029c51e81e881bf0abc0e440dd89b6030427e40c98182136c328865b0196031c1758167014a087c27e80d881830524175858709b612ec1e080c90182037431940c185d617240048aa5240a0b9460f80a5018103761e08149013203742808c1a81bb03241e181490976026426d82eb0b0e03747ba803515f6029c43c40dd85d6094c31080a7044200d2064c14907860f0425d809905d6161c017801d052212d455282e5183e306c05287d304a5031e2c38d9081830bac2c3824f04a621e41108afa817b074c2b840b58b1a15c2041c47b20fd018618682890835013632880478b0e16aa01dc1f3000100e62938250802722f446181d71171003e26f8076800b14e421d4003985627ec0f98aec8003001470280011ac200e40078ed700063b642378edb1c6e04040bf84a8800300e40098e730002030201cc03b007238dc0078ed71daa0184577804d0d4e1cc458f849d008e3b6c2528e59002639cc0c18399038e05aa023ced5001e3b5c1a3840b1c6e00e40308393009a1a9c3988b1f093a15040098e730002061c0238349010601b405a8e5902d6007401882e909b902d60028e0500064522036c4210365011e76a800f1dae0d1c2058e37007201841c9804d0d4e1cc41de852b163e1ab43858aef073200ec0028e05020201ac0488001194e32ac76e91bf0a8a15ac2c784a71d2e011c33281b900da128472c4083802639cc0c3800123ed01b60098e73030e000416d8ed102fa47dc18c82f6809b003c76b8ed51c6e00e40308aef07320d1c205803b000a3814080806b0122000c0008163208a2db476d8e591da2129c74b8047009a0ef43998667036e0b6c764404d80020254602800f009901860028e050202003c76b83470816)))) (q (q (q (ReplayFast.packedGroup 6 0x42432782eb102a043c59486af0172001a087c0cb1006037c4138109102a208c32785f3101a0a543ee84891045037e06f881f05d6043c4118b9309ae2052087c8230cae0bac087857d1011043e41180b90122023c08791151a36206c2b28007165221bc4b183df10ed043e05c88230122022c3c5873f0ace2024403842907c5037e175882309b62132065c0cb0902208a065c0df1046122440780cb0ffa024404690d50eb61d3c15187dc8203047c3f340df9046037c05840e38912226206fc0cb089e089c0038d6b09b62054242809101161ff44038809023e10a41b3845f0b820f82065c47b101902e62698808816312243ee40af967a160c0508b7d00ba1522050c45503be2492033c5e30935013e515876d1469011608089268083010423b8220808308cc1618041046611dc23e80ca8083010405c80c908f208cc63b8477009e258c61f804500ea16041f7404f88f236e40648233044a3a2c0278e8702623a1423e8866809f3a2c071808b01423a1433590af0d0e013c23783171c523a347418067075902861a6866e808b258c03a8b44808302e4119822508ee11f40d582c9019637ec6dc804101be3a1c0588e8908160d1c022849d1d16038c1e980af01410116119847708fa0b240d580cb1bf602e46dc80df1d0e02c474483470816010463d8225089e0bd40228e8b01c60f4c050868b0e460e4c00b8ae513a62bd2022c0451b7102c6119847908ee043c23e80cb03560b2405c80df1d0e36e422780b11d0a01160228e8a821f0edc23b847d01960b240d584d917de11241af8b3914d22bec02980770d9e25a427388dd11ae160428c40df88ee11f40d5822508de0d547448e291d1a05fc6fd80671b7201043e58e8a817318fc0648479046602e408d86b3249e11f42338477019619ac4b1807501bd02e611980b908fa0b2205cc477019211e4119847d0c7e06ac08780cb0cd602e44b1410f835618fc0498b0d167201648658035062e0d34367889f16ca294c36d81c1116206fc45640df913e2c545af8b5315ce116454940cb838201d45eb40c988f6009202dc8d10495009611985fd004a005c23e82c7067101562fe82eb0caa182c18084ff0a0e1414259830f04e625bc0d080de804b11f411982c70049012626e81eb05c5009601285fd0671009623b85fd08f208cc175843d059206ac01280550292162432880491652043c3ab8b510191015600e804985d616243288b291535009623b81c1035608cc16485fd087a012412880cb0036016c02a802505d6162447181c2819714ec3ab80cb1d1109462f1843d009211dc11985fd08f20bac12884e110b909460e081ab05921d5c0648e89122a021c90e855084874074129423b846601d2064c2c90356005c06481c11d11000e16180028473162413d85b0846711e4090c23308fa11ec1448605108208e409082cb15c108e61448553108108ce23d8568845313e437083a10739088623e81aa8387306c12941c1933622ba0c3c01323be00a40ec81a6813b061c04e4071838607040388f74843f2e74712421d89a21932104c37b070201645f34203913624e408f891a80a3094c0288b0083ff1f4c8ab41f98bc2263428f882e804f186c01341ed8ca613ec324844083cf0c1c06c864704b216aa006c20f00190786293851683a311ec11341cd89aa1e3a0e3c52705f2076c8d841c58ad609da0dfc1bf0af622a20dfcd0f0bb218540df8ae3114106fe68786150bb21e3c265805d114906e613581d9063906de225850c836b076c14c866904661bf20d9c57b0bcd06b62c084d30f71069e479811f11d106668ef836906d625aa0c7c9ed1129013640e804c81ff03fc3394045873601120b9c5cb02e505ee83a8b4e82ef1214221417584ce09d20b9c5c5051505be2c3898682d31f4c0b5416784f6299458386eb13e9059634c868e82c710944be416185de1dca0afc57d2345054e49686151b910526328821c82471c246ab412185f6488208cc6111c21044e0ed826b0b7a1832088c3690b02076c6ea82f8821b1bdc17c410989ea1ebc27a84d708fe1fea083c29d123904063388b0281db03b452040ff80ba0a8206fc6552449037626f89ee819726b44c883b912ed032646d88e4800726a40018000818f24b42c78ada81870bfc91140c183a601da02ec0c100ba189406180c7003e0a2412f80c900c7136c031858707e9031e060806309b6161c06180dd03f2017432d86510186008400f86570cba005c35d80c10c4a032c52b82270032139455f825f050621d43a5878f1f0a1f341df8293018e26c43f78a8881bb028c43c40c380c6017406183c88197136c0318bef0196015443c40cb80c6161c06184f280c7136c02e865b0ca2032c031837906e60304312837501ba0a3c32b861f155215a206ec02f10a1030e02e865b0ca21974312861f018203fa031c58700c6364402c80dd0186340206ec4db216a018e02e85a300c60e1c32d80c10ca2197432b86250c3e0f0c07f801f06ee15a400c8abf036a097c2e785d30abe0ab414b406380ba196c113835f0182197432b86250b0e136c2d480dd003e008402f805907f6006455f825f0512005c03182c3077e28944ab826b1d45037606e801909b642d406ec0dd00ba16a4060865b0ca2197432b85870202030e02e86510cb6136c31280c10c3e197406f81670b0e) (ReplayFast.packedGroup 6 0x4dc5df82cb077e004c0b080fb18f205a60a18c5e82c3170c2e491530566005a089c009010a032c08980850253170c2e490150b86172415b41138bc207942f182c71822323400083bf01ee004c105807513fe2d344ea40f980720e7c66740cb8bc2121c2b44085801202144f882570bc60814100917b003e00bc05d84870252032c6038c11002645cc5fe8bf31805032e2438257001203e42f1804d0b9218ac89881890196067a07cc0090bc20efc4578137191a30f40a281410662315a05dc5e10ad1021614f80f9003e02142438f70807305a42b08965044205a45fc8113007208940dc85ed01760c6417689670a56163c0b081c70b5a2a344b1875f0af6150c5cf87070dba1eec25188ef0cda060413d8a710379071e4b380bb02c22a2c2be81b90b1e00e42f6811312c61d7c2a187bb042e0bbc11c416192ce044c477856d12c502ee05d81c7125902ee4b1822b11de1dfc0b081b902261f4412280ba8457258c2ed81c702262fe43c7857b1259071e47781610372150449a8285038e1c0c3bf89e1156227ac4b141c782c224d437b82f912c505860dc85ed0072044c4b1875f0a4e071c115892d0af62a443dd821702c108ae47789630ada259a0e3c1b90b1e259a0dcc96308862a542ef8b5d02262fe42bd879f0ef221b4477403991de258c0dc8a2702262fe401c41b982262fe44b181e1120d044e08984c902d2178432b81cb120d044e0e3891f11de05a44b187db0efa1bfc162828303b20a6426482211ad624d44a381b7022629640dc82ef028a07bc143889e838f23bc4b184c90c3608840b481c7106e35ac53f4221923e258c110862d02d218bc426895a84430884477857917f21ee2110c3cf02d211ec3bd419988f61204113416992c625a42ec8bf90c1e1eb40b48b8b0e9505a64b4891f171a23ba0a9c1271d5a0664700413b83b614d43dc404d82d2054c113804d0c2a0884229892c809b05a40a9813b0c1e1eac37b804d044e17642fe878f0af60b3c49688fb03b60a4c141830d05d60ad20a9c13b0c1e1eac0268169044e17644d086150f1e17bc17583a2809b05a411380550bb2183c3d587b50e2a054c4a889a10c2a1e3c6f586770b2a01320a9c60f0f5605a411385d902a608ac0b48227130615b4479422b8c1e1eac3a687750ac6110c40b8845046a263a110c6190c2a123c496421d899a14cc59e849e834f161c26f810909ee30348f041a180ea24a20b4c9490277015400b41338caa0c043c18133034217f41808b9505d219541e58647061e0272099c13b0602124c32a85fd00921e0c19c8169026504ee2f986110671023e555808f0276377a048c1a711290156024860b0a0a0c045ca850704e60ba432a833b170a17f4187896f01e6024402a83390c0e05a60b48a7a841327cc104421b80ee074c27542158f06222416c84c683fb017407f8019088e17f455341f984fa2dca0f5c6eb14c9077e1308c490b3d075e30b908a825b0774096410d8a4e17c408687030efe3e443c684b6829b0a140a64003802e000a065c05d0195012632a85fd05d2182c21a8301170a0c3c283816b1752012205dc1db14e9001e00380ba839b001c5ef40eb800e03aa0e1c0071641065e0038196837f001c518417f800e1a4a0a4c0071fbd04c6367815d115d04b62c18538804f120423d80268077184401d410f8b06077472141018bca1eba013c635004e26244c7821d12f5037e308801481a318440fc40c18dd60142057c7971259009e4c9802712be159c4c84027804e03044c580750bfe0c0c1898a5b015e0bb413d92210b122d5a057c0af062a28b44de856d14bd030623f8442804f030406883cf002e0c3433b80df0a6e25240578a2d004e2cf43e88a5e81bf2adc52e8b2d178a2f1c3fa8a090bd215fc7d182150e71034606080cb83ca01da060c443002e0bac0688289061a158c0fe40b982d220aa048c52100ed023e555821b04563a8a046c24317b5022e0c9897c809305ac00e8048800f207c046808f000e0304045408d811e001c0468d052229023600380b90632005c06580070c1e1eac3ac808d0122435402e8884819708cc43e408f903e032c003808f0f0e1eb47fb8890811f001c05c8319002e032c06f881b0c0618542ec808d0122023c080889110de3fdc2be87ab0aea1d6429285bb1e5e220c1448b43039a21da080c00701720c6400b81010a4a16bc30487ab0eb20234048805d1106435405b88768203001c0658091011e15d42bf88911086343c2c3808d01221d64175805d1106435441a8877025a221a06fc091011e346c41340cb81be206c06587ab0f0a001c05c8319002e0244047888f0a560c345dd857681bf001c05c83191356005a065c60f000d02e600380b9019604c406f40cb800e040405c880300ea022c7fb80cb1125040600381010172200c0038ff70262043c065884e8263001c05c8ff710062244065ca5b0195043e0e981db03ba001c05c8ff7100620ec0998828820301d405c80df90aa17ac304800681973e8c40d40b98f561e1440c9115103d02c625880188117362c8919114800f001c411808b011e1fe4058880d0ffa02e43f981d7045e103c37385b91f0a0a6408f87dd0932089c11888188173032c40180070ff209ac3f940b188f6208a003c82308f61ff44118007101e203408080b0800f1ff406f8823104e)) (q (ReplayFast.packedGroup 6 0xd3c21883fb0e821a240758cca8007002430f86270b56039400180070ac601b2001c5c9000618ac17040038006039425d84190316025400385c30c3e189c23f83331096079a001c0e5003e0034003839909ca002430f86270086011c0018085001616ac560858d00fe1a143a48011044a012c01e826f00463252025c043000e012c023801f00060214005839900122b0403f86850e920044072818b0c3e189c2d58261084216346068225003e021400380e509ca121c44a8023013e31c2001c04b008e03940c5901b01ca002430f86270b560d2407e80e5000e002430f86270b561084314901b07fa170c00f85630b9217840369047057604cc001403d803e021400383990012331c64c8c31007a08b437940438096007c10b80070ac6039400486290c3e178c313804306be16ac2c68421208e013402c808506da406c1fd83a480b3178450e88611431010e00385e1001a007c2b18c170732039431485e30c4e304c02c808500863074210904707ea306402683d113f501660068c150012303c80d81e517ea089407090c107ae173460c404b81ca001c2b185c90c5600cc03682de808f0ebc00340338012187c31385aa803f0034003839901ca1394004862b0c3e178c31385ab0ac641242c68a33048245ec125801f0066008c6038c9b192a45ac6448c8d00ca10141558c59192205f40fb817f0e460f3c1c1807b1925008e2f085e3077e01341f580828023001c1cc80090022330c0d88cac8023002456080070732008c0d88cb10e5e32ca003c007001a305401c801118260e6c60c4011800e2ff405d85e306f6001c02580110e0a002430f80850ab2011a025c5410bc6002460780e50c3e189c02c814f0b5630641c08c17084216642ac80bf08060db46058c07032e05b40b88c0d180500462f1837b079e001c3828bf50012303c31d8c06801b11bc072400781ca11bc01c8007002200e42f1837b01d1001e01c8007001a00461d08bd2801b03a401c4007800e002466280e70bc6189c314845101ca187c2f085ab19d6003424d813d18ca00441fd8ce900b2100c1c080330eca32bc10681e3037e335c0b88c0501e63202008c5e319d6002430f86270b56331401c80e5069e053c07c89f31ea60042006c0090c3e189c2d58cc50bc618a4228803901ca14740068ce9069e053c4f9801181fa01f4602820f00950036072851d1902142c67580090c4e331407385e30d860f3c03284e5076e100c7a6888b0e8a1d0c3a0833f0d521cc407583bb19ae12740c6816b025631bc6328d312089001e2f186270c52114401c80e50012187c1cf800d0a3a011c6418063111633bc019840b06da326c003814318cd001e641800919922b0403280e5041e0044003868319b21bd46028267047e14f41118cbe80c7320c0048cc901ca178c1a7814f0e7627cc07e8c51193630140a286cd19b100362f18039073e0f3c00485e1093604f46648c6700c633bc1a7814f13e630cc0068c9a80c700e41cf80091992187c31385ab027a0edc20580bb0ab2018c659816d037d018e07284210b2a018c28440e999b633841cf8c12804700246648c0f0046331a072c0090c3e189c2d585c30bc2171c23a834b0aae15a205fc009158203bc6074085810a02fc603820d190d02fe107880a810b00246078c8b0416329203ecb7f1935012e0048cc519ae32041368c2e8087304c60a8c070dbe302a005c00b1826012c603403f817e278a005c03f007a324a004c00b001204a4021400b8012010c04285410b9215642ae800b027a0394085807d064e03dc07d8c81190a315c63e814102fa30ec0898399075e31fc64180e90399044e2f180390dd2246207dc13d0bc605140a18127187103de09e810b0bc62ff4601812717e5027e09e85e3028a050c61c81ff18b101f607d8c5e80170024021800b013e03dc03e8c1081ef18a42f08f43076a09ec37583bf10f202aa04fc00903de010c13485e1013e0af42438c8d1e8a3042005c5c90086002407281ef04d21784039800b013e0af40ae90091919027e45788950daa183a005c5c900860024072800b013d0396198832b2211027e004804300fa31e2005c0090086002c62f807d857a09ec009400b81ca00f4042855d0696139400480430ab21f7c14d83190b9217842f1817102721aa47b086c10d02066c03e850b073209ec24d83bf0106287c31e4009808602142a0800903ca169404f8327066203dc1978c71193631646488ca1190e102400540f780860c9c2e4825d1785027e0428563007216945bd85c50b863354668809f0abe333c0dd839f1821027e021800903ca323413f86a3010602141ca846f19a618dc17e8cca8087010c004809e8153082c000409f9506178416185e303ca32341df81d501ee01344db808305e2332a021ca830b92010c12c82570571010e14d800914fa405c0f28f8b05022a8411b80db022604f42418487007204dc5fa8c0718062ff460c8043015205c42148bb9013d04de0048f8b154229f411b8113026e079414d82690bc2178c0aa8c71077e07540268a9701050556243803903ca405c2f1832f1936309c62c83a11646324c353815506f63ecc61e83cf1a2104de0f2832f1919044e0f285e105962efc09b8c7902d2004a07dcc11028631e2042c0850bc20ed42b440cb877e30f2042c0850196044c2f0800903ca) (ReplayFast.packedGroup 6 0x354023851f0a21046e44e827b0b120bb45e08133208d01360268045803e04742bd8ad50c2a017406787bd0ede08cc02e80cf001a12442bd8615025211f4092810b0236011488b80748253017406783e481070fe41294007800e020a08ec007134500fe003803e8227001c0984045800e0112076c00701d9042e00381c0818f001c0634103800e040a082c007135103f600383be81f7001c52840f9800e130a07bc00715bd03ce00388d881df001c35840eb800e21d2074c0071195039e0038bb681cb001c2a540e1800e1aea06ec0070599034e003831e819f001c0d140cb800e0a9a05fc00710e502ee003888c8173001c52640b7800e2a8a059c007163902b600388fc8157001c4bb40a1800e245a04fc007151102560038a14811b001c5f24077800e255a03ac007136101be00389fa80c7001c4974055800e2762018c007128500be00389848047001c572401f800e26b200ec2890085003e3758f4501190026017801d006201ba003c01f000e00244d289a1059e1d74007802308ee1e52011c43d1fee1ea479587ab0f0a007c160899f0c02116c02e8076801f002400f800f0ba2007c34d805d093d003e003801f122215fc4d040078012001c00f89a4800f001c00f89a0800f001c32d85891fee1eb400f82eb00c600f403484c9001e00340e980231bd6123a003c01f132a3fdc3d8878100ea007c02a8007127e09146ec40559fee1ea479587ad00aa37ac175828900ba00340e28b2680ab007c3ae84ad00ba1e52004c055001101d647c801f80ea08cc00f404d8632010200fc0950c1e1eac3ba804d03a6362c00f8b69097a183c3d5801f0bb216045bb809e812b013430787ab0eea074c04a8d8b003e25d2026c077003f176430787ab0e9a007c01c80a10476013402e800d102e02ac2bd898281574724499878e814301d411980ab0992018c113401f890e02ac00f8479009a01d4055858b014209ec21385631422034c0d482fb1139028623c8607009a089c05082cb0a5e06ac093857b16b240046fd40a1815a24b42bd805d014102b600f80ab9cba0d12051c3ff0d92005204fc4c50f1d02562c08b86810b061441e828c81071e9c497408183a607e203fc5870cba011a03ec18702a501ee1c8818e8007000c0fe406d8006085202dc00300b501ae00181c880d3000c5ad406780062702032c003025d018e00185b680c3000c5034059800616ca029c0030559012e0018af6808f000c31940438006175a019c4db0019001e0198007127d00ce0d08043006601d402a804b0f561bdc8ef91ad127d00ce23b8075127e00e403a81a1006600340238995050a17ac02a807500961ea438080690f661dbc79587ab0eb21eb42ec81d7134a132c2748799164e169c88b867905e60aa421581c302921cdc35c9061106a12ac2b584390779011e02a807500962c2c3ea800d00ea125c57f835d09d20ba42df8283023900ce021803300ba011a025cff70101011e21f84d900ee21ec0594043808e0174021404780ea24fc02a8075034211f424f856f00660b3c0674043815600ce0d0803300ea086a019c03300ea265402a8075134a3fdc3d9876f0f523cac2c582ed127e010c4b0800c8087000c26d90fe8067068403a893f034a009e32f803c8047176454e86631591004600a8038801b00340088990802f0dac01c400d8006183c3d58023002e01344c98613001a262c4bd80ad020a2434152896c80472adc00b8533009a003441285830b0228b454c801f8cb600f200bc47700190046240800d924a005c0e88989003e008c4528193002e23d44c5800d1326184c00881ab0ace00e403c812d035a34a4486896d16620592006c00d002d008e2448016803f00444a64017932200444928009002e186c00f4017832a183c3d58abd0f1e262c2bd898e802300cc4c480230022005c4c880551326009c41284770439008e4928011002e264402a899314be02b45e340118046197c008803d80060372008c0110046197c4158017132201dc5618183017100ce2858023802e264402a8023104a089c24882f4804f186c30981b30fc9008e30d8017132201544c98613131e06cc4c5401f93162cdc1b24017891211ec093892500220afc2b38039114a005c00f8d0d00f223d200fc6eb0d3229945aa4017823e25ea008c011132201d44c540118902122423d8227114a24942b38039127625ec142879106d6262a006c0271315002e0ec8a868013000c0268651002e0c340fa828910c617fc33b830b001201dc005814b016e03247bf80608017000c26c81cb08b5002600185ff061a07d41858b9710c60c1c2cd8677051219442c3805d179a0f346a880a3219e0dcc0018b970512052c05b8061039e00d2003c29b002d000e019800b0006001c0ad8011000e000c004862b0bc2178c313869923fe094c2a5800d0195004600380030016056c00186290c4e1a645ba8076801b000c2f18151024d001e003800b876a000a003c007000618a42f085e30c4e00e40338cd10016333c0bc8557199a449c23783f502ae334c363850f18f1002e668803900160e6c666400b800618a42f1862700a60dec1c0834f0dd60fea003c0030c52187c1da8007199e0fcc23780212282148a003c00900060ed401c8cc119a203bc28586290bc6189c0358405073633343b08f4b00a60e041e78d4518f2))) (q (q (ReplayFast.packedGroup 6 0x371201fc003065e194401a85f30c8a11bc01a800303ca006c01582650c22151a01ac047004d00be1b48038804f1944876803d005600bc30882c908fa009a017c5fd007e000c015864b164a18c432886470b42163400686170036008c0208283005e11ec082801f019e047456a80eb0fa2133c3a58b9f01da0d7c7c283b707722b4c86781f1016d00be318803d0006008c0178567091205dc0f281ab024e11bc01a85b5014601f2017c023044e000c015801b020a007c52b802f086e028455a8030804f007c01182270006009a020c6510c8e1f142358042807f006c0c585fd004900f60018048805700ac00d85690ca22d24144830d062617fc00d86110802093425c806a8057000c00d86510ace041408e802b23ea1f7c17780a100ee06dc056402b8006159c07e811d003e17fc00d86510b1a15c410b830d169212bc18587830049009e01e811c800717f40018027028d000e03280230ca20324271878300ca008c06484e30a06192c01582eb0b12006c32883110006036460d856700a200e401f837b01bd00fe1cb912706b201b2012c16b022e0454012403d81fa1f42015c2eb005500d60f2803910ce41d43678013024500b609380911c1900967c08042803719dc18086510b2a006c01285890b5500962b1802d0ac2079400d80fd1d46165475b811d004a04042a080230c6a00d403986eb1b8a3acc00f840901f6164c6c5870d0efa1b5c10987f7007a055c0d7403d9cd205c471740358ac203f401280dd03ca006c33b87af0b2a008c64785fb006a27b42a9855d08d6014a01ac06f012a0154269830d007d00b62b082cb02b207942b082c30cee03f415582cb02b6006c2b0829b0ac6009423e803906f603a47188ea51d3235643d28e6a8037158c2ca86511712238c00d856115aa0474012802301a619dc0068617007209a417781011836300406e80fd1eb60da4026401b80720094011801b005a02648c5800d0ac202ec00f80bf023a0dfc2148f1c804b19dc01a8259004a161c08087af004619442b0803d04fa0bac5e68227023a00ac06c841907ee0f9400f403d8cee00d401285950ca200f41928a7d17120f3201ec561004619442c38bcd044e047407e87d1003d00d62c38595177900962c385950ca216ac04986770f5e096407a896e8047009424080ab09020424006801f0772120400f811d08fe3ec4011858d0d55008e00f81d3007204247d88477001a1634011802501d22d2c05b81dd017100967d8859d0bfa238c26f81ed034d008e01c8fb10b1a11dc00f858905d601840748861042e273a001c003004a000c01e80450006001600a804080070bac2c48003006a092c1348005007a0bbc00f80230095015e2148038806b074c0028035003d013679280b2806b0474055869f005d0016002802785d600ac02e87d306da01c407f8035014e017c1fb4005803e04742bd82eb002a01740068617007a000c807826914ae089c17780268007000c01e801f023a15ec02e80cf0009000e011800304d2007c01e82ef0097005430a8ad50196009e7928076800b005456a811d000609a400f861505de02b479287b9013d000e00f8615007a000c01c8005023a008c29480cb01560da424a4005807a001431a80030072017400680cf003e1854022811d15aa15ec3a5874f023a205c017400580ea001404b8217007a0bac2c48311004e020409a4005807a012c00280aa8097132403280f8800b000c01c811d06d2001400f857b15aa185416d803d05d6012c04d804d00ca02c4263404d87ce0232025c58904a6074c294857b0c2a291a002c01f000604742948039042e00f41758589001a034c055815f06d200143c3809b0eee020a002c5290af60ee40af83690709000e00f82d7042e00f4175811d15aa15ec294800500ba000c0678a910b1a0f940b740058ac6041456a811d042e00f40658047003e15ec30a80ad000a16140ed80c6808f0c34081403d85d6162432d803d00d2047407b800d0c2e001c0118004804f007c2c4811d004e194405a85aa804f007c08e85290af61854432801500ee01341134015808e009c02c801501e6011c2c482ed00ce09ec0258b07049e015c0f487d300e1012e13d865d0b1216ac2c6811d042e218400f404780b2005408e82ed04f619742c4804b01e6011c27185ab0b1a15a42aa8445003e0f5402d404b813a005402c82ed04f61624104802106da1edc0fc83f10095003e1768589001e07aa04ec059013a465c13d865d0b1202f405285ab0ad216642cb80d9033a030a05ec65d05da162402384db04f629941b68a6107ed027600a80590935005602c812100b209ec32e85890b5615a42ab804b05da030423e8039058e119400a405980b2007a028c0f100a1016608e82ed04f619742c4811b0b56163402c913b017a07e202cc65d04f6046c04e80d5024a016419e84870255016608d809d05da121c02c8f64824b227420e80270a21027613d865d0b1216ac2b19197060a22740928261208e02742fe8ace824b158c176827b0cba16242d59197060a2c1c127805706da137208dc24704f6197408d8125067a04a4095c2fb058d04a613d865d024a0cf415e8102824b121c08d8185065219742c4856305da465c0928307008e147c10c40bd842e02f208dc563113a046c092c1331421046e20e889d0cba16242b182ed0236) (ReplayFast.packedGroup 5 0x10e24080068083001c002848923bd00fe0128d0c807b001c2b086590d32079419b8d7f04f6153201bc489000d00ce0038481124e159c01b8057124224a401e803f006601fa01fc00311d224c40028923000e159c2408927002e1afc3a8874d0ef21dac8dc9117120206444dd403d800e24a4001803701c6120400282270912159c1758b31003e158400d803d004a009c4d989d70b06274a01ec1e5000a049c68681871aad00e6686802b1c1d00de00380e30c2200c60038489000a049c018800700720462018c00709120014093838b084500be2b38006803f184400340159afa3aac1078ef8801b252c04588a2800f000c070800d023a007c2bd80630f7202b2002c47b000e005423d847d08ee001423c8233059206ac0858f6f1a8e00f401380371d09001e0f2800588fa001c2488004800f11ec11982c908ee06ac0858e6908f6001c08e400588f6001408e8479046602ac050802f0062018a002c47b000900f616481ab02163a2a01dc48308ee12040724031843e00c201cce45027e3a2a01bc1ab0592119c089401d8c0a007201ac39b007100ae1cf8038804f0e8401c402580f200e2011c0d10029006e093873c8033188c0ba400d803211dc006401981ce0174077400d81960174067400b801609e436940038006009400d85688007000c00c802b0036099449f803b133d000e01280190056003402e803d0006006c2b48023004e00dc01a8b19021a2b7201bca49021a28ea01ac0190036000c015803d001a0174011802703b616f413586d3042224dc0f98972804f2a0454f8a77106e28a2011c0250072008c015800d00ba0064013854906d202ba013c3690b02076c088853f127a1df437f813a804b00ac006805d000600f400d80230ace03740f281050196047407e82c30a4e323c4324019801a01740138025139a275400c80390ace015200cc02700460094006805d0a9200645bc8958804f00f44764025815a0064015800d00ba000c011856711d600e447c8527021e26fc4dc8489009e22ca00cc02b001a0174001801b020a159c4fb89c313be285c4eb803906d2087a006c0030036008c00c800d0032006c495801b000600f400c89531226008c00d8003005600f401382ef006a006401285bd0e2209ac1908489133900965828a6716660534565400d801a185c1b289c3142e04b44eb4019806a159c00181e5003600ac132803d004600fc2d28019083e0084308848908f606ac043807a8033006c01a85f3004e0c4401f80250c8600642b380030c2200dc244803903ca2aec1978122806f184401c81e5065e08a436484890112021c06d80371d5a3ac472b8eb50686)) (q (ReplayFast.packedGroup 4 0x1e4c00a400d8066049c1138017003200e40068045113100ce0938027012200cc6fd403da3fe081c06681bb011e0924014400f847a080c178803c801b003c006403d801e041a01dc00f053900e60078bd68067003c4f340078cae001a018c2eb17fd00b60038567000e12240078007005a12040d5402d800e120474580050066384401888a3007200b478a4039800a003c018889511321c145eb81db1d6500ce0028126804f003c0d5402385d6059200bc007001e120428a400f800e1844003800f002e00dc0028127008e159c0108d0d004600944794023800e159c0078037000a049c0118894801f001c00280370122005c2b380030076089c02388ab003600cc02081e1121620bc00780491eca1c141b683970021005e0038567000e066400b4019804200fa00bc019006e0014001801b008e00cc013811f1156010400b81e1112e0bb40248705007900b600b91de804f001c01b8005024e008e08c8007000a00dc0938047004234342fb802700723834236909b175a035c700806b0151008655d8089010e383470880c5004200d41cb8e0e8033001c2b38019006e0014048812703ca2d5200cc007006e0014093809105da20bc2c4800f04f610748d98da10046343400c8f65010a38443828027005901260b380478ac2001a022c0170369) (q (ReplayFast.packedGroup 3 0x60048037005e000400280131d5e3ab401a802c800b00dc01782eb02ca0042000c009005e001c0088037005e008c01b802d005e00143aa802102c6015c0008005044e00dc00d80331242477c014800b0075001e0048007006e00bc0028587001e47fc5d1875502f607ec2d5802103be023c014400f805e0042004c00d0012000401b8fad006e41d46868005005e1c146ab8661004e0e42000c037005e0014039800f004a00b4015801700220dec3828ba10b0e3abc10580130062000200bc00d002b11b40b9801c801f00dc0028032801b001401b802f008e010c0198003001a22ac101800f03e6000401e82630fb2) (ReplayFast.packedGroup 0 0x7c0018043008e003400a8009006e00bc00086990021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30316 : (runProg 6 (evenMask 217) (s30316,get4 s30316 0) p30316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h64 h75 h78 h84 h90 h93 h104 h107 h108 h114 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4070 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R (R Z5153 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5969,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7085 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z188 u84 84),Z4624,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1229 u84 84),(R Z5341 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6322,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3355,(R Z7439 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1583 93),(R Z5490 u117 117),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2440 107),(R Z6726 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3572,Z7698,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5016 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u114 114),(R Z5738 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u62 Z2789 62),(R Z6841 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4114 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1054 93),(R Z5192 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2023 71),(R Z6034 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R Z7158 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z270,(R (R Z4740 u14 14) u78 78),Z270,Z270⟩,⟨Z1358,(R (R Z5369 u90 90) u117 117),Z1358,Z1358⟩,⟨Z2304,Z6398,Z2304,Z2304⟩,⟨Z3413,Z7506,Z3413,Z3413⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5610,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2499 108),(R Z6750 u75 75),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3644,(R Z7811 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z801,(R (R (R (R Z5043 u14 14) u78 78) u114 114) u117 117),Z801,Z801⟩,⟨Z1831,(R Z5770 u117 117),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6877 u104 104),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1116,Z5220,Z1116,Z1116⟩,⟨(R u121 Z2117 121),Z6122,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3254,(R (R Z7249 u28 28) u75 75),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z320 71),(R Z4787 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1430,(R (R Z5397 u90 90) u114 114),Z1430,Z1430⟩,⟨(R Z2344 u125 125),(R Z6494 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3471,(R Z7547 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z548,(R (R (R Z4962 u14 14) u78 78) u117 117),Z548,Z548⟩,⟨(R u1 Z1663 1),(R Z5657 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6779,Z2613,Z2613⟩,Z3689⟩,⟨⟨(R u65 Z843 65),(R (R Z5067 u84 84) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z5821,Z1899,Z1899⟩,⟨(R u57 Z2948 57),Z6947,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3876⟩⟩,⟨⟨⟨Z87,Z4466,Z87,Z87⟩,⟨(R u71 Z1171 71),Z5291,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2164 108),(R Z6198 u75 75),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3317,(R Z7338 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),(R Z4892 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5437 u114 114),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2391 126),(R Z6610 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z7605,Z3524,Z3524⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4995 u14 14) u78 78),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1713,Z5709,Z1713,Z1713⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6808 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3750⟩,⟨⟨Z887,(R (R Z5098 u84 84) u117 117),Z887,Z887⟩,⟨Z1946,(R Z5848 u117 117),Z1946,Z1946⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6986,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4079 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R (R Z5166 u84 84) u114 114),Z971,Z971⟩,⟨(R u7 Z1987 7),Z5975,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7118 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z4654,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5350 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6354,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3373,(R Z7447 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4926 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1590 93),(R Z5497 u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2451,Z6735,Z2451,Z2451⟩,⟨Z3610,Z7715,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5029 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,Z5746,Z1768,Z1768⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6851 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4123 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z5197 u90 90),Z1079,Z1079⟩,⟨Z2041,Z6050,Z2041,Z2041⟩,⟨(R u126 Z3205 126),(R (R Z7192 u28 28) u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4745 u14 14) u78 78) u114 114),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1365 u28 28),(R Z5375 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2316,(R Z6410 u28 28),Z2316,Z2316⟩,⟨Z3425,(R Z7517 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R (R Z4946 u14 14) u78 78) u90 90) u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1638,Z5615,Z1638,Z1638⟩,⟨(R u57 Z2512 57),(R Z6756 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨(R Z806 u78 78),(R (R Z5049 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5775 u114 114) u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6910 u75 75),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4286 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1123,Z5263,Z1123,Z1123⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6139,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3260 u125 125),(R Z7265 u75 75),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4809 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1445 u84 84),(R Z5402 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2348,(R Z6514 u104 104),Z2348,Z2348⟩,⟨Z3498,(R Z7568 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4980 u14 14) u78 78),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u1 Z1674 1),(R Z5668 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2633,Z6785,Z2633,Z2633⟩,Z3696⟩,⟨⟨(R u65 Z851 65),(R (R Z5073 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u117 117),(R Z5826 u114 114),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),Z6952,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4499 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R Z5299 u114 114) u117 117),Z1182,Z1182⟩,⟨Z2187,(R Z6230 u75 75),Z2187,Z2187⟩,⟨Z3322,(R Z7401 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5454,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2404,Z6630,Z2404,Z2404⟩,⟨Z3531,Z7615,Z3531,Z3531⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z5000 u14 14) u78 78),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1724,(R Z5713 u117 117),Z1724,Z1724⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z6813 u104 104),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3757⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5125 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1955,(R Z5856 u114 114),Z1955,Z1955⟩,⟨(R u57 Z3020 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4093 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5172 u84 84) u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5990 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z7132 u28 28) u104 104),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4691 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5359 u90 90) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2283 108),Z6366,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3380,(R Z7463 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4931 u14 14) u78 78) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1595 93),Z5593,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2469,Z6740,Z2469,Z2469⟩,⟨Z3615,(R Z7741 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z758,(R (R Z5034 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1790 u43 43),Z5761,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2848 u23 23) u56 56),Z6860,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4151 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R (R Z5202 u90 90) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2054 u56 56),Z6078,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3209 126),(R Z7207 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4750 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1388 u75 75),(R Z5380 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2323,Z6426,Z2323,Z2323⟩,⟨Z3437,(R Z7525 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z499,(R (R (R Z4951 u14 14) u78 78) u90 90),Z499,Z499⟩,⟨Z1649,Z5630,Z1649,Z1649⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z6761 u75 75),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3663⟩,⟨⟨(R Z810 u78 78),(R (R Z5056 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u108 Z1859 108),Z5781,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4330,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R Z5271 u114 114),Z1127,Z1127⟩,⟨Z2141,(R Z6150 u104 104),Z2141,Z2141⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7284 u75 75) u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4843 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1478 93),(R (R Z5407 u90 90) u114 114),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u62 Z2360 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z586,(R (R (R Z4985 u14 14) u78 78) u114 114),Z586,Z586⟩,⟨(R u65 Z1694 65),Z5686,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),Z6792,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3712⟩,⟨⟨Z859,(R (R Z5080 u84 84) u90 90),Z859,Z859⟩,⟨Z1925,Z5831,Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z6958,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5308 u117 117),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6294,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3331,Z7408,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1560,(R Z5467 u114 114),Z1560,Z1560⟩,⟨(R u107 Z2428 107),Z6670,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,Z7661,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5006 u14 14) u78 78) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1739,(R Z5726 u114 114),Z1739,Z1739⟩,⟨Z2741,(R Z6824 u104 104),Z2741,Z2741⟩,Z3763⟩,⟨⟨Z919,(R Z5138 u84 84),Z919,Z919⟩,⟨Z1968,(R Z5865 u117 117),Z1968,Z1968⟩,⟨(R u57 Z3033 57),(R (R Z7043 u28 28) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4099 u14 14) u78 78) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z5181 u84 84) u114 114),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u71 Z2018 71),(R Z6010 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),(R Z7147 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5365 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2287 108),Z6378,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3386,Z7493,Z3386,Z3386⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4936 u14 14) u78 78),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨(R (R Z2480 u44 44) u64 64),Z6745,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3632,(R Z7751 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5038 u14 14) u78 78) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1818,Z5766,Z1818,Z1818⟩,⟨(R u120 Z2858 120),Z6866,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4182 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z5207 u90 90),Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R Z6102 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3232 u64 64),(R Z7220 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4762 u84 84) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1392 u75 75),(R Z5392 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2334,(R Z6454 u28 28),Z2334,Z2334⟩,⟨Z3446,Z7539,Z3446,Z3446⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4956 u14 14) u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1655,(R Z5642 u114 114),Z1655,Z1655⟩,⟨(R Z2582 u52 52),Z6771,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3671⟩,⟨⟨(R u1 Z819 1),(R Z5062 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1879,Z5788,Z1879,Z1879⟩,⟨(R u57 Z2944 57),(R Z6936 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4426,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z5276,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2159 u44 44),(R Z6178 u75 75),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3303 126),(R Z7322 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4877 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1485 93),(R (R Z5414 u90 90) u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2380 126),(R Z6582 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,(R (R Z7592 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4990 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1701 65),(R Z5697 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),Z6798,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3735⟩,⟨⟨Z877,(R (R Z5086 u84 84) u90 90),Z877,Z877⟩,⟨Z1935,(R (R Z5839 u114 114) u117 117),Z1935,Z1935⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6966 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z3947⟩⟩,⟨⟨⟨Z161,Z4570,Z161,Z161⟩,⟨Z1222,(R (R Z5321 u90 90) u114 114),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6310 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3341,(R Z7424 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4915 u14 14) u78 78) u84 84) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1579 u23 23) u29 29),Z5481,(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,⟨Z2435,Z6713,Z2435,Z2435⟩,⟨Z3566,(R Z7688 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5011 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5732 u114 114),Z1756,Z1756⟩,⟨Z2772,Z6832,Z2772,Z2772⟩,Z3780⟩,⟨⟨(R Z940 u23 23),(R (R Z5144 u84 84) u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1973 u104 104),Z5958,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z3048 121),Z7054,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4071 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R Z5155 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),Z5970,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z7090 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z189,(R Z4627 u114 114),Z189,Z189⟩,⟨Z1235,(R Z5342 u90 90),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6330 u104 104),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3357,(R Z7444 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4922 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1586,Z5492,Z1586,Z1586⟩,⟨Z2441,(R Z6731 u75 75),Z2441,Z2441⟩,⟨Z3574,Z7705,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1763 u114 114),(R (R Z5739 u114 114) u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 Z2790 62),(R (R Z6843 u28 28) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4115 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R Z5193 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2024 u104 104),Z6038,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3202 126),(R Z7164 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z286,(R (R Z4741 u14 14) u78 78),Z286,Z286⟩,⟨Z1361,(R Z5371 u90 90),Z1361,Z1361⟩,⟨Z2306,Z6402,Z2306,Z2306⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5611 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),(R Z6751 u75 75),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3645⟩,⟨⟨Z803,(R (R (R Z5045 u14 14) u78 78) u114 114),Z803,Z803⟩,⟨(R (R Z1844 u44 44) u52 52),Z5772,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6882,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4231 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,Z5237,Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3257,(R (R Z7250 u28 28) u75 75),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4793 u90 90) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5398 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6502,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3472,Z7551,Z3472,Z3472⟩⟩,⟨⟨Z551,(R (R Z4964 u14 14) u78 78),Z551,Z551⟩,⟨(R u1 Z1666 1),(R Z5659 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z6780,Z2629,Z2629⟩,Z3690⟩,⟨⟨(R u65 Z845 65),(R Z5068 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z5822,Z1902,Z1902⟩,⟨(R u121 Z2949 121),Z6948,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3877⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨(R u71 Z1172 71),(R Z5292 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2166 108),(R Z6202 u75 75),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3318,(R Z7355 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R Z4893 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5441,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2396 u78 78),(R Z6611 u104 104),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3527,(R Z7607 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4996 u14 14) u78 78) u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1715,Z5710,Z1715,Z1715⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6810,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3753⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5100 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1948,(R Z5849 u117 117),Z1948,Z1948⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4082 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R (R Z5168 u84 84) u117 117),Z973,Z973⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7123 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5352 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2279 108),Z6358,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3375,(R (R Z7448 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4927 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u93 Z1591 93),(R Z5498 u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2454,Z6737,Z2454,Z2454⟩,⟨Z3611,(R Z7734 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5030 u14 14) u78 78) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,(R Z5748 u117 117),Z1771,Z1771⟩,⟨(R u126 Z2818 126),Z6853,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4126 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z5198 u90 90),Z1082,Z1082⟩,⟨Z2048,(R Z6062 u28 28),Z2048,Z2048⟩,⟨(R u126 Z3206 126),(R Z7195 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4746 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1372,(R (R Z5376 u90 90) u114 114),Z1372,Z1372⟩,⟨Z2318,(R Z6411 u28 28),Z2318,Z2318⟩,⟨Z3427,(R Z7522 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1640,Z5616,Z1640,Z1640⟩,⟨(R u57 Z2518 57),(R Z6757 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3656⟩,⟨⟨(R Z807 u78 78),(R (R Z5050 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u108 Z1853 108),(R Z5777 u114 114),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R (R Z6912 u75 75) u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4294 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,(R Z5264 u117 117),Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z6142,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3261 u125 125),(R (R Z7267 u75 75) u104 104),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4828,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5403 u90 90) u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R Z6534 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3500,(R Z7578 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4981 u14 14) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1675 1),Z5670,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),Z6786,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3703⟩,⟨⟨(R u65 Z853 65),(R (R Z5075 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u117 117),(R Z5827 u114 114),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),Z6953,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4511,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R Z5301 u114 114),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6238,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3323,Z7403,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5460 u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2409,(R Z6634 u104 104),Z2409,Z2409⟩,⟨Z3533,(R Z7633 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5002 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1726,Z5715,Z1726,Z1726⟩,⟨Z2722,Z6815,Z2722,Z2722⟩,Z3759⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5126 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1956,(R (R Z5858 u114 114) u117 117),Z1956,Z1956⟩,⟨(R u57 Z3022 57),Z7009,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4094 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5174 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5998,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4719 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2284 108),Z6370,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3382,(R Z7469 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4932 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1597,(R Z5594 u117 117),Z1597,Z1597⟩,⟨(R (R Z2475 u44 44) u64 64),Z6741,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3616,(R Z7742 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z777,(R (R Z5035 u14 14) u78 78),Z777,Z777⟩,⟨(R Z1791 u43 43),(R Z5762 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6862,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4162 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R Z5203 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),(R Z6082 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7208 u75 75),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4751 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1389,(R Z5381 u90 90),Z1389,Z1389⟩,⟨Z2326,(R Z6430 u104 104),Z2326,Z2326⟩,⟨Z3441,(R (R Z7526 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z514,(R (R Z4953 u14 14) u78 78),Z514,Z514⟩,⟨Z1650,(R Z5638 u114 114),Z1650,Z1650⟩,⟨Z2570,(R Z6763 u75 75),Z2570,Z2570⟩,Z3665⟩,⟨⟨Z811,(R (R Z5057 u84 84) u90 90),Z811,Z811⟩,⟨(R u116 Z1860 116),Z5782,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2941 57),Z6925,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4342,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5272,Z1128,Z1128⟩,⟨Z2143,(R Z6151 u104 104),Z2143,Z2143⟩,⟨(R u126 Z3293 126),Z7293,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4847,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1479 93),(R (R Z5408 u90 90) u117 117),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u62 Z2362 62),(R Z6558 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3509,(R Z7589 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4986 u14 14) u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1695 65),Z5691,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),Z6793,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3713⟩,⟨⟨Z864,(R (R Z5081 u84 84) u90 90),Z864,Z864⟩,⟨Z1928,(R Z5833 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z3895⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨Z1210,(R Z5309 u117 117),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6298,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3333,(R Z7413 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1572,Z5468,Z1572,Z1572⟩,⟨Z2429,(R Z6678 u104 104),Z2429,Z2429⟩,⟨Z3547,(R Z7668 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5007 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R Z5728 u117 117),Z1743,Z1743⟩,⟨Z2743,Z6826,Z2743,Z2743⟩,Z3775⟩,⟨⟨Z926,(R Z5140 u84 84),Z926,Z926⟩,⟨Z1969,(R Z5871 u117 117),Z1969,Z1969⟩,⟨(R u121 Z3045 121),(R Z7046 u75 75),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4103 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u23 23),(R (R Z5182 u84 84) u114 114),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u71 Z2019 71),Z6018,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3191 62),Z7152,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z247,(R (R Z4736 u14 14) u78 78),Z247,Z247⟩,⟨Z1341,(R Z5366 u90 90),Z1341,Z1341⟩,⟨(R u108 Z2294 108),(R Z6382 u104 104),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3388,Z7494,Z3388,Z3388⟩⟩,⟨⟨Z440,(R (R (R Z4937 u14 14) u78 78) u90 90),Z440,Z440⟩,⟨Z1614,(R Z5604 u117 117),Z1614,Z1614⟩,⟨(R u108 Z2481 108),Z6747,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3633,(R (R Z7754 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z783,(R (R Z5040 u14 14) u78 78),Z783,Z783⟩,⟨Z1819,Z5767,Z1819,Z1819⟩,⟨(R u120 Z2859 120),(R Z6869 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4187 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨(R Z2105 u43 43),Z6110,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z3233 u64 64),(R (R Z7222 u75 75) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4768 u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1393 u75 75),(R (R Z5393 u90 90) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2336,Z6462,Z2336,Z2336⟩,⟨Z3447,(R Z7541 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4958 u14 14) u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1656,Z5645,Z1656,Z1656⟩,⟨(R Z2584 u52 52),Z6772,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3672⟩,⟨⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5817 u114 114),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6939,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4442,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u44 44),(R Z6182 u75 75),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7332,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z334,Z4881,Z334,Z334⟩,⟨(R u93 Z1487 93),(R Z5417 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2382 126),Z6602,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,(R Z7594 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4991 u14 14) u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1703 65),(R Z5703 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),Z6799,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3737⟩,⟨⟨Z879,(R (R Z5087 u84 84) u90 90),Z879,Z879⟩,⟨Z1936,(R Z5841 u114 114),Z1936,Z1936⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R Z4574 u117 117),Z162,Z162⟩,⟨(R u120 Z1223 120),(R Z5322 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6311 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3351,Z7428,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1580 93),(R Z5482 u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2437,Z6716,Z2437,Z2437⟩,⟨Z3568,(R Z7689 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5013 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u114 114),(R Z5734 u117 117),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u62 Z2777 62),(R Z6834 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3782⟩,⟨⟨(R Z943 u23 23),(R Z5146 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1974 u104 104),Z5959,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3055 121),(R Z7072 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4074 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R Z5156 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z5971,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7097 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4635 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1239 57),(R (R Z5346 u90 90) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6346,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3359,(R Z7445 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4924 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1588,(R Z5494 u114 114),Z1588,Z1588⟩,⟨(R u107 Z2444 107),Z6732,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3575,(R Z7707 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5019 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1764 u114 114),(R Z5741 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 Z2792 62),Z6848,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4118 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z5195 u90 90),Z1076,Z1076⟩,⟨Z2031,Z6042,Z2031,Z2031⟩,⟨(R u126 Z3203 126),(R Z7166 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z289,(R (R Z4743 u14 14) u78 78),Z289,Z289⟩,⟨(R Z1363 u28 28),(R Z5372 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6406,Z2310,Z2310⟩,⟨Z3422,Z7514,Z3422,Z3422⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1634,Z5612,Z1634,Z1634⟩,⟨Z2507,(R Z6753 u75 75),Z2507,Z2507⟩,Z3647⟩,⟨⟨Z804,(R (R (R Z5046 u14 14) u78 78) u114 114),Z804,Z804⟩,⟨(R u108 Z1846 108),Z5773,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6894,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4239 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z5241 u114 114),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6131 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3258 u125 125),(R (R (R Z7252 u28 28) u75 75) u104 104),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4806,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1443 u90 90),(R (R Z5399 u90 90) u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2346 u125 125),Z6506,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3475,(R Z7558 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z557,(R (R Z4965 u14 14) u78 78),Z557,Z557⟩,⟨(R u1 Z1668 1),Z5661,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2630,Z6782,Z2630,Z2630⟩,Z3691⟩,⟨⟨(R u65 Z847 65),(R Z5071 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,(R Z5823 u114 114),Z1919,Z1919⟩,⟨(R u121 Z2951 121),(R Z6949 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4490 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5294 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2173 108),(R Z6206 u75 75),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3319,(R Z7372 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4899 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5442,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2401,Z6618,Z2401,Z2401⟩,⟨Z3528,Z7612,Z3528,Z3528⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4997 u14 14) u78 78),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1718,(R Z5711 u114 114),Z1718,Z1718⟩,⟨(R u116 Z2700 116),Z6811,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3754⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5119 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1949,Z5852,Z1949,Z1949⟩,⟨Z3018,(R Z6994 u28 28),Z3018,Z3018⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4083 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,(R Z5170 u84 84),Z976,Z976⟩,⟨(R u7 Z1992 7),Z5982,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7129 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4668,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5355 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2281 108),(R Z6362 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3376,(R Z7450 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4929 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1592 93),(R Z5504 u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2458,(R Z6738 u28 28),Z2458,Z2458⟩,⟨Z3613,(R (R Z7736 u28 28) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5031 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u43 43),(R Z5749 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2825,Z6857,Z2825,Z2825⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4146 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5200 u90 90),Z1088,Z1088⟩,⟨Z2052,Z6070,Z2052,Z2052⟩,⟨(R u126 Z3207 126),(R (R Z7197 u75 75) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z296,(R (R (R Z4747 u14 14) u78 78) u117 117),Z296,Z296⟩,⟨Z1378,(R Z5377 u90 90),Z1378,Z1378⟩,⟨Z2319,Z6418,Z2319,Z2319⟩,⟨Z3428,(R Z7523 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1643,(R Z5626 u114 114),Z1643,Z1643⟩,⟨(R u121 Z2547 121),(R Z6758 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5052 u14 14) u78 78) u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u116 Z1854 116),(R Z5778 u114 114),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2938 57),Z6918,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4306 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,Z5266,Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z6146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3263 u125 125),(R (R Z7273 u75 75) u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4831,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1474 93),(R (R (R Z5404 u90 90) u114 114) u117 117),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u62 Z2354 62),(R Z6538 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨Z584,(R (R Z4983 u14 14) u78 78),Z584,Z584⟩,⟨(R u65 Z1689 65),(R Z5683 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),Z6787,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3708⟩,⟨⟨(R u65 Z854 65),(R (R Z5077 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u117 117),(R Z5828 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2956 121),(R Z6954 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4530 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1203 u23 23),(R Z5302 u114 114),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6254 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3325,Z7404,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),Z5462,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2411,Z6650,Z2411,Z2411⟩,⟨Z3534,Z7637,Z3534,Z3534⟩⟩,⟨⟨Z705,(R (R Z5004 u14 14) u78 78),Z705,Z705⟩,⟨Z1729,Z5716,Z1729,Z1729⟩,⟨Z2735,Z6821,Z2735,Z2735⟩,Z3760⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5128 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1957,(R (R Z5859 u114 114) u117 117),Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R Z7011 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4095 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5176 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6002,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7140 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5362 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2285 108),Z6374,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3384,(R Z7474 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1598,Z5596,Z1598,Z1598⟩,⟨(R (R Z2477 u44 44) u64 64),Z6742,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3619,(R (R Z7743 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨Z778,(R (R (R Z5036 u14 14) u78 78) u114 114),Z778,Z778⟩,⟨(R u107 Z1808 107),Z5763,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 Z2856 120),Z6863,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4166 u84 84) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),(R (R Z5204 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨Z3211,(R (R Z7210 u75 75) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4752 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1390 u75 75),(R Z5390 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2330,Z6438,Z2330,Z2330⟩,⟨Z3443,(R Z7528 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4954 u14 14) u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1651,(R (R Z5639 u114 114) u117 117),Z1651,Z1651⟩,⟨Z2579,Z6764,Z2579,Z2579⟩,Z3668⟩,⟨⟨(R u1 Z814 1),(R Z5058 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5784 u117 117),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2942 57),Z6931,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4347 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R Z5273 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,Z6166,Z2154,Z2154⟩,⟨(R u126 Z3294 126),Z7308,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4848,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1481 93),(R Z5410 u90 90),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 Z2365 62),(R Z6566 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3512,(R Z7590 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1698 65),(R (R Z5694 u114 114) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),Z6794,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3715⟩,⟨⟨Z873,(R (R (R Z5082 u84 84) u90 90) u114 114),Z873,Z873⟩,⟨Z1929,(R Z5834 u117 117),Z1929,Z1929⟩,⟨(R u121 Z2963 121),Z6964,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z156,(R Z4566 u114 114),Z156,Z156⟩,⟨(R u120 Z1212 120),(R Z5315 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6302,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3337,Z7416,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1574 u23 23) u29 29),(R Z5469 u117 117),(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,⟨Z2430,(R Z6686 u104 104),Z2430,Z2430⟩,⟨Z3550,(R Z7673 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,Z5730,Z1749,Z1749⟩,⟨Z2744,(R Z6829 u28 28),Z2744,Z2744⟩,Z3776⟩,⟨⟨Z932,(R (R Z5142 u84 84) u114 114),Z932,Z932⟩,⟨(R Z1971 u104 104),Z5954,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3046 121),(R (R Z7048 u75 75) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4053 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4106 u14 14) u78 78) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1049 u23 23) u29 29),(R (R Z5188 u84 84) u117 117),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R u71 Z2021 71),Z6026,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7153 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4738 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1353,(R (R Z5367 u90 90) u114 114),Z1353,Z1353⟩,⟨Z2295,(R Z6383 u104 104),Z2295,Z2295⟩,⟨Z3390,(R Z7496 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z450,(R (R (R Z4939 u14 14) u78 78) u90 90),Z450,Z450⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5606,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),(R Z6748 u75 75),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3641,(R Z7803 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z790,(R (R Z5041 u14 14) u78 78),Z790,Z790⟩,⟨Z1822,(R Z5768 u114 114),Z1822,Z1822⟩,⟨(R u120 Z2860 120),Z6871,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4207,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,Z5212,Z1110,Z1110⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6114,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3234 u64 64),(R Z7241 u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4778 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1426,(R Z5395 u90 90),Z1426,Z1426⟩,⟨Z2339,Z6466,Z2339,Z2339⟩,⟨Z3469,Z7543,Z3469,Z3469⟩⟩,⟨⟨Z546,(R (R Z4959 u14 14) u78 78),Z546,Z546⟩,⟨Z1658,Z5652,Z1658,Z1658⟩,⟨Z2585,(R Z6774 u104 104),Z2585,Z2585⟩,Z3675⟩,⟨⟨(R u1 Z828 1),(R Z5065 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1894,Z5818,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R Z6941 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4446 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5286 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R Z6186 u75 75),Z2161,Z2161⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7335,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4887,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1490 93),Z5432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2386 126),Z6606,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R Z7596 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z593 u75 75),(R (R Z4992 u14 14) u78 78),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u65 Z1704 65),(R Z5704 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),(R Z6801 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3738⟩,⟨⟨Z882,(R (R Z5096 u84 84) u114 114),Z882,Z882⟩,⟨Z1937,(R Z5842 u114 114),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6976,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,(R Z4575 u117 117),Z163,Z163⟩,⟨(R u120 Z1224 120),(R (R Z5323 u90 90) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6314,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3352,(R Z7434 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4919 u14 14) u78 78) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u93 Z1581 93),Z5486,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2438 107),Z6717,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,(R Z7690 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5014 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨(R u62 Z2780 62),(R Z6839 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3783⟩,⟨⟨Z958,(R Z5150 u84 84),Z958,Z958⟩,⟨Z1975,(R Z5962 u75 75),Z1975,Z1975⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7075,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4075 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R Z5165 u84 84),Z969,Z969⟩,⟨(R u7 Z1986 7),Z5974,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7102 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z191 u84 84),(R Z4651 u114 114),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u57 Z1245 57),(R (R Z5348 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6350,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3372,(R Z7446 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4925 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1589,(R (R Z5495 u114 114) u117 117),Z1589,Z1589⟩,⟨(R u107 Z2446 107),Z6733,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3579,(R Z7713 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5020 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z5742 u114 114),Z1765,Z1765⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6849,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4119 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R Z5196 u90 90),Z1077,Z1077⟩,⟨Z2035,Z6046,Z2035,Z2035⟩,⟨(R u126 Z3204 126),(R Z7174 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z292,(R (R Z4744 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1364 u28 28),(R Z5374 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,(R Z6409 u28 28),Z2313,Z2313⟩,⟨Z3424,Z7515,Z3424,Z3424⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1637,(R Z5613 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R (R Z6754 u28 28) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5047 u14 14) u78 78) u117 117),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u116 Z1847 116),(R Z5774 u114 114),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6896 u104 104),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4274 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R Z5262 u114 114),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6138,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3259 u125 125),(R (R Z7260 u75 75) u104 104),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4807 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5401 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6510,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,(R Z7560 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4979 u14 14) u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u1 Z1672 1),(R Z5666 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6783 u28 28),Z2632,Z2632⟩,Z3692⟩,⟨⟨(R u65 Z849 65),(R Z5072 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),(R (R Z5824 u114 114) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),Z6950,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5298 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2177 108),(R (R Z6214 u75 75) u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3321,Z7400,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5452,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2403,Z6626,Z2403,Z2403⟩,⟨Z3530,(R Z7613 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6812,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3756⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5121 u84 84) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1950,(R Z5855 u114 114),Z1950,Z1950⟩,⟨(R u57 Z3019 57),(R Z6995 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4091 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,(R Z5171 u84 84),Z982,Z982⟩,⟨(R u7 Z1993 7),Z5986,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7130 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4679 u114 114) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5357 u90 90) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2282 108),(R Z6363 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3378,Z7461,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4930 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1594 93),(R Z5505 u117 117),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2463,Z6739,Z2463,Z2463⟩,⟨Z3614,(R Z7738 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z5032 u14 14) u78 78) u117 117),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1788,Z5752,Z1788,Z1788⟩,⟨Z2836,(R Z6858 u104 104),Z2836,Z2836⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),(R Z5201 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2053 u56 56),Z6074,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3208 126),(R (R Z7205 u28 28) u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4749 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1385,(R (R Z5378 u90 90) u117 117),Z1385,Z1385⟩,⟨Z2320,Z6422,Z2320,Z2320⟩,⟨Z3430,(R Z7524 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z496,(R (R (R Z4950 u14 14) u78 78) u90 90),Z496,Z496⟩,⟨Z1644,(R Z5628 u117 117),Z1644,Z1644⟩,⟨(R u121 Z2548 121),(R (R Z6759 u75 75) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨Z809,(R (R (R Z5053 u14 14) u78 78) u117 117),Z809,Z809⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5779 u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2939 57),Z6919,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4311 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,Z5267,Z1126,Z1126⟩,⟨Z2136,(R Z6149 u104 104),Z2136,Z2136⟩,⟨(R u126 Z3291 126),(R (R Z7278 u75 75) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4842,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1476 93),(R (R Z5406 u90 90) u114 114),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 Z2356 62),(R Z6542 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R Z7583 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4984 u14 14) u78 78),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1692 65),Z5685,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2640 116),(R Z6788 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3710⟩,⟨⟨(R u65 Z856 65),(R (R Z5078 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z5830,Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6956,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4531 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5303 u117 117),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6266,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3326,(R Z7406 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,Z5465,Z1553,Z1553⟩,⟨(R Z2423 u43 43),(R Z6654 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3545,(R (R Z7647 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5005 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5725,Z1734,Z1734⟩,⟨Z2740,Z6823,Z2740,Z2740⟩,Z3762⟩,⟨⟨Z917,(R Z5136 u84 84),Z917,Z917⟩,⟨Z1959,(R Z5862 u114 114),Z1959,Z1959⟩,⟨(R u57 Z3031 57),(R Z7017 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4098 u14 14) u78 78) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5178 u84 84) u114 114),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7145,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4734 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1312 u28 28),(R Z5363 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2286 108),Z6375,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4935 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1604,(R Z5602 u114 114),Z1604,Z1604⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6743 u104 104),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3620,(R (R Z7749 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5037 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1814,(R Z5764 u117 117),Z1814,Z1814⟩,⟨(R u120 Z2857 120),(R Z6864 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3823⟩⟩,⟨⟨⟨Z35,(R (R Z4167 u84 84) u114 114),Z35,Z35⟩,⟨Z1103,(R Z5206 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6098,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,(R (R Z7217 u28 28) u75 75),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z310 7),(R Z4753 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1391 u75 75),(R (R Z5391 u90 90) u114 114),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2332,Z6446,Z2332,Z2332⟩,⟨Z3445,(R Z7530 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4955 u14 14) u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1654,(R Z5641 u114 114),Z1654,Z1654⟩,⟨(R Z2581 u52 52),Z6767,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R Z5060 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5785 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2943 57),Z6932,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2157 u44 44),(R Z6174 u75 75),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7310 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4857,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1484 93),(R (R Z5413 u90 90) u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2377 126),Z6574,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3515,(R Z7591 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4989 u14 14) u78 78),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1700 65),(R Z5696 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),(R Z6796 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3733⟩,⟨⟨Z875,(R (R Z5083 u84 84) u90 90),Z875,Z875⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u125 125),Z6965,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z3915⟩⟩,⟨⟨⟨Z159,(R Z4567 u114 114),Z159,Z159⟩,⟨(R u120 Z1217 120),(R Z5316 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6309 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3339,(R Z7418 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1577 u23 23) u29 29),Z5471,(R (R Z1577 u23 23) u29 29),(R (R Z1577 u23 23) u29 29)⟩,⟨(R u107 Z2433 107),Z6706,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3564,Z7675,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5010 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,Z5731,Z1751,Z1751⟩,⟨Z2745,Z6831,Z2745,Z2745⟩,Z3778⟩,⟨⟨(R Z938 u23 23),(R Z5143 u84 84),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1972 u104 104),Z5957,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7050 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4054 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4107 u14 14) u78 78) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1051 93),(R (R Z5189 u84 84) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2022 71),Z6030,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),Z7155,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4739 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1355,(R Z5368 u90 90),Z1355,Z1355⟩,⟨Z2300,Z6390,Z2300,Z2300⟩,⟨Z3412,(R Z7502 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z456,(R (R (R Z4940 u14 14) u78 78) u90 90),Z456,Z456⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2493 108),(R Z6749 u75 75),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3642,(R Z7809 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z794,(R (R (R Z5042 u14 14) u78 78) u114 114),Z794,Z794⟩,⟨Z1825,Z5769,Z1825,Z1825⟩,⟨(R Z2877 u117 117),(R Z6875 u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4211,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R Z5216 u114 114),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z6118,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3247,(R (R Z7243 u75 75) u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z319 71),(R Z4784 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,(R Z5396 u90 90),Z1427,Z1427⟩,⟨(R Z2342 u125 125),(R Z6474 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3470,Z7545,Z3470,Z3470⟩⟩,⟨⟨Z547,(R (R (R Z4960 u14 14) u78 78) u114 114),Z547,Z547⟩,⟨Z1659,Z5653,Z1659,Z1659⟩,⟨(R Z2586 u52 52),Z6776,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R Z5066 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R Z5819 u117 117),Z1898,Z1898⟩,⟨(R u57 Z2947 57),Z6946,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4462,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z5288 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u44 44),(R (R Z6194 u28 28) u75 75),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3306 126),Z7336,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4888,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5433,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2388 126),(R Z6609 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z7598,Z3522,Z3522⟩⟩,⟨⟨Z599,(R (R Z4994 u14 14) u78 78),Z599,Z599⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨Z2665,Z6806,Z2665,Z2665⟩,Z3739⟩,⟨⟨Z884,(R Z5097 u84 84),Z884,Z884⟩,⟨Z1945,Z5845,Z1945,Z1945⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z164,Z4582,Z164,Z164⟩,⟨(R u120 Z1228 120),(R Z5340 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6318,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3353,Z7437,Z3353,Z3353⟩⟩,⟨⟨Z387,(R (R (R Z4920 u14 14) u78 78) u84 84),Z387,Z387⟩,⟨(R u93 Z1582 93),(R Z5488 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2439 107),Z6723,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3570,(R (R Z7692 u28 28) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5015 u14 14) u78 78) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u114 114),Z5737,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u62 Z2781 62),(R Z6840 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3786⟩,⟨⟨(R Z964 u84 84),(R (R Z5151 u84 84) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1976 u104 104),Z5966,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3057 121),(R Z7077 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4062 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30316 ok30316)
