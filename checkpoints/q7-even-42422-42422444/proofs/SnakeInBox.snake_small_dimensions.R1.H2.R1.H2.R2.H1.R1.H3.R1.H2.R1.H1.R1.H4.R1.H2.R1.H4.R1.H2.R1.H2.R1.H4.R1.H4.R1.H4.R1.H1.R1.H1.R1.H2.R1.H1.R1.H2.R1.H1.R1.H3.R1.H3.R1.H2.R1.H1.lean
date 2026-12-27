import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s38208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 8191048005539336503318) (lf 90117)) (node (lf 1315075282931302404) (lf 1117002666804314136) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15638012041) (lf 8412553067204515938358) (lf 15638012041) (lf 15638012041)) (node (lf 128108608659657) (lf 1130500273559961622) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 79174032212100) (lf 1035913685262712860) (lf 855785095410728998) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 7822257242551085383708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843385361) (lf 102261695660090) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 138002669437008) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 1035927978913873974) (lf 882809985267433534) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 102266795671606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239497) (lf 9150611993433217990732) (lf 15101239497) (lf 15101239497)) (node (lf 3211529) (lf 693629114103578632) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 125353654616164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 15033303136) (lf 14161633475) (lf 14161633475)) (node (lf 17248821457) (lf 1117015860944175200) (lf 17248821457) (lf 17248821457)) (node (lf 3309885) (lf 1071938084570038284) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1597573) (lf 3424633) (lf 936849887629803542) (lf 1597573)) (node (lf 10847144912192639614982) (lf 117655261069336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132727140427) (lf 954863184077553718) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355929156955920744490) (lf 1130507970409906202) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 80999653353768227677749252) (lf 13691347020) (lf 8560081977201117233194) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 918820091930968092) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229187940496) (lf 8265060189303468556360) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577650871) (lf 138004682801220) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 109960223211592) (lf 999913472794427462) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 12482986042) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1810525) (lf 1008922871877861460) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 8560054936911655288840) (lf 3326223) (lf 3326223))) (node (node (lf 10537361549) (lf 85769423388696) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311491) (lf 837764094731173932) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1130480481410842632) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457353) (lf 8560081960708442816524) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 8560289131788860375062) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 112160655638556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301325) (lf 9150593966940080570422) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902862) (lf 1130496976098770982) (lf 16040902862) (lf 16040902862))) (node (node (lf 385035) (lf 15436144742) (lf 936849889374634032) (lf 385035)) (node (lf 3959873587) (lf 963856089681149980) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 8486511190180933402696) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 761917) (lf 6051162634893771505672) (lf 761917) (lf 761917))) (node (node (lf 117108525670547) (lf 116557561413716) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341815) (lf 116561923440716) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 8486511197877514797142) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 855758700689211400) (lf 3244315) (lf 3244315))) (node (node (lf 1302679) (lf 900814488306286616) (lf 1302679) (lf 1302679)) (node (lf 8412670172895966150788) (lf 954857685043019820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130525561388253192) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 675621312663830548) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 117653515730951) (lf 7453250307880231714852) (lf 1105927)) (node (lf 33538393350181) (lf 8412490002516081475612) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 918836584605384762) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1130517867088445482) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 918828891312324652) (lf 936856486981271620) (lf 1433735)) (node (lf 101167016476820) (lf 1035913683316555804) (lf 101167016476820) (lf 101167016476820)) (node (lf 65426780905495) (lf 954875278705459276) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105569) (lf 7231790284410349322248) (lf 2105569) (lf 2105569))) (node (node (lf 118209782145171) (lf 125351037190155) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515697) (lf 14362034262) (lf 1515697) (lf 1515697)) (node (lf 123160269275294) (lf 1117015860944044122) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 8560289124092278980616) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 963872580610506776) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 1008900881645305900) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108013067185963174) (lf 138004682342412) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440993) (lf 7674728321559367811092) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 747680006213517334) (lf 548871)) (node (lf 11611185315) (lf 1035940071326973976) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 7527172402059630149686) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 137998776188950) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 109960827576454) (lf 11543085063) (lf 936849888703545382) (lf 109960827576454)) (node (lf 3288719399) (lf 837755299711893532) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487312) (lf 1008908578226700346) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 16846274744) (lf 8121147447) (lf 8121147447))) (node (node (lf 1450129) (lf 900822189115768890) (lf 936853181466984510) (lf 1450129)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159665344712) (lf 1117004865827848268) (lf 123159665344712) (lf 123159665344712)) (node (lf 3326217) (lf 8560027915313891016712) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 136348770959466) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412128323) (lf 15301738596) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913040483) (lf 125351842627684) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 8191029985643268849676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3539321) (lf 855766397270605846) (lf 1597575)) (node (lf 127005875364007) (lf 136347495645208) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 8412679167994082541622) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 1130517866014703642) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479126669) (lf 14362001415) (lf 936849888971980842) (lf 112710479126669)) (node (lf 1450033) (lf 918820093407363100) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 7896161336625625464904) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583272) (lf 16846274630) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 1035937874518523976) (lf 130856782643270) (lf 12013723795)) (node (lf 105015911211163) (lf 12483117114) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 1026937270790029396) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 7674638242969750470664) (lf 3277077) (lf 3277077))) (node (node (lf 14832345237) (lf 13422362648) (lf 14832345237) (lf 14832345237)) (node (lf 112713432342661) (lf 837764095804915756) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474425509) (lf 1130488177992351752) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260747) (lf 999900281742016524) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630683653) (lf 9059893259) (lf 828755800259641370) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 123155772080156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 1035927977370370102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407076245678) (lf 1130511269750145062) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 868363) (lf 7674728336952530599984) (lf 647199)) (node (lf 1466515) (lf 1035913683048022044) (lf 1466515) (lf 1466515)) (node (lf 14295916693) (lf 1026930673720262728) (lf 14295916693) (lf 14295916693)) (node (lf 2056413) (lf 7010393326728413020168) (lf 2056413) (lf 2056413))) (node (node (lf 14295474325) (lf 116557293158484) (lf 14295474325) (lf 14295474325)) (node (lf 11732412989545260630046) (lf 126457528238156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338139) (lf 1026938369899003990) (lf 6510338139) (lf 6510338139)) (node (lf 3440925) (lf 7674728314962298044424) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 94565516541976) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 963864884297777196) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238713586335814) (lf 1130484879725854732) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3490135) (lf 7674584206371291693076) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 123154362794008) (lf 7674638258362913259556) (lf 581639)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 7896161328929044070458) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 1130507971886301232) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 94567328858156) (lf 114361557975110) (lf 1695919)) (node (lf 30239992635415) (lf 102266124582956) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 9150548943038434689100) (lf 14430134423) (lf 14430134423)) (node (lf 3219847) (lf 8191020976244990836744) (lf 3219847) (lf 3219847))) (node (node (lf 963870386419851398) (lf 7516930059) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140750240546992) (lf 14362165334) (lf 140750240546992) (lf 140750240546992)) (node (lf 53332690051153) (lf 1117018059967332442) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211569) (lf 6051198665889813790732) (lf 3211569) (lf 3211569))) (node (node (lf 6644097059) (lf 1035930175722176536) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874249) (lf 1026915280557473836) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243941) (lf 1130500273425743892) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375461) (lf 999880487445512212) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3506545) (lf 828755799991205910) (lf 286739)) (node (lf 15369347237) (lf 1026937269984591896) (lf 15369347237) (lf 15369347237)) (node (lf 113813212455107) (lf 900819988549009462) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080077512) (lf 1130525562327777302) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 352267) (lf 12214919222) (lf 882796791127900198) (lf 352267)) (node (lf 4228243495) (lf 7822320292945868685340) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 1026922977138868282) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798679) (lf 1130517868430622782) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 102263910252602) (lf 999906875724578884) (lf 1543675923)) (node (lf 16711622839) (lf 126456051843126) (lf 16711622839) (lf 16711622839)) (node (lf 136354475966664) (lf 8412679184486756958292) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260685) (lf 7231871349203642138632) (lf 3260685) (lf 3260685))) (node (node (lf 837755303000948874) (lf 774704900767711256) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042054213) (lf 136354877866086) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 1117019159479058534) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7453223273088327909388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3391869) (lf 8560172038198548529174) (lf 1335443)) (node (lf 1035927981531652230) (lf 125351842578456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323595) (lf 9150548930943806783542) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194605) (lf 1130494776941264932) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552835717) (lf 1138778) (lf 882798990151155754) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 8412670146501176623132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 9150539933640156676168) (lf 14295916739) (lf 14295916739)) (node (lf 17249018089) (lf 1130525566220091472) (lf 17249018089) (lf 17249018089))) (node (node (lf 7748434236364146507923) (lf 963882479503720524) (lf 8560289163674697580624) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 116561655005256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 1117009263874359380) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 882806691161735176) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 737304) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 900814490990870572) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132901) (lf 1130500272620437512) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211601) (lf 7674728317161321299980) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 123154362793995) (lf 936849887898239002) (lf 11074084997)) (node (lf 837765199679471754) (lf 10469900316) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 1116992771199991862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921200) (lf 1130525563401519142) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1187975) (lf 16643981319) (lf 8560226095687728234544) (lf 1187975)) (node (lf 12550824099) (lf 8412724189696705167388) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 9150620998433449492552) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754267504860) (lf 7674476113383164837896) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 30238247673875) (lf 117657073041494) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292335) (lf 117661971955796) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 9150621006130030886998) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 936823494653034504) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 918834384642424856) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 963864885774172204) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 1130496974353940492) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473755) (lf 792714902975676436) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 136348502523928) (lf 882795691616272420) (lf 1122313)) (node (lf 130303739125901) (lf 7822239228152575868956) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 954865383100809274) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1130517867491098672) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 94567329038380) (lf 936859785516154954) (lf 3288473613)) (node (lf 101717107957927) (lf 117659287601196) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 1117004865827717196) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 6124994647185017716744) (lf 3318163) (lf 3318163))) (node (node (lf 153933305774088) (lf 123154631311456) (lf 153933305774088) (lf 153933305774088)) (node (lf 5570601027) (lf 15301640282) (lf 5570601027) (lf 5570601027)) (node (lf 193520556802128) (lf 136347495776346) (lf 193520556802128) (lf 193520556802128)) (node (lf 3424567) (lf 828743704692031500) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 918844280247222296) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 94565517049900) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 1130514567077117972) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506533) (lf 8191291198819703324692) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 8560081966206000955414) (lf 1106053)) (node (lf 1368103) (lf 1008923970718318616) (lf 1368103) (lf 1368103)) (node (lf 112163810721930) (lf 9150503894947532996662) (lf 112163810721930) (lf 112163810721930)) (node (lf 58830516477995) (lf 765696606900404250) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 12483387450) (lf 936839987327451174) (lf 1400971)) (node (lf 16040468655) (lf 900805694495195164) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 1116994970223247418) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 138001863196740) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 918844284475113544) (lf 1071971073677459524) (lf 5570224147)) (node (lf 33539064422427) (lf 109963645616186) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955625001034) (lf 116555346821204) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211535) (lf 6494019600652427411464) (lf 3211535) (lf 3211535))) (node (node (lf 51129237069837) (lf 918820090991050776) (lf 51129237069837) (lf 51129237069837)) (node (lf 112713432342723) (lf 8412535047308448284716) (lf 112713432342723) (lf 112713432342723)) (node (lf 1035953273856082082) (lf 137999045009434) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 7453250294686092181516) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3506557) (lf 999881586957139990) (lf 1089541)) (node (lf 58827831877675) (lf 94568469331996) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1116992771199811638) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1130514568150859812) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 15301640199) (lf 1071967773397696554) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 963856088204754972) (lf 11879702701) (lf 11879702701)) (node (lf 963886882651390098) (lf 9150548940839411433544) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056379) (lf 138004683014238) (lf 2056379) (lf 2056379))) (node (node (lf 10182728842672787832836) (lf 112159246647372) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009373) (lf 126457259802696) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 117654858448982) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 999900281473581064) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 868376) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 8412634126500250615852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062977070778040484) (lf 74774642999304) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391829) (lf 1071967771384430604) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 109960223064088) (lf 8191210137324945391642) (lf 13221601413)) (node (lf 26941055131661) (lf 7527046286976412385308) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 900822187169611834) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 1130507971483648042) (lf 958547) (lf 958547))) (node (node (lf 1302667) (lf 819749693805658123) (lf 1044939579503476798) (lf 1302667)) (node (lf 12013838485) (lf 9150593952646429409308) (lf 12013838485) (lf 12013838485)) (node (lf 52232641470487) (lf 954875277229064268) (lf 52232641470487) (lf 52232641470487)) (node (lf 210014640521278) (lf 6124985639985762959368) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84022336846697872777953286) (lf 117656804786262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564857) (lf 126458065109076) (lf 1564857) (lf 1564857)) (node (lf 123710025162959) (lf 1026943867054456922) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309863) (lf 8560199052099731406856) (lf 3309863) (lf 3309863))) (node (node (lf 1843357) (lf 1026920777309929496) (lf 1843357) (lf 1843357)) (node (lf 57729259987013) (lf 94565114265644) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 1130514566540247052) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 936849887495585812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 819740903416971292) (lf 1044925280483328036) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 819740901605031964) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 963872581952913466) (lf 62127843418185) (lf 62127843418185)) (node (lf 1126035161941164210) (lf 12348989510) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5436219409) (lf 954863185889493046) (lf 130855843856464) (lf 5436219409)) (node (lf 135802102669479) (lf 126455380754476) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711868629) (lf 9150593979034708475980) (lf 16711868629) (lf 16711868629)) (node (lf 3514795) (lf 675614715594063880) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 1117015862219309152) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644359235) (lf 16643981402) (lf 6644359235) (lf 6644359235)) (node (lf 1843423) (lf 9150612004428334268512) (lf 1843423) (lf 1843423)) (node (lf 3440955) (lf 7453151215494289850380) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 1008916274136809496) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 7527109351664846848054) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 138004682407956) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309929) (lf 6272586621870053474326) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 738672806958759958) (lf 155653)) (node (lf 10773348923200854310916) (lf 963882476215304216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044949476249731208) (lf 8486340043499488362550) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915977) (lf 101165137043478) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900799099506311300) (lf 85771235967004) (lf 882806693175001126) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 837755298638151708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 102262098313274) (lf 62128917192721) (lf 62128917192721)) (node (lf 991351) (lf 122058139672670) (lf 991351) (lf 991351))) (node (node (lf 1187977) (lf 100064887128118) (lf 8191237178713918963774) (lf 1187977)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 1035940071595622476) (lf 16711950549) (lf 16711950549)) (node (lf 3227913) (lf 6272631650169745866760) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 9060614250) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 136354475212896) (lf 15235375299) (lf 15235375299)) (node (lf 1843409) (lf 1035953265735155812) (lf 1843409) (lf 1843409)) (node (lf 3244351) (lf 5682272791614206427148) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138823) (lf 3449251) (lf 999900282413105174) (lf 1138823)) (node (lf 10847144912193109417990) (lf 1117010363385823256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 9150539923744552026166) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1130511268944838682) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 14228185172) (lf 855785095679164458) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 8265060165114212745244) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 918844282260521032) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 138002265882694) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013707411) (lf 109960491647048) (lf 1044949469739221062) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 123157785346106) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510321755) (lf 1008922872280514644) (lf 6510321755) (lf 6510321755)) (node (lf 3178773) (lf 828759097586614280) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 11543085080) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 8264979109117012951084) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 666607519493423112) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490121) (lf 882806691430170636) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1071984264730181654) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 116558702215196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 1026920777712959542) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902830) (lf 1130500274633703462) (lf 16040902830) (lf 16040902830))) (node (node (lf 253959) (lf 15435874315) (lf 130854233178160) (lf 253959)) (node (lf 1499315) (lf 9150548916650155622428) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 1008916274808094792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711431637323710524) (lf 6124949611188743929864) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14295408787) (lf 1008922874092453972) (lf 14295408787) (lf 14295408787)) (node (lf 4228341807) (lf 13690945612) (lf 4228341807) (lf 4228341807)) (node (lf 1008927826794610844) (lf 1008923971389489238) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277083) (lf 7674701293364533772296) (lf 3277083) (lf 3277083))) (node (node (lf 1564831) (lf 94564040146968) (lf 1564831) (lf 1564831)) (node (lf 8412670172896167501956) (lf 954857686116761644) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273252903) (lf 1130531058946473992) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 7453160227091591118868) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 117656804573208) (lf 7674611236765148987428) (lf 73735)) (node (lf 26941055082509) (lf 8486276978811053899804) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 918836585679126586) (lf 14027448523) (lf 14027448523)) (node (lf 13651122103079349665842) (lf 1130525563669954602) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695879) (lf 954857688331354156) (lf 999906881764573252) (lf 1695879)) (node (lf 11946721428) (lf 85769424027676) (lf 11946721428) (lf 11946721428)) (node (lf 12618104422856248672278) (lf 9150539935839179931724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 666607516339306504) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 126452897726554) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248493745) (lf 123159664394326) (lf 17248493745) (lf 17248493745)) (node (lf 1008928926440472734) (lf 1035953265466703962) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309867) (lf 1071984263790657544) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 102260621656088) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1008900882047959084) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365787996326) (lf 1130485979774369812) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473761) (lf 8560172037099036901396) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 7674593214670058078230) (lf 155659)) (node (lf 125905692565667) (lf 112157300195352) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 7822320307239519846454) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108541542600) (lf 909809595953266710) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 109960827576452) (lf 11543830572) (lf 999900283486847014) (lf 109960827576452)) (node (lf 4228259887) (lf 837755300114546716) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 1008908578629353530) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974951) (lf 1130511271360757822) (lf 974951) (lf 974951))) (node (node (lf 1712273) (lf 900822189384204346) (lf 1044939574134489150) (lf 1712273)) (node (lf 9076653868811560468630) (lf 12214550582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475983060) (lf 1117004865827897420) (lf 136354475983060) (lf 136354475983060)) (node (lf 3178765) (lf 6272640657369000624136) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 136348502524016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042021443) (lf 136354743648356) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 1117018059967381604) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 6272586616372495335436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3187075) (lf 8191210135125922136086) (lf 1204363)) (node (lf 819750800901554310) (lf 123152416636952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 8486466144289054965814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742765) (lf 999883787524096026) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552868493) (lf 14362402902) (lf 1044936280029069354) (lf 112711552868493)) (node (lf 62125695688749) (lf 9150503880653881835548) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151171) (lf 8265096218100487585864) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161204) (lf 1130517869235929162) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161207443) (lf 109960491778120) (lf 8191291228506517274698) (lf 14161207443)) (node (lf 1126004372998078634) (lf 12483166266) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321749) (lf 9150611997831264501844) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 8191147077034557440008) (lf 3162391) (lf 3162391))) (node (node (lf 14832345229) (lf 13690830872) (lf 14832345229) (lf 14832345229)) (node (lf 125908377215173) (lf 837764096207568940) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681061) (lf 1130493675550572552) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342667) (lf 1044936278015803404) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 1105931) (lf 7010528444612839030810) (lf 4630814725)) (node (lf 783720904639398026) (lf 125354795368476) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 9150620988537844842550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 137999849930790) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 1138794) (lf 8560172052492199690288) (lf 647215)) (node (lf 12550856883) (lf 85769021243420) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 9150611991234194735176) (lf 14832804037) (lf 14832804037)) (node (lf 2105581) (lf 7231754255613330292744) (lf 2105581) (lf 2105581))) (node (node (lf 14295408773) (lf 116555749425163) (lf 14295408773) (lf 14295408773)) (node (lf 12819325111) (lf 13691076684) (lf 12819325111) (lf 12819325111)) (node (lf 6510338135) (lf 1026938370301657174) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 8191237149027105013768) (lf 3195173) (lf 3195173))) (node (node (lf 14966579355) (lf 1116987273641295896) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 8265105209906579554348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238713586335782) (lf 1130488178260787212) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3359067) (lf 828753600833699860) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 125353386082328) (lf 8560081973902582349860) (lf 1122439)) (node (lf 130304007577771) (lf 6863008536317934354460) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 954865381624414266) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130511270421233712) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 1008900883859898412) (lf 122058139484230) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 109962706092076) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716439) (lf 1008918473160212556) (lf 16577716439) (lf 16577716439)) (node (lf 3227907) (lf 8559955857719852957704) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 136348502523994) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 14362214486) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 126450951569498) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 6124985642184786214924) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 102261695397912) (lf 11208532131) (lf 11208532131)) (node (lf 12101532530700077023300) (lf 9150611975841031946284) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500755045) (lf 138001058529300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 1044916484390305812) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 765694404723032086) (lf 548883)) (node (lf 125905692565637) (lf 116555346771992) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 7822338321638029361206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930565173323) (lf 138004682424342) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 614411) (lf 12214255627) (lf 7674728331454972461094) (lf 614411)) (node (lf 11879702699) (lf 7896107269240841109532) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 9150611983537613340730) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 1130525565012131902) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 102263910383674) (lf 1044942872669372484) (lf 1812111379)) (node (lf 2039993) (lf 12214681654) (lf 2039993) (lf 2039993)) (node (lf 52233044189259) (lf 963886875604074580) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293453) (lf 747672309632122888) (lf 3293453) (lf 3293453))) (node (node (lf 837756402512576650) (lf 819740897712504856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042086981) (lf 917610) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 136347495825514) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 7674584201973245181964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1071964473520586774) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1117018059967332376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 1008906378532306998) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 1130496975964553252) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552966797) (lf 15033491552) (lf 7674728333653995716650) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 954848890023739420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 963880277460566088) (lf 14295916691) (lf 14295916691)) (node (lf 17249018041) (lf 1130531063778312272) (lf 17249018041) (lf 17249018041))) (node (node (lf 1220629) (lf 963882479772155980) (lf 1071978771064275024) (lf 1220629)) (node (lf 9224227823600260169882) (lf 117661166649416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 1117009263874408532) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 101164197134344) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 15033171992) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 7896125292435443646508) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474179749) (lf 138001058430984) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244369) (lf 8560172032700990390284) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 1105944) (lf 999900282681540634) (lf 13221568645)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 7527172404258653405242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312604388730732592) (lf 138004682555430) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302673) (lf 16644104312) (lf 104465953243198) (lf 1302673)) (node (lf 12550824083) (lf 8486511165991677591580) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 109958679838792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986733119) (lf 8559919828922833928200) (lf 7986733119) (lf 7986733119))) (node (node (lf 30238650343447) (lf 1008923973335646294) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 14227816532) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 117655261233238) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 999873890375745544) (lf 3211559) (lf 3211559))) (node (node (lf 1302685) (lf 954863182198259736) (lf 1302685) (lf 1302685)) (node (lf 98531217821735768159698950) (lf 9150548925446248644652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 1130500272888872972) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 7674638249566820237332) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209157) (lf 10470088732) (lf 7674728330355460833316) (lf 40133852209157)) (node (lf 97318390243469) (lf 7896026204447548293148) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 9150539925943575281722) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 1130525564072607792) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 1044946176573243466) (lf 5435957261)) (node (lf 105015777091751) (lf 11543461932) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 8412724216084984234060) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 6493929528659879837704) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 123154362925152) (lf 1269787) (lf 1269787)) (node (lf 6644342851) (lf 15435874394) (lf 6644342851) (lf 6644342851)) (node (lf 15101321437) (lf 8486529217773582450784) (lf 15101321437) (lf 15101321437)) (node (lf 3522871) (lf 7010429357724455305228) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 954873077803057176) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035269) (lf 1116987273641803820) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755017) (lf 936830094205911060) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 8560226080294565445652) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 855785094336987158) (lf 1138821)) (node (lf 56628540137507) (lf 1026938369496236056) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263322349706) (lf 954863182601158710) (lf 113263322349706) (lf 113263322349706)) (node (lf 1630362445917470794) (lf 1130496975293464602) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 1663115) (lf 13422878792) (lf 1044926379994955814) (lf 1663115)) (node (lf 11745452199) (lf 9150485866255372320796) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 7822338331533634011208) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 936856482484977732) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 954873081225707592) (lf 936859778536783942) (lf 3422773267)) (node (lf 34638576115755) (lf 112162668904506) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765570287955625000986) (lf 116555749474388) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244303) (lf 7231889363602151653384) (lf 3244303) (lf 3244303))) (node (node (lf 33537050976269) (lf 963856087935844376) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111478853827) (lf 9150404810258172526636) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 16845283398) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 8560054939110678544396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3539325) (lf 1044917583901933590) (lf 872488965)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301381) (lf 8412724203990356328502) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1130517866685792292) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 15301927012) (lf 8560226092389193351210) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 8265105201110486532124) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1008916274136957000) (lf 1744981) (lf 1744981)) (node (lf 958525) (lf 138004683096168) (lf 958525) (lf 958525))) (node (node (lf 83418980732527781374738436) (lf 1117004867103031372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1423171021246398492) (lf 13422641224) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 15101304989) (lf 117655261102166) (lf 15101304989) (lf 15101304989)) (node (lf 3522841) (lf 1044936277747367944) (lf 3522841) (lf 3522841))) (node (node (lf 6375596055) (lf 917528) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 918828889097732140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1044961022799544484) (lf 137997836664840) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424597) (lf 8560226075896518934540) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 112159246352408) (lf 882790194058133530) (lf 11074183301)) (node (lf 33538124898341) (lf 7822194192156302082076) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376005711) (lf 900822187572265018) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 1130511270018580522) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 819749699509993516) (lf 130854635896894) (lf 1433739)) (node (lf 12416491669) (lf 1026906484061798428) (lf 12416491669) (lf 12416491669)) (node (lf 65427317907527) (lf 8265096220299510841420) (lf 65427317907527) (lf 65427317907527)) (node (lf 25636356158) (lf 6493920521460625080328) (lf 25636356158) (lf 25636356158))) (node (node (lf 84023517438318590189256710) (lf 1117010364392734806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17248542905) (lf 14227947604) (lf 17248542905) (lf 17248542905)) (node (lf 123160269340878) (lf 1035951066443415642) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326247) (lf 8191291192222633558024) (lf 3326247) (lf 3326247))) (node (node (lf 1843345) (lf 1116992771199516696) (lf 1843345) (lf 1843345)) (node (lf 40136939708425) (lf 94565516918828) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365787996386) (lf 1130517865075179532) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342687) (lf 1044936278552674324) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 900805696441352220) (lf 8560226089090658467876) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 9150404801462079504412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 9150548933142830039098) (lf 62128917192781) (lf 62128917192781)) (node (lf 991349) (lf 16845832262) (lf 991349) (lf 991349))) (node (node (lf 9731940489) (lf 100064886997046) (lf 1044957171689521246) (lf 9731940489)) (node (lf 105015642841255) (lf 11543593004) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101255881) (lf 8486529206778466173004) (lf 15101255881) (lf 15101255881)) (node (lf 3547567) (lf 7674521149379438624776) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707987) (lf 125353654567012) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 1035951066711900256) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 7674512144379207122956) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 1026930672914726936) (lf 15235113123) (lf 15235113123)) (node (lf 15638077641) (lf 7896044233139708969014) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 1130488178931875862) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359083) (lf 828747003898052630) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 7674584207470803320854) (lf 286725)) (node (lf 1315106069256880132) (lf 112156226453528) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 837769593363054646) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 138001058545686) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900799099506311300) (lf 85770967580700) (lf 101166210400294) (lf 900799099506311300)) (node (lf 1433647) (lf 8412553052910864777244) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1116994970223067194) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 138003608961118) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 100064618741814) (lf 8560172060188781084734) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711852233) (lf 1035940071998275660) (lf 16711852233) (lf 16711852233)) (node (lf 3260681) (lf 6493992579054663139336) (lf 3260681) (lf 3260681))) (node (node (lf 87421711769747) (lf 7517061131) (lf 87421711769747) (lf 87421711769747)) (node (lf 1017928978064244931) (lf 126459138850916) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2105569) (lf 1035953266137808996) (lf 2105569) (lf 2105569)) (node (lf 3277119) (lf 675616914617319436) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204359) (lf 3473785) (lf 1044936278686892054) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 123151745499160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 963870381855916086) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 137999044624410) (lf 7584194667) (lf 7584194667))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 101166478835754) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 8412634117704157593628) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 918844282663174216) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 138002668585030) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1008916277022687304) (lf 130855843004486) (lf 14161191059)) (node (lf 11584825526706189451290) (lf 125356808634426) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869909) (lf 9150593983432754987092) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 792708305905909768) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 12214255640) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747322053) (lf 8412553061706957799468) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304034852) (lf 1130484879457419272) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162443) (lf 909828289194442764) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 6272640667264605274138) (lf 2483134469)) (node (lf 102816082665643) (lf 117658213859356) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 1026920778115612726) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 138001058676774) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385031) (lf 15436177510) (lf 855780690921766960) (lf 385031)) (node (lf 1532083) (lf 1008892084881145884) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509764628) (lf 8486529204579442917448) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105595) (lf 6272523563778688778248) (lf 2105595) (lf 2105595))) (node (node (lf 10537312389) (lf 1035944471588290644) (lf 10537312389) (lf 10537312389)) (node (lf 4228309039) (lf 123158993305676) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1008923971792142422) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 882780298453483528) (lf 3293467) (lf 3293467))) (node (node (lf 1826975) (lf 1026915279751708696) (lf 1826975) (lf 1826975)) (node (lf 56629748359235) (lf 954857686519414828) (lf 56629748359235) (lf 56629748359235)) (node (lf 56631493189671) (lf 138004682309640) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 7674521155976508391444) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 9060433944) (lf 8560054952304818077732) (lf 188423)) (node (lf 90673421238057828838834188) (lf 774704904928591900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989007) (lf 918836586081779770) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 1130531061228175402) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 963864887317676076) (lf 1044942878038360132) (lf 1433759)) (node (lf 12349374612) (lf 1116978477548781596) (lf 12349374612) (lf 12349374612)) (node (lf 12618104422856248573974) (lf 8412679180088710447180) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 7453151213295266594824) (lf 3187075) (lf 3187075))) (node (node (lf 963857191810515078) (lf 9329000538) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2105529) (lf 125358687682646) (lf 2105529) (lf 2105529)) (node (lf 122609909481630) (lf 125351439925338) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391789) (lf 5534689831825006821388) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 1008908577555300376) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 9150593961442522431532) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 1130494775867523092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 909808493555925012) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 8191102048734865047574) (lf 286731)) (node (lf 15369281699) (lf 112157702848536) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 8412616117599299239990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 1130514567211335702) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 106507) (lf 11543085067) (lf 1044936279760633894) (lf 106507)) (node (lf 3154468903) (lf 9150422815860589019164) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461164236816) (lf 9150593969139103825978) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974935) (lf 138001460543550) (lf 974935) (lf 974935))) (node (node (lf 14027202705) (lf 918836587893719098) (lf 8560226103384309628990) (lf 14027202705)) (node (lf 1515703) (lf 123157516910646) (lf 1515703) (lf 1515703)) (node (lf 136353804878024) (lf 963886874530332756) (lf 136353804878024) (lf 136353804878024)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 136348770959472) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412161093) (lf 15435907174) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1117018059967430756) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 828747003226963980) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3219847) (lf 882787995034877974) (lf 1335435)) (node (lf 1035923583015338118) (lf 123152819290136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 963870382929657910) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 1130525562596212762) (lf 7584194661) (lf 7584194661))) (node (node (lf 95118293049477) (lf 14362001419) (lf 130854233129002) (lf 95118293049477)) (node (lf 62125695672337) (lf 954848888949997596) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586579) (lf 8412670170690432434248) (lf 6107586579) (lf 6107586579)) (node (lf 16712130793) (lf 1130525565817438282) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013756563) (lf 109960491827272) (lf 1071971074080112714) (lf 12013756563)) (node (lf 1126004372998078618) (lf 136351925076026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321741) (lf 1035944469642133588) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 8560081958509419560968) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 14227767320) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 9150422824656682041388) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 1130494775062216712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 130854232883212) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 828759098794573850) (lf 9463472261)) (node (lf 837765199746654346) (lf 126454307012636) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707800064226900869260) (lf 100063075188790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 1130514568285077542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723245044590002182) (lf 1106032) (lf 936845484885590064) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 85769423896604) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 1035937872572366920) (lf 14832803989) (lf 14832803989)) (node (lf 2105565) (lf 630578719320277000) (lf 2105565) (lf 2105565))) (node (node (lf 954848892909928580) (lf 1117009265149542484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325103) (lf 13691125836) (lf 12819325103) (lf 12819325103)) (node (lf 6510338127) (lf 9150611998930776129622) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 8560172030501967134728) (lf 3227941) (lf 3227941))) (node (node (lf 12819095703) (lf 837769590141796376) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 8412679162496524402732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 1130493675819008012) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 747678906701889556) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 126452897726488) (lf 101166076182564) (lf 1237127)) (node (lf 95119232770189) (lf 7379517370382741323804) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8486457139288823463994) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 138000521019440) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 94567328989228) (lf 127555697705030) (lf 1187857)) (node (lf 65424633159703) (lf 112161729380396) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038103) (lf 112157300310092) (lf 14967038103) (lf 14967038103)) (node (lf 3252619) (lf 1071938084301602824) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 136348770959450) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 136353804124246) (lf 4765294659) (lf 4765294659)) (node (lf 193520556818524) (lf 126451354222682) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309873) (lf 6272559594774731063308) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 102262098051096) (lf 11476967587) (lf 11476967587)) (node (lf 12101532526851584983048) (lf 1035922479409578028) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 57731273498697) (lf 1130507970007253012) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 7674755343157132083220) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 792716002487304214) (lf 548899)) (node (lf 15369281669) (lf 1117009263874179096) (lf 15369281669) (lf 15369281669)) (node (lf 927853687049044106) (lf 918834385582129206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930565173291) (lf 1130493676758532122) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1155211) (lf 12214951990) (lf 8560172046994641551398) (lf 1155211)) (node (lf 11879702695) (lf 900805693421453340) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 1035930175990972474) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986667575) (lf 1130531062570352702) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 102262098051083) (lf 8191291225207982391364) (lf 1812127763)) (node (lf 1531963) (lf 12214730806) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 9150548947436481200212) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 7674593206973476683784) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 837755296490422296) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 16643981418) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 137997837049864) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 8560027917512914272268) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3441021) (lf 909809593067552790) (lf 1597603)) (node (lf 1400875) (lf 126451354222616) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1026920777310224438) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 1130500274499485732) (lf 7315693613) (lf 7315693613))) (node (node (lf 6346382602072256233604) (lf 15033171979) (lf 8560172049193664806954) (lf 6346382602072256233604)) (node (lf 1369155862660497424) (lf 954848890426392604) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430134467) (lf 8265105225299742343240) (lf 14430134467) (lf 14430134467)) (node (lf 16712016057) (lf 138004682899536) (lf 16712016057) (lf 16712016057))) (node (node (lf 46730922074131) (lf 1008918476045942860) (lf 1071984269562019934) (lf 46730922074131)) (node (lf 4094124077) (lf 13422510152) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 1026938369496268886) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 909828288926007304) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 15301640216) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 918828888023990316) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 1130507969201946632) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342673) (lf 936825693676290060) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 94567060045848) (lf 1044936278955327514) (lf 10000375941)) (node (lf 26941055131685) (lf 6715389547731715719196) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 7896107285733515526202) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 1130500274902138922) (lf 974965) (lf 974965))) (node (node (lf 1433745) (lf 16643981323) (lf 936853188446388286) (lf 1433745)) (node (lf 12416606373) (lf 1008892085552283676) (lf 12416606373) (lf 12416606373)) (node (lf 1761367) (lf 1117002666804592712) (lf 1761367) (lf 1761367)) (node (lf 25636552798) (lf 5534689829625983565832) (lf 25636552798) (lf 25636552798))) (node (node (lf 47830836387863) (lf 1026938371845161046) (lf 47830836387863) (lf 47830836387863)) (node (lf 860289795624386718) (lf 123159530176596) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087583) (lf 1117010363385987158) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 1044909887320539144) (lf 3227943) (lf 3227943))) (node (node (lf 1843359) (lf 963870381587218456) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 1008900880974168108) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 1130507969470382092) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211615) (lf 855785094202769428) (lf 3211615) (lf 3211615)))) (node (node (node (lf 40133852274697) (lf 10470121500) (lf 8560172045895129923620) (lf 40133852274697)) (node (lf 130304007577765) (lf 819740900128636956) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 963872580879171642) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 138004682637360) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 900819990092513334) (lf 999913478834339920) (lf 3288473609)) (node (lf 105015777091735) (lf 123156845821996) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101255893) (lf 1008918473831350348) (lf 15101255893) (lf 15101255893)) (node (lf 3449251) (lf 828744803935240200) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 123152819290123) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 868442) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 1026943867457142880) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 7231790286609372577804) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 963880277192015896) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1116987273641852972) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 1130517865612050452) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424615) (lf 1071978767037743124) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 882806692101259286) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1035945568885194776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 8412670160794827784246) (lf 1679437) (lf 1679437)) (node (lf 1630362445917470762) (lf 1130500273828397082) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 1155085) (lf 13422911560) (lf 8560226090190170095654) (lf 1155085)) (node (lf 12819226795) (lf 7822338307344378200092) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 7896125307828606435400) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781975) (lf 1130517868833275972) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 954873081494143048) (lf 999910174259494982) (lf 5570256915)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955624935450) (lf 1117009263874228308) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260687) (lf 765686708141637640) (lf 3260687) (lf 3260687))) (node (node (lf 10478164998020038606868) (lf 85767946993688) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125907571876035) (lf 7527109346167288709164) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 138002668888144) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 828759097855049740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 8191291199919214952470) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 102265050841116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 1008906379203444790) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1130525563267301412) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 15301640203) (lf 882806693846089776) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 8412679153700431380508) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262509879364) (lf 109958277054536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 893021) (lf 5460866824533992112136) (lf 893021) (lf 893021))) (node (node (lf 10182981044251920580612) (lf 963886877550231636) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 13422690376) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1117010363385856086) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 130854232850440) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 16643981336) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 918828889500385324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062975421309026468) (lf 1130514566271811592) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473749) (lf 1071978766500872204) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 112159514787864) (lf 7674728324857902694426) (lf 13221666949)) (node (lf 24741897609229) (lf 7895981168451274506268) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7822338323837052616762) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 138000118366250) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 837764092583575559) (lf 107764488126532) (lf 1695883)) (node (lf 12349489316) (lf 1026906484464451612) (lf 12349489316) (lf 12349489316)) (node (lf 52232641372183) (lf 8412670172889455689804) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 828743704423596040) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517546408279848181766) (lf 123154631229530) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564849) (lf 14227996756) (lf 1564849) (lf 1564849)) (node (lf 1008928926440472734) (lf 123152416637018) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162411) (lf 8560226073697495678984) (lf 3162411) (lf 3162411))) (node (node (lf 123155906789520) (lf 900822184887795736) (lf 123155906789520) (lf 123155906789520)) (node (lf 57729796874311) (lf 1116987273641672748) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 999876090942701580) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 855765297758978068) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205143286557491204) (lf 900805696709787676) (lf 828755801064947750) (lf 9740205143286557491204)) (node (lf 1062946280693907620) (lf 7379535384781250838556) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 1026922976333479994) (lf 62128917192777) (lf 62128917192777)) (node (lf 958565) (lf 138002266783818) (lf 958565) (lf 958565))) (node (node (lf 1187981) (lf 1008906381149601846) (lf 130856783380574) (lf 1187981)) (node (lf 105015642742935) (lf 11543642156) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950551) (lf 1026932872340865100) (lf 16711950551) (lf 16711950551)) (node (lf 3383707) (lf 8559964864919107715080) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 125353386180708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 15101305041) (lf 123152819372128) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 8191020978444014092300) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 109958276907032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399305) (lf 837769592289312822) (lf 14027399305) (lf 14027399305)) (node (lf 13282160193960349040712) (lf 1130494776001740822) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391851) (lf 7010456384819777716246) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 828753600967917590) (lf 548869)) (node (lf 1315106069726666756) (lf 1008918473160097816) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 58829979623499) (lf 9150422830154240180278) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020816129425608) (lf 1130507970141470742) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 109960357789828) (lf 1116978478823964700) (lf 909828290939273254) (lf 109960357789828)) (node (lf 3288719403) (lf 8486340029205837201436) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 8412724206189379584058) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 138004280049768) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 100063074762763) (lf 1071964476204941374) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 116560447045686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950537) (lf 112157703094348) (lf 16711950537) (lf 16711950537)) (node (lf 3293449) (lf 7231862342004387381256) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 9329049706) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 15301689444) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 9150621013826612281444) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3506553) (lf 130854232965142) (lf 1335431)) (node (lf 127005875298467) (lf 7516930072) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742821) (lf 1130514567479771162) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293082253) (lf 14228217940) (lf 909828291207708714) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 918820093004709916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 9150503904843137646664) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 138003608223814) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403111059) (lf 1026930675532202056) (lf 1044957166320730182) (lf 10403111059)) (node (lf 11584834533905444192282) (lf 126456320278586) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241869901) (lf 1026937270387376212) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 7453277314084833198088) (lf 3227925) (lf 3227925))) (node (node (lf 10537312397) (lf 12482723864) (lf 10537312397) (lf 10537312397)) (node (lf 125907840344261) (lf 8486340038001930223660) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132963) (lf 1130485978969063432) (lf 130307766132963) (lf 130307766132963)) (node (lf 3195211) (lf 936849886958714892) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 828753601236353050) (lf 4630618117)) (node (lf 102815948431523) (lf 10469720092) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 9150611981338590085174) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040706222) (lf 1130507971215212582) (lf 16040706222) (lf 16040706222))) (node (node (lf 385055) (lf 1106026) (lf 882802288686039088) (lf 385055)) (node (lf 1466531) (lf 1026906483659063324) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 1026930673317609544) (lf 14295916741) (lf 14295916741)) (node (lf 2056429) (lf 6493884492663606050824) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670533) (lf 116557561544788) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309023) (lf 125358016593996) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034775) (lf 9150593984532266614870) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 7453367386077380771848) (lf 3326235) (lf 3326235))) (node (node (lf 10671579287) (lf 94565113888792) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 9150539918246993887276) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 666609718516678668) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424599) (lf 738671707447132180) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 9328869400) (lf 7453277329477995986980) (lf 319495)) (node (lf 97318390292645) (lf 774704905331245084) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 9150503897146556252218) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 138004682588202) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 963864887586111532) (lf 130855038550084) (lf 1695903)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 963882477557563468) (lf 14967038163) (lf 14967038163)) (node (lf 3195139) (lf 7674512142180183867400) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 9060614234) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2105521) (lf 126458199326806) (lf 2105521) (lf 2105521)) (node (lf 1843297) (lf 125351842578522) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 5682263784414951669772) (lf 3178801) (lf 3178801))) (node (node (lf 3422871587) (lf 1026922976333217816) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 1026915280154820652) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1130496974890811412) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 936830091722801172) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 8560036930209727168534) (lf 548875)) (node (lf 11611185285) (lf 1117004865827602456) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 900819988146356278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093896) (lf 1130517865746268182) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 221195) (lf 11543863340) (lf 130854233096230) (lf 221195)) (node (lf 4228243499) (lf 7527172387765978988572) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 1026922976736215098) (lf 114912858317001) (lf 114912858317001)) (node (lf 974903) (lf 1130514569895690302) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 102263641817146) (lf 936856480001867844) (lf 1204243)) (node (lf 16711622839) (lf 125356540198966) (lf 16711622839) (lf 16711622839)) (node (lf 136354475983048) (lf 8265105231896812109908) (lf 136354475983048) (lf 136354475983048)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 837756402579759242) (lf 10469212184) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55530505183301) (lf 15435956326) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 126451354255462) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 828752500785184780) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3375485) (lf 7674728322658879438870) (lf 1597579)) (node (lf 1035927981061849222) (lf 125351439925272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 963870383332311094) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 138004682457114) (lf 7584194637) (lf 7584194637))) (node (node (lf 112710479093893) (lf 1106010) (lf 1071961176327831594) (lf 112710479093893)) (node (lf 1369121227842879504) (lf 8265096193911231774748) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 954873079682203720) (lf 14430150867) (lf 14430150867)) (node (lf 16712130745) (lf 138004682850378) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 954875280517398604) (lf 1071978770661621834) (lf 14161240211)) (node (lf 1126004372998013082) (lf 112163608428616) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321693) (lf 116555749605460) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 855785093397463048) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 14362001432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571875973) (lf 900814490588217388) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132933) (lf 1130496974085505032) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178833) (lf 882782497476739084) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 117656804573195) (lf 882806692369694746) (lf 10000343173)) (node (lf 837764100167843978) (lf 10469851164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132620) (lf 1116992771199942710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792527921232) (lf 1130517866820010022) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1187979) (lf 1138800) (lf 1044931877553094704) (lf 1187979)) (node (lf 12282388627) (lf 1116978477548650524) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 1035937872975020104) (lf 14295802005) (lf 14295802005)) (node (lf 1941725) (lf 7453115184498247565320) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 117656804606038) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 136353133035596) (lf 12819325087) (lf 12819325087)) (node (lf 6510338079) (lf 1035945569556414550) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 1071964472581062664) (lf 3309861) (lf 3309861))) (node (node (lf 14966579351) (lf 900819985864507416) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 963864885371519020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643239) (lf 1130494775330652172) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 7674593213570546450452) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 9060614168) (lf 130854233079844) (lf 1368199)) (node (lf 130303739125925) (lf 7527091322972686172188) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065200842) (lf 954865382698156090) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056403) (lf 1130514568956166192) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 94565516541963) (lf 15973417030) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 116559775957036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577650839) (lf 112157702963276) (lf 16577650839) (lf 16577650839)) (node (lf 3285391) (lf 6051207670890045292552) (lf 3285391) (lf 3285391))) (node (node (lf 153933305790484) (lf 1035951068658057312) (lf 153933305790484) (lf 153933305790484)) (node (lf 5033730115) (lf 15033172058) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 7517061210) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 6493920523659648335884) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 1116994970222805016) (lf 12013838499) (lf 12013838499)) (node (lf 12101532530700077006856) (lf 1035922479812231212) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528037642343) (lf 137998641971220) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457381) (lf 1071967771921301524) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 7674638250666331865110) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 117653784674328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263389532298) (lf 918834386655871030) (lf 113263389532298) (lf 113263389532298)) (node (lf 59930564976683) (lf 1130494776270176282) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1269899) (lf 12483354682) (lf 1071964474594328614) (lf 1269899)) (node (lf 12819243183) (lf 8412616103305648078876) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322191048) (lf 102262098444346) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 138004682752062) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 1116994971498381370) (lf 8560226106682844512324) (lf 3422740499)) (node (lf 34638710399019) (lf 136351656640566) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909840411) (lf 1008922871206723668) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 8560036922513145774088) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 900805692213133336) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 16643981424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 137998105485324) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 828753600296828940) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 936831191234428950) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 7517061144) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886871749) (lf 100063075057718) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 1130507971080994852) (lf 7315497005) (lf 7315497005))) (node (node (lf 7526974222789667537028) (lf 15033524320) (lf 936842186350706730) (lf 7526974222789667537028)) (node (lf 1369155862660481040) (lf 9150539909450900865052) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430134419) (lf 963880278534307912) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315186360) (lf 130856782831710) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46731190542357) (lf 112159515033676) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 125357748158536) (lf 4094124061) (lf 4094124061)) (node (lf 15101305045) (lf 1035945568885227606) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 936849886690279432) (lf 3424537) (lf 3424537))) (node (node (lf 6375596059) (lf 15435874328) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 8265060173910305767468) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062977070778040516) (lf 1130511267736879112) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375445) (lf 1044912086343794700) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 94567328481304) (lf 130854232997914) (lf 11074117765)) (node (lf 33538393350187) (lf 7379472334386467536924) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 900822186095870010) (lf 5436465227) (lf 5436465227)) (node (lf 958563) (lf 138001058709546) (lf 958563) (lf 958563))) (node (node (lf 1695889) (lf 16644137080) (lf 999903583229689918) (lf 1695889)) (node (lf 12416606357) (lf 1008892085954936860) (lf 12416606357) (lf 12416606357)) (node (lf 52232641470535) (lf 1117002666804641864) (lf 52232641470535) (lf 52232641470535)) (node (lf 25636552766) (lf 6051198663690790535176) (lf 25636552766) (lf 25636552766))) (node (node (lf 47832447000599) (lf 1035945571099918422) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819308721) (lf 125358553464916) (lf 12819308721) (lf 12819308721)) (node (lf 105784551419033653416149022) (lf 1117010363386036310) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 7674755336560062316552) (lf 3260711) (lf 3260711))) (node (node (lf 1286289) (lf 100061598367768) (lf 1286289) (lf 1286289)) (node (lf 44535120453701) (lf 1035922479141044268) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 137998105100300) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 101165002440724) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9739988966106397196292) (lf 774704907143184412) (lf 936838887815823396) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 8412535038512355262492) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 8412679170193105797178) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 138001461477438) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 918834388870463542) (lf 1044949475108126800) (lf 5435957257)) (node (lf 101717107859607) (lf 125355869110316) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150857) (lf 1008918474234003532) (lf 14430150857) (lf 14430150857)) (node (lf 3482023) (lf 7231799291609604079624) (lf 3482023) (lf 3482023))) (node (node (lf 50029859659795) (lf 1117015861950873696) (lf 50029859659795) (lf 50029859659795)) (node (lf 5570617411) (lf 917594) (lf 5570617411) (lf 5570617411)) (node (lf 17248821471) (lf 1026943867859796064) (lf 17248821471) (lf 17248821471)) (node (lf 3391803) (lf 666609715362562060) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 109957203165208) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 7379535399074901999670) (lf 13490495625) (lf 13490495625)) (node (lf 62129454227529) (lf 1130525562193559572) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457383) (lf 1071984264595963924) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 101165136658454) (lf 1335429)) (node (lf 10847144907794593103878) (lf 117654858416152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 954863183674900534) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630362445917274154) (lf 138001058578458) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 42334217805837) (lf 13691314252) (lf 1071978768245702694) (lf 42334217805837)) (node (lf 16040452267) (lf 7896125283639350624284) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 918844281186779208) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 1130525565414785092) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 963880280480464968) (lf 130855440302150) (lf 10134659219)) (node (lf 32439015923739) (lf 117660227125306) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765561280206010400794) (lf 8412724220483030745172) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293455) (lf 7674611221371986198536) (lf 3293455) (lf 3293455))) (node (node (lf 10537361557) (lf 1026906483658555416) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289283) (lf 7822257251347178405932) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 16846274677) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408201) (lf 7674638245168773726220) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 8560226081394077073430) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 109961632350236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 1008906379606097974) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307430383788) (lf 138004682539044) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 253969) (lf 15301959780) (lf 101166881488944) (lf 253969)) (node (lf 1466419) (lf 8486466129995403804700) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 1117002666804461640) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 892989) (lf 5534653800828964536328) (lf 892989) (lf 892989))) (node (node (lf 10537312403) (lf 116557292978260) (lf 10537312403) (lf 10537312403)) (node (lf 34638576148527) (lf 136352864600136) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 8412724221582542372950) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 7231979435594699227144) (lf 3195163) (lf 3195163))) (node (node (lf 1302683) (lf 819749693805658136) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 9150503889449974857772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062977070777794724) (lf 1130517864806744072) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490133) (lf 5682272796012252938260) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 116557292929048) (lf 828753601907441700) (lf 13221798021)) (node (lf 59926403964941) (lf 774704903854850076) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 7896125300132025040954) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1130514568553513002) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 900814492802809900) (lf 909834889216999492) (lf 1302663)) (node (lf 12349489300) (lf 9150611967044938924060) (lf 12349489300) (lf 12349489300)) (node (lf 65427317907479) (lf 954875278302806092) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105593) (lf 7010429355525432049672) (lf 2105593) (lf 2105593))) (node (node (lf 84023517546408279781031942) (lf 125351037190151) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2105535) (lf 136353669906516) (lf 2105535) (lf 2105535)) (node (lf 123160269340830) (lf 123152819290202) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195179) (lf 1071971069650927624) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 918836583665713176) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 8412724198492798189612) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999206) (lf 1130525561656688652) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3408225) (lf 882786895523250196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205143287027277830) (lf 85771235835932) (lf 828759099599880230) (lf 9740205143287027277830)) (node (lf 1062946280693907596) (lf 7527109337371195686940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750363153) (lf 1035930175722438714) (lf 53331750363153) (lf 53331750363153)) (node (lf 958549) (lf 114361558278224) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 130857454469224) (lf 11879456909)) (node (lf 135801968320663) (lf 136350985551916) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711868617) (lf 1026932872743518284) (lf 16711868617) (lf 16711868617)) (node (lf 3178761) (lf 828747002958528520) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 125351842578443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 15033253984) (lf 15235326147) (lf 15235326147)) (node (lf 1843421) (lf 1117015860944126048) (lf 1843421) (lf 1843421)) (node (lf 3522875) (lf 8559955859918876213260) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 109958679560216) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 8264979114614571089974) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835916005) (lf 1130496975025029142) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441003) (lf 693636810684973078) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p38208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd52964c0fb25114b1e1528646a45f048491752c588aa191a961c0e70c8d38ce00e91ec9b9b38cc6e68dd0810f014404352c18aea1582924c099053a1ae4126825324914afe06692bda4be482a95dc81b0ea94ae66ff8de71b5e4ade0b68158a56b03d40788da09c67098c12c8e32a567206c38152a180ce4a82958c0fb01014abe03280cd24c2057a956c4d509ba159472852ab81f203323bac83f0ee94aa607a80f124aa48746d052a781ce0d52952c09b082e375c2198ea49b9b09546e652a3809e020a950c03d00ed4a7e35c86710cca070c1ac830706a94a76416870ca5370b9c90551658cc61b0c8b28812a5331b6441ec6c322ca20f294bd14d0fd14a562d092218cc648843f4529382024a4602b80b48ea71d4c947c82d0ebd497e92f8754a51b019c93c528b8e2e20ac3855289812a013405a52598d92013402781aea43b118c90e46f38f3a1bc606686f30e411b963a887590dca1bc437f879b24b11bb637692878e360332942c0cd0e2e1c6c37286ed0dfe1e5c92cd25900f54a0e40d8796a50309b4126527f8eb21f643cd527d80ce01a4725527b86b23a1293cc1e5043d487604a921ca4ef0dd426e83d2a4eb00c4128527380ce1ae410e920b03be395414e8250a40f025c9035271821e04549178e1aa4df2e4c11c8b2aa4db01dc001815887ff01441ff42b385660332935c0a1055e1c344168768a4d3013c04052678136499623180eaa4bb4974066526390361cba930c72f24bf206c38d525d8e3a468c0ac42b38e3e0acc3b6c6f10ed9496e0d981b71c21496600383cca4af023c0488e1aa4ab03e407a8dbea3ff02540d391fea4a720ac395525180ee0334901d2030dfd493e26e815ea49b0a8403782f304551d0e4028742a4970b9c8d452498512491e0339204a44b48943a85245a402481475a91fd241d490e0d98158a483068491951a9855e46a410e523f90561d4291ec35d247148ee416873ea4731b1c35c827f0506026414e923783da09428bac41d087210cc7548ea11d6a01a422c836d07ae1ea475c84690ac215942b384d522e948d641587928f53116403481b7019a1c5c38d86e50dda1ebc3cb84850a8e0f2a377c73f0dd320b438c400982fe1cfc3a186e90dde1c643d480cd00121032919c6b92463025c0c751fb8ce21994036806f060e47ea917c1c923d148b608f8162a4571cc4914c8050ead489e0ac80770e56489641586fea44720b43925221907e204a90fc6b924230264908521d8866105a8ccc09b2331486e3788758a433013404052179082485641987fca4271d6406686f10e3d481e35c9206a4230a74126520fa2e23ae2906c3591d11030e06380c32417079410e52098af21582903c1270325481615780cd0ece480e4158716a40303e415787670dca1c5c06684591d5147fe02a80b4a3fb118475451fb8d72037c0708354a3f32bf42f78af8a3ef47c471f51f581aa0d528f9c06f054247c60f5822a901b01bc15081eb04591bde37b880ca3df1a0c36b914f0d4d47b60818080a3d711c422451e98d72454e04b81928ee71a0c8a946fb8df61dca0fbc1f503ee19e237cc6f9104d479e297856c815302a422951e58d0a17cc353419d82ea067237ec81d0dfa20f48f1c6830db1478616182dea3bf197436c51dda33600da8edc56d0cfe12943f087bb097d47660f68057042d475e34786d88edf20fc3b751d581d2158a8e9c56b23a31ee441987dea39f19ec35551cd82ae0bba40bc8170cc51d263a487bb90461eea39cc6f90e71472e02d82168efb1f4c3f3877c8f9720fc3e551c98f9620fc40e46f58dea1dc417751c78f6e1f0e41f87c2a38b00c40198598a3871a548e0c15709c546fe3369168895b0a7412443718d8620bc41a86fd0dea1f2c3f987ed0a32167c2d0865d06e2012c2e581e1095946f614d824aa37714f431c83b1089112b625384ad072a005c3c5882b0dc546e636a864f107a20fc40351b78d4e46d62b584a19042208c3f04497892e035c25051b38cfe129425e51b1803a00cc1dd51af865a0cc404c81ed053a092a8d6c06b020a0202043c06b0802021a8d5c6cd0a7207740e18368a3531d44415876686631ae419851a781ae039c0ee408380d6040c04151a58f32468e4028730a3430b1416e519f81ba038c01b519d8d861fb44118834a33707bc0f88678a33311a420d51978d32156a8cac6b50a21464e035810b07fa020a8c8c46d01d5463e09284b8a31b14e4227518b88ca46260e2855ca30f040c0e081dca30b040c8c1c06b01014606081917f80d60fdc041517d823e05328bdc53908a50ffe03583ff010945e631e86d0a2ef01ac1fcc3f9010945d61e584850f2620ac3d75173853219222afcdbd0a2e3702209c09b06f6104a2adc55f01ce156a8b8c1c522df15ec2328560882710bc2318412a2db12d425b867705ba45ae10a820d006d45a62a086d0a2cf1b0c3e59165907e20ba8b1c629080e187a8b0c67b0d5216848afc81f0fd720cc3f5515d8c7a456e29c86d0a2b3149c203851ea2af148c28d51558cf61a0c2f085e722a71aa48a8c6d7229f20748a6c83f1079452e33d86870d554526097818ca28f19cc33485e10bb60a8c11551458cf6450e34486aaa28312c42598036a27b44f489fc62b172544f61088afca27707cc14d8232a273148c2a3913789521462353c67b0d4d) (ReplayFast.packedGroup 6 0x118428b808f029e1b243639397013611ac20b841b083a00d41b5837b08a64e6407e939b01d60a7c730539780c61ae472f8eab01324c2c14f80f7272d4e861428646a73f119c9cec29f0c8d4e6e04787a981ee0f7c3d453998d720a1414580eb04a203fc72a539784a20f7c72681ed052238e49cac0cd007e4dbe38d92b300f5053e07280e7029e191c9b75393a64e399a0a7c0e7029e03949c8c6471d5147de2c1849e829f07140e181c1029e4c9c33286b90cde13cc9a991f71cce3a5c18e8c75271b3ae426e8e12a3ef4d4c8fb80f701de4e3c9c68eaea71f378490e8eb4a71b07149a9938b8a2e3ae29aace931d22375428b9354a713398c6e88e610a2e487472f47218e4203328fbd1f726a63aa29c3ce110a2e38329c2d36d1d2d47de8fb935303863a5a9c1d257266a060c08a8e12a703133c288537f883a105a9bac16d02b547de0a7932726a647dc733535987b601ea8fbd35326de06fc0a7932724ae4d640d8806326da033438c882d0ebe0c749ba823d04a647da9bad35326de0c740df814f264e495c9ac81b100c64db4066871d100a1e1407280df03be4c9c9b69375045547de8fb937d81a64dee07282bca6f3018c066871d100a1e1438d881b0f2e0f6c1b683cd26ef1704118937585ce0d229b9c01f04594dc626e8e0ca6df06fc717536d851e399a9b5c2e704554d669a9846126b14da620d8e5ea6cf4acc3d951f7a3ee039c07286471ce94d9619c9164a6c70a3c18e8013002a060c2058242a3ef039c072864723ed4d861f0928580c64a128fbd20d1d2e053c993920d268606fc0a7932724ae06c40318e67266a071475c91fd019a1c5c38e882b100a1d9c3c2834923ee0954157535f89ba4aba9aecea908ba3aba9adc71701994d5690e8e8ea6874d141458e58a68307944e6530188c23892922c4611d19484e72982911d2d053e0e0814e939b484c10f414f829e039c0729300829f19c4332814f26824d0c19e830b26aa49140e2935b022a0bac14880e701ca036403186b9139a0c749ae8223043a17040ef864b04a2399a9aec1b10eb21f64399815f0a9615440ea8c32a6b73a141b08e72a48b4d049a1814f0ce2199419e830b26a649149acc1c51d714916031829105d603d49a99355011e06fc0d880e501b2273435c9245266a094c1265355837e4c0e07380e52605273635c89cd17f94d0e9aa9342a6af0524269481590662054331534381ce03949a15355829e039494f5229a452482a389c7130eb12ffe0f2831d04a608f24e6c115011e06c435c85530a9215449578bff17f613ec4e6807517ed4d0607280e726814d2e031934aa6a7039c07286468ed74acc3b553518aea3a429a7c06300fd4d3626a85670ab54d2e01f8076a693170432553479cce4c9471f5345851e0a1c73453438c8e3a5a9a0c6471ca54b8e01d803d1b9e4b8c6f251f785ce039406f91f6a67f1704116522780c649b43ec8759043a00440029226a4db018c383873324d9497e92f8222a67b39a41758e00a5d71ae414b92ea8dd3005c06686e90dcd4cee08f82dea6731c7c11e87638fb21d8a91bc6b91c6a395404c9236a66b4cd4717532583da4c9299bc06d039e13b40b25335863a399a3c7c81b0f1d4cce3c3879ca663025435c826904994cbe14c8646a5174a2c066532d8e320332377c31d019a1bbc0be532b8e4a04e2994ce55063a39a2993c09926154c9635c809904ce093a926c1eb24994c8e03180ef264537ae0b68deaa647028403c9321a5661c3a98fc11502b14c7618e823ca637148c25485470a3547c603791f099f7358c2038cfaa633024411e52f58cf64bd298bc6c70d720a0c140829304a14c2e35c930a8eef20cc3bb531580d6013c8f65313861a0c1238ac7870e294c463b187138fb21c4a948c09501fe09cc948530f86ba3872378c6f10f694c360ff82e2a61707cc14d8250a6130a5411546a98d524c1e361881f106620c2982c3df240703349018078a607191c71753018c8e384a355c67b0d551be637c87bea3e30a548f852fd894215b297ac6830d514b6e33892daa3bf21043e6c8330f99063e97a818f1c420d6470f418fa5ea2dd446586b9037e063c0ec8b7f0a92148c2b685490fbe1f9441987e70f9a211c8ef9156a5eb4bf40a786b9165219c4332833d06822c4c97a83049043208c41052fda5fa4be297fc71f01994bf635c8b2925ea0d6497dce21240e381a97ac34125e94be670292f7a40e387a3e4c7c90fce211a355c6ab094e149440f84bf0f7320cc3dc52f5861a2c4a979c2430ec2206c3aa92f1a4f24bbe2e08640a5db1a342a586d8a5d3025c35c92e8a5d707241aa52e9849e093401880e523d14b9e2f59160a40f071c90352e3812e1ae497152e5812e1ae401d803d1baa37b4971c12103460642970c2c106820c8a8ffc0fd23fd4b7e15292dd88ce191a392c725105a1c0296bd2d724194b6e91782de8abf157c6d452d7a43e070c3328671054a1ae41aa835925ae0c1c903925725a62ba457988890c8e1154235846708da4b6c90280f91d623aac28b8e28a5b705e42aa8e2ca5af1ae415281c306aa0d6417e92d725b311b432352d795e6199433784f315e2154474252d588ce03aa969c28705123902938c46d0ac1493e0328e631cba49c40dd924ea5a30dd400b52cfa5860d52966c4611c954b2e35c81cd05ea)) (q (ReplayFast.packedGroup 6 0x45417592ae9d3f0d847424e7d85264cc2011c0231d723a7c0118e7d26d24afc74b536f9d220d5c74052bf836e023c9bf829526de4dfc14a92bea6ff4e241479393257f47f41478063019a1c6c40d87970e2e20ac3d7870b1d5239d495f809b271e3ad412c846326fe45d29c9c14f26b247f403180cd0e36206c3cb871710561ebc75492bf1d694da60118e7d26d2026c074841b06f60dac14291fd036e023c0319393271203329c9c71b10361e5c8fe80631d523a841ed855107954da601193691d2d4d6604d9358a6d3008c73e8e9f036e023c18e9369271303bc07b938ea6d3394c0f2828f013647f403180cd0e2e1c6438d882b105a206c37f87af0ebe1e5c11e93691cea4bcc12c837b1bc210e420c53699d52026c8fe814f257e3ad49acc463021a4da420d52bf80c60f7c04d85510a920f2c242836b083a106274fc0231d3e3a5e9068e969d3f39f474f80e9050a4afc149935926df03d407b9399243a39c29acc0231cfa026c20d837b23fa06dc04780632683033438b882b0dfe4bce0318ea91d4201049ac52bf8046399a74fce7d00464afc9c98e9ea57f026c0a786b901da03d407780f72712094401380eb08c639c49988dda9d3f008c19e92131cfa47f40db808f00c6033438b882b0e163a7a8bac03b01493a7e04d808f029e1ae4733824d04a2094c01a81ed083238fc20e9175007e02946f04e7d8a2e008c757417986c239f20bbc0632415008e0478063004605e40bb809b08d64ea420d8ea71cc60dec74f804107b64afc758921d1bbe03bc9d8828505320a8c7398e5104b2079411e807b25661d8295fc08f00c603dc22c8647050a0a9474981b5267d05de0bc8023011e018c756817708ce4afc142829905460a9414f8e731ca23a4c73180f503ca06d49a0840925e54d0623392cb80c6491295fd2dd02ed49ee07a845d26c105de0bc8ead011e018c75880f708ae05dc074828505460a9414f8e511d26398c0f281b5248905de0bb864682f7115c031837502f538f6031817b87be0f320bbc1791d5a3ac406e8ea706ea0f7c0bd8e9302ee398c71e92cb24b5392690586ed0dc938f61ef81791d5a0dd422b80631c923ab422b80f7011e018c3cb881b0e36033414393b282ef053c35c835505ce3ac407b808f00c64c2c1288e5103be07b471e803f00f61bfc41586e3002e05dc95f417b82f23a9c1ef837501ba115c07b808f00c606d40bd8e63051e033438d881b0f2e39261e686ed8b82190a0bdc0630d724c2c1288e5103da0a449ca8e3c82f305ec2388179053e0a8c14c828501d2036c28b81b7011e4dbc20b921d085e106c1b593412732018c32085c10dda49ec72546ed80c611843768e48a73303d40778dd29c93018c3cb8755079a0f6c93c8e48a68306dc04780632712397472d80ef007611849a0536f853e0a8c14c828501d2018c72f8e6f1c9a03d493d535584ae4592942c0f508c2170c9b0527b83ca19042e08553139905ee0bc82a5050a03a406d851702f63a347478e91082e106c20e836b273505ee0bc82a305320a1407480db0a2e06dc047817b24f6105c20d841d06d60dec9779284a6830f6c99fd36f01994a160db808f267e39c47528e9d01ea11841ed9284a67f06dc047806301ee116c9cd93411c9549ee0318eab1c9a03dc22d81e5248b4bbc4e6417b82f20a7c07081b702f505e696e864702f249ec28b81b7011e053c35c845508d63a8c74793ad1d560d549c380f705ce045426e92af050e491293dc517036e191c04780dd08aa11ac7478eab1cbe03dc9858e4d249249161ae8e6e82f34b740bc47a98d720264128802726a905e69d88179051e4cfc28b81b70046023c03193871d56045407b845b019a1c5c38c871b105620b440d87af0e7e1d7c3cb817d0c8e3aac22d80f701ba038c06b8ea307be49ec922823c82f3145c0db808f02f21ea404d846b0052106a99fd2dd267d4d5636386b90132093412880eb03da4eaa99fc06d00461ea414793b10c8e023c28b8eab01ee06dc031845b019a1c6c40d87970e3220b43af873f0e2e20ac3d7806d029e037406b8ea307be49ec11e924502fa043c00983cb25a313540b2527b80c6077c00a81e5079a4cfc7265245832a1b243638253248a02d405d805908914916755845b1bb2027c2a484848f53145c0db808f02f24ea40bdd3991cb905e6755845b272e3a8a011c17902f6008c968927b1d25008e0ba8179011e018c01187a908e24ed41428299054a0a7c9aa8e59248a39a4077803b04b24a2c0505369805203aa3d4c023011e1b243639369013611ac20b841b083a0dac1bd8453013a4ed414282a526aa1ea474653b5a7624da29d1c25525ad4da601185171d1e0d6473e40238a2e1ae418e93a3004e008c01480e101c609449b452cba5963a1295fceb1011e115c9da8e63051a4afa9daceb108ae023c92493b386ba39ca968c08f0d720c74731809926160a7c9d482511ca23ab40ef81ed052238f401f92d125ba3ac2968c06301ee115c0668719105a1b9c9688ea6a76311ac32353ad9d1e0a949d653af81fa03aa9d6d2cb1cf94e8e28b831d274639749d48ea2a757040414153a98d724e9e04c829f04a200d4235841aa74b17044e653a3863a145c0ba8179011e053c0318461273211c40858467273e397c9c4809b082e03bc01d80eb083a028c142928aa733) (q (ReplayFast.packedGroup 6 0x206c3cb845900464f5471e8719105a1e9c1ef808f0d723abc7299347081a170c18e841f1d76315c1fa8ea0a7ab0dd475753d187960dac1ba93b31d5d1c5638a8e931c8e06dc74b80e908b2008c047806308d63a3c1ba93d127a71bb40bd53d18f2a1e5c416881b0f4e1c6c20680cd08460a346ea8e7d1cb11c5622c8471011e053c03181b50e2a484c23780cd27a613549e8938ca7a71c6c40d87970e3220b439f871710561ebc0da80d701ba0f7c22c8023011e053c03183cb06d6004c20c817f083a065424293c98ace077238ac1b501d2038c06e8459011e053c03186b90e2a13549e480cd051e0a447288e4109ba09446fe803102c94f4607186710cca1e760b4836106051c5623581b501d203741ef8459011e018c35c93d1019a0a3c14893691c820dd473e824d0796373c129879d08461c548ba53d180c61c6438d882d10361cfc3cb935107954f2623580e908b21c6438d882d10361cfc3cb93510dda38f29a8c1b50046023c009837503060c749b44241a58e3a5a011c24100463a5a952c0cd24c2056a011d2a5258e008c1208e8c8047090474b93c90046053c952856104824b1c9a853cf819a1c5c38d882b10361bfc3cb83cb279b001c03d53cba2e23a429e4d2a504824f249d68e96a793008c0a792a50aca13541208e9727870f7c22c80630c8e0a14152829f1cb2391c0f293c307960dac1ba93b31d1d4f0e3cd87d90eb24bbc10f53bd85fa0d529b7d17126dd4ece04d841aa71347ec0755341a65e3a5a952c24100464a062368e968ebb00ec1ba842301461c3c386881b105a1e5c3d893408483008c0a7824124111c0e037829501d512366ed8e7d1cc10dc67338e7d1bc1090612080f7269a008a120c02325020a3c18e824108d24a941b893ad1d510dc604d802308d2106c1bd8e991b36053c2b0856706d6105c20e84050a8a023c7258ea9265e39b49c481e50082018c1f2807b0dfe1c04381882b105a206c3a8875d0f1a1ecc10f8243047a0e541cb848d0b1a18ac12b85250bd20dc2952d2a500460904234928108b24ecc9d68e9d813611a420d837b06d600cc014814f0ac215d4147808f029e018c7278e9d03ca01041ed807b0dfe20ac3718751002e482c08a82e702c6383a9d9d3b300454a96011814f048211a42b085670aca135404d841b06f60dac20b841d25020a3c0da808f00c6033438b871b1056206c38587af0f2e4ef474c80412786392c9e28e6d278e4a9412c80a4a78f0f9424253c58136106c1bd8029082e1b1c14a935901d603fc8bd53c38482026c011846908360dec0a78561082e10741b5856509aa4a04147808f036a018c066871710561ebc38d881b0f2e4ef49e0d2bf09da38229dec06326820f2c1ed85751d3909060118241276e3a8c0118241276e115c9c453b7829e11542b0845d08b24eda120c24100464eec75493ad27794efe14a8646a77b008c9dd9281051e023c0da8e4b03ca4b2c75453a580c64e9295fc1b5011e4afa9ddc46d1d514ee61ef93b78aea3aaa153c0d701d20af2120c023054e0904757937388da4eb2120d281051e023c0da8063019a1c6c40d87970e3220b43af873f0046053c9b1824101d20a8c2b2856109aa0f2c1ef938e854f4dcc940828f011e06d403180cd0e36206c3aa8719105a1d7c18e80230a8a0a9c72681e5048608f493c862b0b1a186c2e387fd8ffa20cc9dac8410da90a9e940828f011e06d403180cd0e36206c3cb8719105a1d7c39f871710561ebc18e8235067a008c0a79363276e4d349da8565054e135497783d2a6e7008c9dc829504824b64757424180de4a04147808f036a018c066871b10361e5c38c882d0ebe1cfc38b882b0f5e0c74011814f0d724d8c9da83df02f64d041e585c1083a101c21184d526e6244c120856504a6035c23680b91bc14ee601193b926623aba9dcd281051e023c0da8063019a1c6c40d87970e3220b43af873f0e2e20ac3d7831d0046053c9b193b7269a4ed42b08299271d4ede0a7806307be4d041e5840709aa090c2b281e508da394a9dac14f00c64d342b2856109aa0f4c2e0864b271f15d475a534d88ca11b475a534180c60f7c1e5934d09094a060da8023011e1ae4940809b08d2105c20d841d006a0dec9a0937f2752093c1298ea908b23a849c792f300824c84052537f9cba11648b88e60a68311a404d841b06f60cf4031937f26164ea49099340a6ff11a404d841b06d6018c72e937f0f2e206c38d80cd050a4ec49b6537f829e018c2b2856109aa0f2c1ef937ea71345c4752528180464e24757928108ae4ece8b88eb4a503399c04c930b067a484c0da808f00c6033438b871b1056206c37f87971d5245be0a7837525020f7c8b78eb4a50302640a780630d720f2c03d84d5007600fc2b28de11c7e03a494053478e36206c3aa8e6701324c2c729833d2426053c03186b9268e0a4c0f08251043a009c01882e705d6058c709538988da4e249d6c2a30c8d4e26998939727364e229d5c2eb244d4e6e9cd8ea31cba115c9cf8ea4a737117422c8e5f273e3aaa9cbc28b0522390a9c4c46d036a023c03180cd0e36206c3cb8755271239749c9829f26914e4e03186b91c96397404c829f04a2077c10f5389829e11b42b284d50ac2018c9b4837507a60f2c2e083df0c960a7c9bfc5751cc14da672f939f272d4cc6236932ea57f) (ReplayFast.packedGroup 6 0x18c33286b90cde1e141aa82e705e60bf42798e490f260a1c91b8d39047631d23c9c3df011e018c066871b10361e5c39793d91d0a1e4c9b852379ce613747004e499cc6397c6ff8375249e137439a933307951e1623580e90332023c031937908d605dc99380e90332023c0318e591caa0a2c9b7417782ee38f40bb8e490f0a08d48b7c3df011e018c0668719105a1cfc38b882b0dfe008c0b9807b00063a5c99a81829c93483490947858d8e066407480dd0d7211c40bb8e67049a09440f68283006a023c03180cd0e2e1c6c415881b0dfe1e5c3c2846f22de3aba3c2c41908724bca0bbc0e907be06640a780630d7211b40bb80c7036e39dc7288e7306aa0b9c3c28e491cc51e1607480dd0d72094412681df04a646a20bbc46d01d20664047814f00c61ae49b2835505ce05dc7288e730512033495e927282ef06643c2823502ee4b4c1468e4282ef1e140a780e90d724d941aa82e708d6023c03180cd0e36206c3aa879302ee39323c9c08f00c6033438d881b0f2e4f4a3c2c6b901d24d9423580dd07be066404780630f0a094401881ed24e648dc1448e4d1c6200fc03d86ff10561e4c9e9523781d2038c0cc814f00c639bc91b8375007e01ec37f882b0f260f2c26a84dd02ca3802939c0e901ba1ae41ef8785049a094c03180cd0e36206c3aa9205029e03a435c835505ce03749398e428f0b395472082890f094e3e18e8b20a6cb11ac07480dd07be066404780630d724e3c9b2825103da4e447238e691c6e0a249ca53918332023c031939726dd4e3e23580e90332023c0319379a68a4dbe9eb80cca6cb03a40cc808f1caa3964720828b0f0b1bb49e64199829e066414a878508aa36749b2864723fa4e3c75353659b3a115414a845d08c24d949ac932f26b94d967588eab278a15826cec45508b2115c6eb8561278a3a8a3c2c7851b3a06d41ae936f1ced36766ce878503320a549c88ea9268f119c7524d9d86ba3672750c0cd27761c626cec199052a36743238e97011e018c0cc9327052a1e146ce8647270a03340378023029e1ae49a3831d122203ac0868eb49b3b36743c28d9f269a3ae26cfc46d08ce3ac26cec78503324c9c01180631b3a4e1474b808f00c6033438c882d0f4e1d7c39f878503320a5403780230d724d1c18e8c8126f2060c0c086d31d42004c008811d0236367c75a8413047a3abc19c862b0c324f542064d9d811e1ae423584671d563a446ce8e6106ea0a3c18e80cd19021c6430b86190da620b439f875f0f4e060c9b281808f0b4efc74b878503320a54993806f004605cc0a786b9021203ac99a8910a77f1e149df81988f0b0d743c253d98796004c1ba815f1c194dde6ae854b1a71395e0da8e8c8f0b395c7548e570f0a38f60da8e968f0b395c74b8199264e395c9c2808f00c6033438e88050f0a1c6c40d87970e3220b439f829500de008c9a3831d0306004c9bb8e3c9caf06649938023011e018c35c846d08d639dc72b8e8d1b3639747538ea3063a0a3c64080cd0c2e18643698719105a1cfc3af87a70302060c9b19365881a14d4008811d02364d9411e4e77836a06dc7494e57811e018c9ec80cd06c2395c1478e769caf066499383611cad4f662358199052a4f5e37693418e36206c3cb8719105a1cfc0bd8e3d26a23a3a0ccc35d0331497e92f80cc8e2b0a34905419983321c549a053d58a6a459238ac71503323a442338e9683331c540cc845527aa4cbc9eb538f88aa053c9c753d788aa2ffa9ead3d523fa3ae29eac455265d06660cc8715269a4cbc5ff538f8ac215d47524bff829e4e3c2b0419997fe4cbc72981b5011e018c5ff932f242606640664c7f821a4f020ccd2130cda19942f28ea90e3220b43af873f036a008c04786b91d72367c9a3831d03ca32040c08183047a31fc3698113023a046c12983390c5617148b28df9033247fc6f04bff8e2a2ffc9098e53036a023c03180cd0e3220b43d3875f0e7e008c35c8eb91b3e3ad49a384631d5e0c740f29363190206040c1823d2503103430b86190da614d408e811b26c92ffe07480e3036a1c54047814f00c619c4332846b08ce3aac7588e4f1d4a0dd414880cd0e36206c3cb86ed24ee0f4c707879d89aa1e7238acbff0e2a4a049a053d18f2a4eee41687a697ff2ffc22a845927a92ffe38a8bff265e484c9dd53c181320a4c07553bb829e159426a932f011e06d403180cd0e36206c3cb93832782392a20bc09b082d4e0e03183df27a12ffe38a846d2426394c5ff83df27752ffe04781b500c6033438c882d0f4e1d7c38b882b0dfe11b423480e300464f5c7518bff270610329ebc08f036a018c066871b10361e5c38c882d0e7e008c0a793d7063a060c0878013022a0f2c9688e12a7af023c0da8063268e03326ebc45b1d4d1c566eb871527ab4cbc75453cd80c6033438b882b0dfe01ec00289cc9d3304240ee4dd78e2a3a3438a802300c63aa40da845501d2037404786b908d63a8c7258291019a1c5c38c882b105a1c2c39f875f0f4e2ffc206800726c6397473e824d1bae094c0524bff8522035c06e808f083a107c2118e991bae39f402c8e5d17fe02e29c1c06327991c5638a932f1d2e1c54997921307be1164011808f02e6053c03181b5019a1c6438d882d10361cfc3cb93d109aa04249ea809b083600a401980eb052605949c153d58e36)))) (q (q (ReplayFast.packedGroup 6 0x1fe03180930de605ea011c14f00fe03b407a80f7004606649cc8e71012a39d41b8c2a508ce0d649c4419986ba008e0cc8e970d72008c9c7807f01ea066473a807f01de0dc40ccc19908ce4cbc03f80f5029e1ae401180f70e3e4e3c7344793a4761e520ccc07f01ee03bc07a80230d7239c4748938f091905de1b08e8080ff01fc906807f02ee1154963407f82ee1ea40bb807f05464b1203fc07f1d1a1e4c18e86b900462c8203fc911121e1e4c0bb8455029e118403f92c11d2501fe0bb846108ba01fc0cc8023063a366c74e93b69b3708d436386b91d5a487413f8ddf17ff09645d049118f2601fc7488ea502ee11549d6807f08ba11847558e9d1d61243e0bb8455275a066473487931cda05dc03f819908ba11847378e9d1ce51e4e0bb87930f5347f4907807f1d691e4e0bb87851cba11849bf8e628f0b11549ce471f9ce2395414f87a882ef05dc38f920c87e7398414e83f28e3f05dc152807f029e1ae41aa890f0f0a0a1c38f92dd05ce023c72782fd275a383c9a38d9f022a06cc9af471f921e1e14143814f02ee1ae4152835505ce01fc047806324161d643ec871f019a06dc6cf86468f0b243c03f8177054a4b7c1f9c14f0d720d5417380631cc20264985921f04a2393c12981df051246a20bbc3f31d2e1e4c1f9807f1c62023c031890f033205dc9939343019a1c64416875f0e7e008c35c831d1222060c0c080110226065411e825304b2095475a8df91bc238fc02d87848f2705dc9938e6707e701fc718808f00c6243c0cc8177264e4d0c0668719105a1d7c39f82a307e61e4c74884670c9617042e98e8d26c23a523c9c2a300fe008c04786b9063a24440c181810022044c0ca823d04a6096412a92dd1bea376c71d93ad00b6035c05a43f385464c9c73084670c9617042e98e5d26c239920bbc3f302ee3aa23b3c099019a1c5c41587670d7227340ef824f04a60aba1f9c07f1c62023c03181772426033438c882d0ebe1cfc38b882b0dfe243c75a83f30f26008c04786b91222060c0c080110226065411e8df925e6094c12c805d1bc21e1608080b487e705dc729819900fe05dc75a8e312426053c3c28e670f520354011807f1d6a023c03180cd0e3220b43d3871710561bfc4878bff25e63ae420992851d5e3aec1ba83f31bad1e1603f81771c62484c48786b901ba03a47338785049905de03f8e310332023c6cd93471c924d1472b8dcf02ee391a6e7c08f00c6033438c882d0ebe1cfc03f9347121e008c35c831d1222060c0c08011032a08f4129825904aa4b2c6e74e5780fe38c404781991c924d146cd934702ee393a724c07f1c62366c9a3939d1cb938c60da93cb1ced366e6cd8e4903324d144878023011e018c35c80cd0e3220b439f875f1cae391c18e8911030606040088195047a094c12c82551b9f373c9498e309caf1c6c40d875508ce018c9784e4980fe008c35c938f1d21366e011808f00c6366c233939f274239640da80cd1c921c641ea83db105a396c39f87a708264d44323936901aa375e206841d0935366e487807f0d72393c7308e910522026414f824d036a1e161298784921f066473a890f067a01fc0cc8e7108ce0902487c1991cea066403f8e7108ce4eb40cc8e69036a023c0319397019a1c64416873f1cda066473481b500fe39c4011808f273e3954994890f030606041ed810f022606547358de900ba133c0a6407f80fe115422c8ea9258e116422b8ea91bae008c35c8e8d1d464ea49c7937e84770c741758bfc80ff08ec03f8ea88f0b023c210c063240908ee03f814f0d7208ec152835508420bcc73d4421833239b4963814f0d720a941aa82e7011e018c2368e4b1d4e0a240db9249019a4af472e423b80fe0664011808f00c61ae411d8785264e4eb49a1846d08d639dc6cd8ea31d4e3a3472e80cd063a1c64640882d0c2e1864369873f0ebe1e9c9b18183081a004408e811b08424d5411e478580fe395c03f823b0f0a023c7428e47273a0a240bb8e589d0b023c031807f04760a2c0668719105a1cfc3c280230c823a1418e818300224e947254e8580fe1e1432085c1011e018c066871b10361d549c94785811e018c074846d1cee392c7468291019a1c6c40d87550dda392c0319279272508ee0cc8e6c82ef0794965407f80fe483403f8e3d00fe3a5c03f8177264e4e140478063019a1c64416873f0e2e20ac37f83df1cce0c743c2417780fe05dc0478063242608ec71e80cc8477484c1ef814f0e2e1c6c415881b0dfe1e5c3aa938309aa15949c6806d09aa053c0318e53271a01ec002821d05ce05a203fc177258e05dc9d6814f00fe06d473b856509aa4f0a03fc17707be0664047814f00c608ec9a280cd0e2e1c6438d882b105a206c37f873f0f2e1d543c2831d1c8e4f34905807b00fe170417380070c960f2c07084d502ae05a4703490f811e018c0cc9345019a1c6c40d87970e3220b439f82350046053c35c9329121e060c0878013022a0f2c9688e008477066411d8e85272e0a247234e8582ee0f7c0478063019a39249d4829f26924d02724c08f1c824bbc9e6423b833239a472a93a9053e4e420bbc23b1c7a05dc993823b241a4e148b74793863a3a5a3c2c023011e018c0c1800300f508ee0bb80e9029e1ae4236823b1cee4ef492d423b88d611b40bb932701d20f7c0cc8023029e) (q (ReplayFast.packedGroup 6 0x37bc6ff448d8a2a144c8b2419980e24eb40388199240e378c1a18d9d0d72025c0a7819302424e5c323829f091a39267268e0f9c1a37c46f7c2eb02da489a6f1c023029e48243794d9d829e49049cc448d86ea117404993970d72025c0a781930242043c9038063019a1c5c38c871b105620b440d86ff0dce1cbc3aa848d1b3a375e6fe8de5255a4dd26cec6b9012e053c0c98121021e481c03181e5002e00f46f182eb2415123635c8097029e064c09092071bce37fc6eb8e40833301c40118e27275a0d0c0118e1d029e48240118e170c8e0a7c70d81e508ba024c14580f500c61bcc92240718686008c0a780630d72037407180e908aa119c236848d0de6367490381930062043c09082511bea01c47518e091bde024c0b680cd0e2e1c6c415881b0dfe1cbc950815926d6392a038c3430d7203a406e814f1b3a064c01882511bea0484903802308da1bcc23380e300e208b42e085d3033137d69a293431ca906667248eb31cc23aac738809124f501c635c80e901ba053c1a18d9d032600c41288121021e481c011846d0de6119c246845500c64e5c0388091019a1c5c41586ff1bb606647268e0d1bae37c26edc48d1c9e383c6fa8dd782da4a820ccc45506864e5c011846d0de6119c24680e903313676011846d0de6119c246845501d238747138e291c4a0a2c0cc434386863a5c1a1814f1bae376c14a8d9d0815376e6ed83432426375c0a786b91cae025c90381931b3a043c09082930f2f018c7098e671ca606e4175879724521cc2732c0230de61ae404b814f03260484087920700c6399c75c8797012247f439888050e3a39940664ddb9bae053c90483431bae008c0a78ddb0136106c01991e91c5d376e1a192131bae053c9ae840b1b3a0a4c73380910d72025c0a78193021e481c01186f31c264e3472982eb1cca4aba6cec6b91b39375e6ed80e30686102c90386b901ba053c0c980310ce219946eb4e6b81224aba6edcddb269a0d0c6ed80e9029e39ac9ac8eb49cd7008c3798343242603a406e814f0d72102c90381930062043c0908251121e39960778702921f1154031890f00e3115407480dd00c601c43d48e411bfe024c17580cd24c24ae272bc0231c4939261ef80f708aa03a406e806300fe1ea47068df1012200f40b692029bb719c433283430816481c6cf80e30d7203740a781930062375e98483610609367e35c80e901ba053c0c9803104a2048408792071b3e373e0dc8e129b3f4db407b845500c6399c487c091019a1c6c40d872f0f2f394c0318e131bf21c7e17592b68e0749046f0440b804638ba1a1c023029e1ae414c8911091a0d0c7108e91012e064c012879700464bec71086b9012e053c0c981211bda05b4972806308aa11ac2368e8f1d263a341ba8dce86870a64323840b12221234011814f0cca1ae433780dd08aa11ac23686f30e3e1c0c7148d9f1d56481c0c980931c1e13cc08784dd18ea0d0c6eb471f804611b4379845501c60374488848d0532053c03186b90e3e3894048828f240e064c0668e09021e048438d8def103605b43978159121e0bac7254703804611b4379846b08aa03742058911091a0a640a786650d7219bc38187a91c4e3ab4048828f240e064c70684f3021e137463a8dd786824aba381c703264e008c23686f308aa038c06e8911091a0a640a780630d72375c90381930062043c090822d0b8205ec03f8799051e20147318dff1bce1cc426e93749baf1c0c993802308da1bcc22a8911091a0a6470d828f03311c0e011846d0de611ac22a80dd1222123414c814f0d72375c72687a91c4e3ab414880910e05375e011846d0de6115406e8299029e1ae46eb8193006209446ed828f1c770a447204ddb9222123414c81989baf008c23686f308aa244424682991c2e0a440cc440b9222123414c8023029e1ae42058e211d22025c0c980250f2e008c97d8e210d72025c0a78193024237b40b692e5031e018c22a846b08da3a3c7498dd71d19367604b8193004a1e5e08480ea88170a64488848d0816191a246c023029e03bc07b8ddb248238a2205c02308da1bcc235845501c60374246828f0122244414c814f00c61ae4066871b10361cbc205890f0f2e38a46cf92070326383c087812109ba4dd46fa490f8046053c03186b91c4a481c0c98e090062043c0908def02da056417393088f2f008c0a780630d7206647138ead240e064c706810f024213749ba8df088171234048828f004611b4379845500c6033438c882d0dce11ac06e89110532102c48787971d55102e0488023031e053c03186b91c4a392c751819303ca102c0878121002e00f46f7490f804611b4379846b08aa03740a786b90332389c7568e4d0e07481c0c98e0d021e0bac9af448d92220a64011814f091a243c9938e611c36367404b8e3102121c0a718c0231c36481c6ff86b9012e053c0c981211bce05b401e818f00c611ac23687a91cc61c7c6ebc40b1b9f0f7c26e80790796366e91a86fe9223119c997490fa65e123414c802301ba11ac236890f0e3e1ea437982910f2d123607780f709191e5e04984550532008c03180cd0e36206c3cb81991c52367c376920724ee383a38fc023029e1ae4712871f1cb9243e011814f0d72385c38f8e408f53008c0a786b91c4e397c38fd27503251bce0dc81bd1c22481c71641998dda) (ReplayFast.packedGroup 6 0x108c11b8dd480e3115423683430f4e1d7c39f85170212244435c831d26c605dc0388c810306060420682530c561b4c30c811d0236065429a833908464a246cb916486871e9c3af873f0a2e008c6d68db51b2a079418e9363048601c40c192810301090623f83ca83330664733408b80a6022a0ccc06d265e397c4888e6108ae390403380231b5e053c92b846d033203340798dd1046f013495841999cbe39741ba8e1b1cc6145c22b80231b5e495c38c882d0f4e103420f84231cb6374402992b0829f053c147828d1c8d053e71d8e5880e308f400881e50306393428b8e50804701c4011814f0d720a841aa82f325b601c438f8023804601c49068071054a4ec2011c0230e0601c2061c8050e51008e1a18199017e031c0388023029e018c35c8e171c3a030c04c921f053a0944129835503be492a061c0231c4e0664038814f0d72102c70d82a506aa0b9c06187590c8e190c3ec84670b821e6c714817b1c4906660388237033214549064199846e026c0a786b90332064c019841b01d210820ccc237068601c40118e171c3a0a240cc920c846f01c411b871706ba367211bc0710482053c35c82a106aa0bf4993806f0e36032c3958097246648bc0ca8731241a49040eb80eb06e21cbc11b82871bce0fcc718816d136108de0608023031e37a472a8dd31cda39c401e816d046e0f7c991472f9c020a1c6ff472b80e2008c70d8287261d1c6e0388241029e1ae4150806f00c61cac04b9233032648bc08781d701d6115438d80cd0122024c3d4471b80e2053c35c82a106aa0bcc17380630e36206c39787331bd60562399c071029e1ae4150835505e6008c97c473186ba01c2395c07104821c7e0a786b905420d5417980231c3d090603886710cca090438b92071b3a4bac1ab83068e2f03d40388023261d09060388241050a1c5c903929e8e2f01c40118e1705124c3a120c07104821c0e21082a524191086903929f00e109061a18071067a008c70e8e170842115412044218046389c0498071029e018c35c80cd24921c6c2058e1b10360a943aa929b06a90d0e0388023029e19c433286b9052e0d541ab92f7060d01c6011814f0d7201c47108097032600cc1a18e8f083611ac74b4343804601c497d8e210d72025c0a78193024237b40b6810f004a00c41a18d9d0126108472393271bea3a5c15187030a2606ec9b98e928a27018c28980cc8e071174746451380c61c6c40d872f26d60562210c093004601c497d8e210d72025c0a78193024237b40b69233032a0d0c6ce92e525421c04416870d084206ec74993cb2482375421180a288430d0c0388e6900464bec71086b9012e053c0c981211bda05b46ce92a10dfe20ac39587170512024c0878063019a056c22a845f09aa159474940718686008c0388421264e37d428a85131d52026c0a786b90e06102c0c98d9d0066048420d845508c6018c7338e131bf23ad4048803d02da4c12381c023240e38ba28ac46b2759144e37984691bc510861a18071272e066404d814f0d7210840c980330836367c2318eb488434e5c20581998046053c031846b27524ecc019837b23d2388c70e8e251c2e386c02083db01ea01ec37f882b0ea24bc2038c0710816481c6e781991d4601c4210932708161ae404b814f032604841a18d9d240e4db403180930a26145406645139c261c5c41586ff00c637e401e87028843066472b9207084206e47044421868601c40cc92131cae1ae404b814f032604846ce92071c9201c490983430332395c28984210a2b117c22b920f1d69108697480930d72025c0a781930242043c6ce920700c6033438d881b0e5e108428a470382da01da210c093084114560318e011bd21c7c72145138d72025c0a781930242043c9038796833301c41a18199264e102c9038d9d1b9e102c35c8097029e064c090920726da4d7403185130a2a397c7068df1012200f40b680cd0e2e20ac37f807907be4ee49a685608a2b053c9048093029e48cc0ca934d0eba1c0a289c40b0d72025c0a781930242043c903935d00c6144c04980cd0e36206c3978e13271a4dd46fc451380c6397c7068df11d5a02440b684dd254906660388023081606643798de31b3e4d320ccc34300e2484c20586b9012e053c0c98121021e00c49038d9d0332482403892130686102c04b92071b3a1ae40a781930062043c090819926ba018c39880cd0e36206c3978dd700e20d0c909840b240e1cc435c8097029e064c0878d9d26ba144c28a92e90843094c210473181263aba28ace6f267a380491b8093255d144e732840a83331ae40748251121d01c603893ad00e2378c1a180710332395c04b9207029e367435c81930242191c14f810f272e018c28a856509aa144c7208dfd1bca3934048816d02b61cac398882b100a1bfc38e8ddb0199144e038864100e2053c28a856509aa0d0c0cc8e57012e481c6ce86b903260484323829f021e4e5c03185c10a2649e404881e50eb24e943ec87070e66376c70682eb02bd376e22b91711bb514561a180710332395c04b9207029e367435c81930242191c14f939700c6145472092e31bfa3794728809102da4b349284515868601c40cc8e57012e481c0a78d9d0d72064c0908647053e4e5c28986411c1e079404880630b824e9493c845f0eb238446fb87d905d605b493645139bce))) (q (ReplayFast.packedGroup 6 0x36846d2828b00ca06e4021824101421c34416871907e603346df845f22e23702120c02304a609649748dae823701c40df9233033e19c41b082de8103008c6d9407180e2046c7138e2500d211741208e1d1c42387c0118da902064c9c70d828f24ae01bc0cc80811c2a007401c804d00a6095428a8dcb1c4637ec07884250372053a08dc48d00e2046c73480231b6a040c9938e591d1e01bc36486c70332020471b827d009e013492c805304aa37b46ea840b1d15046e0118db502064c9c03786c702351236246810300e201bc33881990102013c171451580de070417b8162891b123418e80710d720474590802326e6157a246c071264e090403780231b5e040c72f8e550d921b1c0cc808104fa013c026925900a6379c6e88dcd1cb6102e2288197084a2962120c071264e01bc3638109047a046e120811b0813042414a82bc86e30704075424180de01448f6423d80460d846d9423783d6085a08dd219050101c608d8071048238ba038c11b1c4e024c0388e211c2e4e5c71086f31c3a019c7169301004636a403581991c2a145411b8dca823701c408d8e8f1d2e08f4120c1c506e108f67498517004636d40cc82411cd238dc3638e5904fa0954579423b853e192a08dc11b1d5e01c408d823b272e06d40479171038a008c6e28e751ca63ad4081819908ae03e471f848d0812378412982552512399c0ec823d0ac10906081806b01321ae40cc840b010108ee08d8071272e06d40478023047636f47268e6f1d5a01ac0cc806723fa38e428a82371bb108ee038811b048208ea28ac26301e24812120c241272e06d404780231b8a3ae4035819923fa123411b8de0891b38fc07882630811090604c80230d7236c408181990482102e00f804d262e093a120c023230636c211dc11b04760d0c08e423b80e2090408d823b1ccd09060118db11caa12341204409a48e394a11ec06701321ae4074934d049a094c900411b847a046c14f92c2847b1b1c038811b01320a7c35c824d04a207b414180fd004e007c9cb81b5011e1e14075846724fa08f4958829f004636b492a86ed0ecd08f601192b11b61046e9a98071272e06d40478023023636f47268e5f00ce079418e83431cbe39bc36386b904fe376412c80f1174208f43af882d0e3203342a98ead22e23aac22c8ea2823701c408d91710816123411d834322e2008c2af831d0d722c8211dc31d00e24e5c0da808f0d8e1ae413f8515047609640788ba111ba2ea428b84091ca203340f293388a2b008c35c855f17fe3682246c31d22e2008c36386b91b6239cc28b819904fa38d45d0825d1ba6108602691928817008c6d7810b0816106e2c181dc881749648c243f98e3a033208dc07102360dc412043f388ae4aaa1b8c46d241109061208343809a01ac95842418d921b1c35c827f089e090418e823b068639c475882590a2e2e8211dc6c704fe1ae46e98ddf0a2e08ec5d043438d72108c5ce8c6104b2145c73942418d8e09fc72a8dd11cc6398428b8423176a08ee6e6819980a2461208dd397036a023c0118dad1b7e36bc6d8806701f2115c18e81e5019a1c64416873f0ebe08f4129825904aa36846d5809500ae47fc07e8da5016a044c0ca817c80e301c408d930282ef01448d6411b80e2039c9978e9700e2039c9978eaf00e2071408d807101ce4cbc06980e501be036435c8177023a399c0cc825082370704038c6b900e202641498251004e046c08e81050331060623280ea82371ae4038809905260944011818101ae046c11d8da8823701c40c080d70d72026414982510046046c11d8db483030a4c323411b811e046c488807101320a4c35c824d04a639f4992823524fa4e6c0c0932f01ae1ae404c8293047609420c0c023030236f211dc0270333007c0404181804636b46df8dab1b420a44022842301e6053e94580a480e301c408d8e3d1c5d046e08d8e2126621bca08dd3311ced01c608d8e9702363abc0a7811b1c5e19c43328071061605dc08e819908ca06020ccc10500d615842b284fb0111060618e811d0d7206640c08bfc833306641b08e4483330bac709418181ae038c332866d0bca1b2436386b9180a300c2038e531d522fe42e1844f08923aec02683f882ef0c743388665061619bc279938b0301053e733811b8ce21994038830b023638847138e1b1c2e37ec175818f0c32185c6cc86650d7219bc9988e2509e638b426e8bfb184a1b4c18b831b0919046e038811b0ce21994185866f266213cc0a781771d1e3a347498e0709ba145c5b041778cde199499884f312221ae418e8181270e05dc7268ea31d5a0bac26e8bfa83031ae45fe8c7506c2278c0bcc1571c0905de36486c70d724e1c28b8e5105d630142038bf9089e11240269180829f19c4332830b00461ae46d68da71b6a157c11d411b8ce219941858e591cbe39046ff82eb1bfe199433793311cba13cc73184dd0a2e3092038c071023a01b43388665023504760118dc480e34cbc03680230ce219940388da902370d841818e3302c501c623681791d3e49f422a819900da053c92b851700e220b438c87950faa033408d811d09aa155c2b3918724b247b208ec06d1c66059208dc51724fa1154488806d004619c43328dbf1b760dd408d879d0aad046e2a5824080e3145c2368455122201b43d3834300e23a447468375081a) (q (ReplayFast.packedGroup 6 0x394e162832a9ca307b41254e4f812602447234e4d90421ffa725d31b0f9e392641091ce9c8f162c310432785820d041934e43894e147a720c0670f364a0c90d9287001a087a71fc095275d198e2e587f30cc538f602c80b69c7738f40d98e3a9c7b38f47fe81bb20b138f60dc81b5037a400271dc1b7036a40aa71cd29d0f2938de07b80ef01ea3e7a71ac37507c238ce1e68d9b00f506060e2810b030138c603284dd104646940af4e29808203d41f3807a9c4b013405b4e23824e1c7a710c63d08a1387e06b80d50c8d387609682c50315385e082805322ed38560dc82eb02b1384e09081bf033e062a708c217058e0b7a707c0f3008e10a40524e0d80a210040424e098b021b42703c3fd01113806700845b08c2446a700d12b08b244722ccc5990cf137fe1b0810923fe069c02a827704e602dc6ea853d1be937f604a81ae9bf714fc36841ada3fe015413b81ac9bf34ccc1e546ef81220a3c37741ad835a37d26fbc37d077537d61b386d09be31fec3e7851886c70d8c3684def894e14626f6d2250439372e6e582209bd70b0c16e4de980da07340754de780760f9421480791bcb4c840514de38036460a6f0c29905790dc603683708ec31d8493187189bbf042424d4ddb8a7a1b426ecc31d036a05f26ebc34f01d537360e88dcc9bab053409182dc9ba70db41e54dd189aa05923a8c1cd00da1d426e7c37d077d36be2368dae9b9b0a948c84dcba4fe0f4209dd223027537162d486789b8710a40514dc1877e18e48c64dbf8b6636f635a8610888309e436841ad820206b422080b69b771dd440c4db78b82183a6dac035077936ce8cd82169b6313740af4daf854a19226d6c2c5066136ae959807a9b3b36740b14da980a2460a6d3c36d079936960e687329b4318b43f34d9f8f5e12126cec12905bd36661d38639237e16da6cbc5b3077d0dfe959934e86fb0dfc1be86789b2b015c13c8447017131d60db87a498c3013c8c14c2590621f942b5483b851203c4022826310753016085849886130c240b24c03a57608724e6c6b50c1d1cae02a81a70e550c26350830286030c043358308907f088c93f83cc8a2701bc28940098126002241dc08d24d5053e046814e9073019c4e6483780ce497a41ac09324f520ce144928480ff117403f46e580d21b92417c091263920b607b93c690570a4495f482388be49da40dc08d2645205e2a091aa901f1ae48d74805811a45d22afc0230abd01ee031807a80ef018c03b407d80c601f203cc06300f1168e33e85a282fb023c0be421d80ce0872052c08d014908fe048823e82ff023c0bf4183811e060a1e7c069079d0f3603483cc8143023405043cb80d20f2a1e9c06907a50f4603483d08443019c110422580ce089210fc067043d088e033822282bf01940af415b80ca056a0aec06502b905660328158881b024c20640a3811a028a260c67f0981131633f84c4898719fc26144bf8cfe12fa121c0910485103e049840e897b19fc25e45a58cfa16922cfc67d0b3d168633e85a0900301b493447fb9046205a3fac8230fe91f1e41187c68ee3208c3b8473790461cda3f6c8230fd91f9e419882e8ecb20cc3b240179036005a3a6c81b0e991c9e40d87268f4b20ac9ad46e390561b8a3c4c82b0f491dfe3c4877e8e771e2439d47e58fce1f923e9c7e70fa51efe3f387be8f471f9c3d147f7901e20023f9c80f0fed1eb640787ac8f43203c3d047ef901e1fba375c83f0dd51f6e41f87fa8fb320fc3f947878f0e1f6a3dac7870f691e463c3879086771f6419d47f98fb21fe23a7c7d90e9d1f5e40287d68dcf20b4373478d905a1e323a5c82d0e951b0e41d86c2906320e4361482f90621b0a40cc82f0d85204e41b86c28f0320d436146639032198a375c8130cc50cee3c0833a802f1bac00b46e78dce005a371c6e3002d1c56033871497ff0454032924297fb01bc9844bfb813246f2256c099095902f604a80bc8173025405c422b80de08aa20ac09b0829106604d8418846701bc119422f80de08ba116c06f045908c6037823084a30264128424981320922125c0990495093604c824c849f0264127432d8d720cb20b1c06d02c505a6036816882d701b40b5408980d6022205bc095016d02d604a80b48177025405d416780da059a0b2c06d02c90216035808486671ae4199432f8d720cba195c6b906552fe604b9148831b025c0c6418b812e062a0c8c09703210ffe08383fe973b014c8c049e380de44ea488c0231b81243e0118dbe8fab008c6de47ab804636ea3d4c0231b6d1e9e0118db08f3b008c6d74797804636b23c2c0231b551e0e0118da68ecf008c6d2475f804636823aec0231b511d660118db48eab008c6e14751854a4b5239fc6390da11cf60e0873380da48b2398c0f525411cbe1b286d10c72085a395c0fd012a02dc05a871b03b91ca6370915a8e3f01b40e081628e3b18f413e471b8dc2457238cc1b500ce0bac98f47178af6462a386c57f0e07161436846f3838a15e40ee46ed8216126a369c6cd06d114563aa881b0f0512360dc92268817152c5e44193848201c40c991fb020a19c493482de87e71e1c3d542418102064e1ab8070823720ac39e40cd811a03c41318045014101c608d8071012e008c35c81bf0326009400e91ed1b7a36d404981bf2466067c0ca9241240e008c6d88da7256a) (ReplayFast.packedGroup 6 0x184c30a887f04be21e447d81750132025c82482391205097e93188b710ea184c30a887f11e223dc433825f1d4e257212fc67b01b6025404c802d012e14a40ba82c1066a41247c68ffb04be1b0c3bf832305d608ac82348678c261854931887510fe23dc16083350cf6025404b862310ce14a40ba86c31b763e347fd877f04b20c8c82682eb0812411a433d26310ea1854478801b12ba219c27a85010b062544491808302ae250e80f8ef507be4082478c61301b6036447883550682037406d80990c8e400247cc2c111f123c64a386130c2a21d443f88f7066a14cc344867b11e2229a4a0c335126b19ec94d48ff8682400247cc34103f521fe94a81d90136026443f8541126a25744b88239080e429a476c7bf097921fe0ec894311fe1a2404a8097035e04cc43f48db8a62229a43fc6ab12b91856309887511b623b430a83350cf64a5443f85232286207c3f3862b1105185643a88ed11f2185429585231281185619a867b0136025430a87e50ae211c48a2881f0fce188c31b929324eb150422748f990ea23b447bc0dd01b6036404c83550c8e0d04800888291db0cd433d927510f24a5447c852b10621efc3f2852b013602542b888ed0a8223dc47d84a7256212f2476c52b012a025c0d78133251223ea46dc8db0c2523ae3f388e1903e4bd246dc52f066a19ec46d87e7103e451444a48db8c56232a30ac3350cf6209c418914524e9184e43a88db254a238c47088770a660cdc16086890cf6026c04c91cf103e1f9c956881511da184c30a90a691c31a240ec88eb255a14ac04d8095012e473c40f88270f721f9425f84bd026615c40d7854111c24ac6214841f1f494a9646d887524c64a9429f85371cc14a96474809710ae4a9443b81751ff6055c47384f51cc14a9604a8097208921d618988d710ea4a9444752ad894e23a2955c6c30efe4b82952c361254949e604a80990c7649e2952c095013209fc13d86230c76233c0ff88cb117e22542c585f50d12458243ac87511314a5604a8097209714fc822c149035d378e0678de28ee719ec1a08772914f39243c04875a4c60c4c46b835910ea229c11c88ca914f036c016822b0132025c7fc904520960bac44a4875914e21d40ba88b09cc3036406781dc925f162c2d048b781b6036404d835500e1229e0ec83350136025404b9295125e15040d7835906ca04cc0a480710da2188c45388b70a56398294ac3350cf618dc94a92a18f0220847324e618cf620c43c087bf1cc14a6e9839142a52b025404b85210a6214b40d78149128524be19a867b012a025c47b89352286208494987810a4214ac0d78149125d4a4e3158936a517101c28c5289894e12fa8e6c69523994a16299869502ae04dc27191c7097d4a06015801b029949fe2e68678a4fb204c70cc6f70c9d36ee04c8097064a38646dd477b8fee1dea93dc7f70c3938d622e8e34a4f308441404e5b9cb6187293bc83d0dad07ee19a81fa930f19d417148f191e2261c31888ec91e3189431588f0930317d4467497b92f618b4313898692f725ec312898090531a2441446f58dea210a414c2ef239e1bec41452758c56240a939c49f089d49b62a4851aa4d700ec03c9321100949a637c84bea4c700ac06c8162a4c31fec421525f81b6033c15e4e679cce1e0292dce9509791aa633d86a8a4b30a6c0f9822ca4af0a54923525580b202e21c7cb5716820e3c59847758c561f9c420923283f718ac11c88190eea0c820fcc1f903f619e2927c7cd24971f7c2b6524981220a1c97f524783d608b2922c5790ac5490e049845f0f49490614881bd250d48de0f08200a4671a2c36b522f838603aa916c10924530714075522785260af2912c1ed049143161b0835921894876019918722820532667c5f90bea333a90cc62d1d6133262f785f30bd63322909c5f50b4a483e8af86a68b47162c2d1520b8ca2481e37b8824a407477c28d472582721c9403c5201821603f47bd51fd8076108c05151fb8a2e10328f6c25901424c4498c51dba64202828dfc7e5106146f604c829d01d546be08881151ecd46b60969152a3571b9c38051a980ca4a928c8c05f006d461e2ca91858d3e19e28c0c2bb0c7a02ac13f51778b7a18e431d80bca2eb0a1c0f18255047d45be0e3812702d5456e295856b0fbe1f843dc8821098a12fc1ec865d0d4d452630e913b867a08d4195512b8fa6211c3e887f70c36196c36a511d89ea13ec1dd511b84ee40ae07f80b8a00308e48574ffd83521b427cfc34b05960caa2a9c5530da93ae61a09145229e1b6275ad14d0da93ace2a586c123b53ac62c485a09d5f129425f46bb8d7e1aec2c492949d5b15b4755c7e5108d3aa636f86d09d4f14dc3814ea58242062a751c59f07871fb43ff43b9877200841e14e9f80b210e474ec37b07753a5e33a85bc9d2b1efc4184e938a923a46291856c9c9f189c7274e8f8f721fac2cf865f0979187e312861e9d1b08441714e8b858a0b8a742c3b109a53a0631588190fb6187a73ec6a109e539ee35083049ceb0ec42de4e73867a0cb2738c7df0ad539be2c980369cdb152428e4e698f7e209c8e74e678f7612fa732c683239d1ec63c687b09cc7207c8e74e61904212fc32e91ce9cbf051c2694e5d8b26164401b4e5b8fb6206272cc4710ad5395e25e838708a611c42b84e438a4a390a72ac14905c5))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc1ea813501be034428784d503ba0d647a081b905d60a444158f010342067c7668ee3011a044495749498c7a02cc229488588fa04d41ee898b25ea209c3f2888512a62522442d2df08fa0f7423b893907aa04d428784af026a262c97a88270fca479c442853d26ae0ec430852df826a11f44c583dd25ea209c3f2881f0fd611dc49c83d707be01ac7a692df076225f42b686bd0b3e162c4c152df87aa4b7a978c53f26ad4bbe1ba840ca5d7037c012916903194b7e09a8510a5a7038c06f806b0ac2244247ed1351e65205e40b88fc9dfb01ac79983dd1e7538ce0358eeb07ba3b8a4a9c52b0ad924a600a80051c652416036806b1dfa0f7477c4901808201e447ac3970f1a1c023e2c3e5205904d642992ef02691dfe0358f308dc71b8c1ef83e51fbd1b8e0358ee307ae3b821c5c523253104d61c581350a0a240435a86df00464b7a1c5c1350a0a13e4480838b11ea1b8c48f438b826a13e448086b50efe0e2c23e8959120a1b8e0ab86b500da01ac77a438b91fa1b8c4a94135920204d41c5802900321dfc49483bf0d6a226c03588a30f8a22ea40bc47d12091f161c88f3087171ad427f838a8dc701b403581571de90e2e036806b25a63bd209ac77f1202205c494806101ee4bac28483d50c0622ac45184a5116614ac97880411096224445d88c100f6470c1c5821b0dfe1f1437187b9026a3aba978c4a50a5612f43db87c323862242975c77f120224a435a8029003213fc1df9135113505460a981510dd144d61ef83e521b924a697988b2902f240435a877f1252135427f913525d601bc03587970dbe00a400c9083077e205c1dd52eb81ee037c068806f00da0f940209007210a05b422c836d1f960f2c0ee81a70f2a06547cb929d1b85471e37f9235079544d6037806b1e1d410671c80a292af00a400c85af077d24a6480806f0d6a01b4969900692031b7c3bf847100d6403449484ff0a0a100c1c383130d6e1a0434b92eb21d64bc448085c321f52406480894512de255c29584a502ae471a806c69b0622215a494d00d12513d861ef83dd1ec1403636f877f06261adc975913507be43aa494c6df00de01b447a92fb06261adc34b92eb1252403481c85c320814c0631d86d0a5f7055c48f86990626215a97cc86925ef11f443752f38c0a226c23e88cca5df1a6c18792caa5d7038c06f86990ac54ba63c683948eff4ba43bf4881a2d22202974c0e301be1582972c16d20411dfe3bf831325d544d60358f388eff214c06f80e309fe158c977806d226a0c4c97292e912021dfc4ab52f180de0c4c845513581c6038403785c10c92427e84f91290b8644d2977c6b507f643d2975d2bf21e94ba607180e100de1a5c32385e2a5cb1a6c42b52c1a582470a971d2c510d54b86165830aa38f138c8e384bca5bf037c06880290032077429f81490da20b9416f85b10cee3844269863d07794b6e43688590792218a969c8531156055c44852d18c760844966ce9705b9205e07080d1004a006431c88170da20af42a08211029a0b9240bc8170da14b2e037806d05860c1a962c06f2587163c2f04dbb9b7639c2960c7c30fb94afe07180d1093d4af62008088a5731c143cc83df0796001c03c52b7851220e2372c6e5043d4ad6339867703f94ac6128904d85960cb26d5c4851b561eca026c04d20994ab615093bca54b10e494dc37b08294a4e0fb822aa3db0c7412c929302fa000c00891eca5271d143a187630e2220bc00280a0a50b145c0c151ed850e47b2931c1b3022a057a8a1c3590655436e1c18678844b0a3411250a780ba133c1e050a38372057a826c0fb0109412e40987f70c3541263fb87d0a08b01bc116802d01d540064df809f13253fee40f87eb0b3d3fe635c86d09f871a143534fbf895e3e3635086789d470e4474ec58b0b3d37060e191bc8ffb18942a48dc10cbe19743fe861a9b831524312912b12a136ee316852b0bee0e44747442d867210b247cc58f11f125e62dc85b700be3a72216c637013e204c3d6842c92cb18b42c58ea30c352576164814305c5254629185490a3125362c6861a926718f4059827e92070e741d7803691ff016405e48fb82660b92474c36905521942473d0e71e7a0f6c87748e38c16215a44acf0f21060f6c842480b8fda202a43cc5ef118921de44c887501b603641aa80dd01b622541a0864721b5217634b88578dbe1ada12fc89924c6225443c81d904be13f442e88e710ee026c015801b012e140c0a688e310ae129409b8157250a3efc7e1851711d1217643a81d901b6036404c885d110608e41aa83412145217643a84fd24c623ec0ba8097012a3e3404f80990a06141c2bf858311fe24dc499885d0472055c7fc48ff81360254017801b1b82112a47dc875068223ec11c896491f7036c06c809906aa428a478c533026e3aba12fc89504be037406d80d9013223cc1aa864711fe262243cc25f10f221d444a82c111e223ec4b688f3012a025c481904b110d240e49d8095012e027c0ba8f8c91f725e44c4896d0a4623cc31582390a7a25b419a8095012e36ec0ba9045110d23c612f887911e625e444a88f1129923e630085b691ef1a4c2c6916491e3262445bc52b0cfe23e243fc5b90cea0b7243cc6df10ea036c06c80cf06aa0af41b448678682435a3bfc1572045185633b82de8c2746fc2b6425f90ea) (ReplayFast.packedGroup 6 0x6401382891e16053c7e482530b66085a244c0e301a24c0a1bcc06b01c6034424f8ee683d30bb42608461086a0f5403583df07ba3bac1bc83b103d2159c8ca41e980d624fc2d98ed7076207a40368ed503761d9c20e83d500c21ac424480f31d7a11148ca85851271122637884888d631204358493f811a024c75e84391dc91ac6035806f1db207840f4806d1daa06ec41c80e301c201ac2e086491dd90de626083df086a0f740358eeb0d6a0de2260c43505da1ac42608fe700d63b8c1f48feb12c61ad40368fc10376116c07b806f1f9a0f54030893f250e1d34308859b0b663f1c01f81e1040925ae0f0821c92c701bc7e6828905223f441ab8fdc927f038c04680931eee4a947f244c1886a133c00c82db00520f541df8ee905da15141dd806b0f5625bc359850d1dba16e42f3838700da38244b5893f0d061a9c40f88250f721fcc26084a30cbe13cc34e85c912c53b7603686730cce13ca704c3d5086a01ac3d580290032133c1dd896f0d66234c26786830d56228a358c3d525c615f403587ab12ad10d635883d5086a01ac04080e301a2127c4abc3771c111b362c192be8d6301ac35884cf1dba3f5c1ef8fd88d6301ac04083d50d621b347ec8f3707c210ec87b46cd8d620f54035808107be3bf421d8edc8d6301ac04083d51fae3ccc87483e921da10ee0148019077625bc2c286b10a2110d6035808107aa1b34265843b086a255c7eb443b80d6020426586cd12ae3b7221ac06b01021b3c1ea80290032132c1dd86cd25d610d421d82ed0a8a01b41ef83e1204243c482890f709ba145c4c182dd129e4c3e33b866b09e54bde07a82890f4a46a437f800300ed4b86071802927664a361ac8070a5131374455512189ba44564ac85fb12b544460f28838a0ef0a34946437781c603441bb4ff180461b42472c1b9275521560a7885502aa239237ec6fd25e9255e014801912ad3fa629c83ba8ed31d2c3b44f0b85120784131814f014a0f1c38792bb043d3ad6037806b05120a1c785497784b2098c7814377887a126a176c3770b060bb24b7c4cf1fd10bb64bb837705da0f54035802900323ad47f889111eb60f5c4b78f4a9fe315e41bb4fe99dd24bda7a3d3a30f393c6e22c806b00c23fa478d8091051a1e94385861101c603440358029003218e431d85b1017210547838ecb1e8e097421180a49fd30384013824b0c761842774c4cf1b453b7e29292889d6b25dc03583770af23d4a4bbc3771d6a25da76dc2db20ed3ad61ed83e50b0615e4890497785da0ddc2bc89769b4700a400c83bf0c720eea4bbc02307aa00a400c897707be16144be84cf12af0efc4ab83ba92fb160c88a497780520064888896f899e0efc1dd858512af18e497b4851893618e430845e3805200641df873f077515de3538eb5103915ce35092e086f30f5430842ed85da0dde2f188b285db0bb42bc8fe885db178c45982ed07be15e42c18ff085db0ddc17684fd02690bb61bb806b1dd2178c26a806b0ece0f5427384eb05da13d42b985750aee255a176c06b1dba0f544bb92e31dce38cc22c83dd06f225f46db885105da25ba4bec06b01f20d8476d437980da01ac76a81b906b23b7a176c06b1dba07a40378ed900da3b546d1876700c20bb477682bf24fd0dde0358ee907aa15e44be41e980d601bc76c829105123b7c1ab8eda83cf07a40f386ea85db4a1c94183d300260de41bb92af05da1a9c985c6eb1039255e77386e31c66255c36852e387aa4afa2f1c5670bc547961ec8f488fc3162c31385a08e6f21c48e791e525ea1a0443685e70bf24b8a2f1c5e308fe15bc3f0873702e2214a983c58f0b714bde012801922d205323d1c7a3104d3ed63248f5e82a31844307858f0b79046607080d10c2218ec15e41178512018499692ff256e1b9c90d85c70b8a045c08c821d0dd6054440e86a710e1178e23f83d525ee178c9838fb507b604d49c0930aa613037c068806f26114c2e07180df01a201bc24f9309a1260d840ee81a72192065441d8fb09f6b038c06f80d100de127c84c836103ba069c866819510763ed2983c5e307aa4bdc23f930707b60b6c07180d1093e41da983c5e307aa04d49c0847f260e178c16d92f6a60f038c068849f20e54c162c4859e910b0a449d545e388fe0f5407180d1110a178c1f09303893e3fca2f1c47f07aa038c06893028bbf178c33385de910b11fc1ea80e301a22214981c49f1fcd221623f83d5026a0f6c95f8fe1110a18442f381350762234c44f92f50a5a46d2442c13511094bee01d9250a5ef11fc1ea80e301a24bdc24f8fd8a5ef11fc1ea81350a22133c969d2bf22b743a46cbc3db21c1260e01480191b2d2216469915b114511fe1ea813500d6221423f8f33226a260c9c08fd693072214035847f1e6601b480f816d25ed25f609a850e88ff11fc1f283e908ee11f44c192d3026a037c06881dd03520d9449c897ca0b74404415905a92731b4431c893893074bdc23f83e507d2221423e83d525a604d406f80d100da07741b292fb02da40ec4c1902ca5f7221423f80df01a20d940ee83e507d211f41ea92d3026a1b8c7f589838a22260c29f898b8b5e1b424c1d2d3026a037c06881dd0a7e0d944bec6d10c46260c4c5897d0b163fec97a52f390961e92742c4af0a7a3a1296fc6830da911fe442806b00de3c4c0368ef908e6)) (q (ReplayFast.packedGroup 6 0x11d44b942e980d601b477c811103b2062e037806b1e2601b477c80df01a2009437981dd1ea60d841ac858303763c947a08f51051203e4175845b10564abc780884d109e15cc0c5421b8052006429b8fe8804701ac3788f51004601b477c8f330f560f5401480190436055c0aa857f0b0a15e47a982e90da20dcc31e863b077a1844244437388b601bc0358f1306e610ec1448291218910ee26c806f00d63c4c0708061004e4a1c95d871508751366070806b004e024421d437380d603e41b08f2485d301ac2c2857f0f560f5435a85030bc5086e03586f11ea2008c26a806d1df23ccc2bc8f530376137c26c845b0436140c2be421b90e22124174821b10dd0ba60358f51002201b477c811100de3c4c6dc8f3300c201241f186a706c2207479281e7051203e4943925d002e0ba41b986ea8afb01ac3d583d50a1a15f435a86dd0a72178e2f184888de3160c011457d90be0f5403580290032216c1dd838d1e890fb633984d2804701ac0118f32843717ec35387a307d9008e26a83d50626143a008c3d501c60344011849f0021045e288850f0a7a12bc26940118022045c035821b1e663cc41eb8f368437045c008821b091301ac1768f451ea20f8c7aa42ed89823d341eb8f5c8437004408b848901be008c06881dd07aa05248ca40238022045c17680e101be01b40358061004e008c378821b0f563d1477c8ee30b0606ec7a8872b08b63b3402380f308520d847928289029e094c12c843b84963c7210dc57d07aa037c036806b087621447708ef7037613742c1870309823d24395821b1e9a3b2c0798f1b008a3c1c2d8861090a3160c1b683d70876118407180e101be01ac03084890d6206ec26e872b1da20d84794885126660f4c2e08fb490a3023414480f10e411bc6008811700d63ccc79883d70b063cda371c06f0d3a178208cc289023115f601280190afa14dc29d814d09111ac6036806b1dee16061eb8efa89830f748f2448980d61b8c773443b8a8a038c06f806d00d600a4012866f0cca1e0c9d991e909e613742af894e886b10ec97a421b80d6009400c86b509fa1b742818eeb1e9a1d5449e814d07220e3429d89550e7e24c208cc28d1e31008e008811707aa01bc0358f131e1e3c441eb83d91e2a3c5c2be85810d6a01ac0378797086900461ea806f0046004410d83e507ce04648428fcd2132426c35a92bf0982160421ac4890da1046608c84350d6216042be8ff08d634b8c21ac11904360f9c1f28011022e0f548748fe722460b6c21a44c1804a0064266814d0a76144221ac6b502a1046610d83e707ca00441ea84350d6204640f086f109823b6a378c2db20f11ac67f38feb09831ad4244443584360f9408b83d50d9a456a08cc21b07ce0f9400883d502321b34891411984360f9400882ed0a8a0f54071806d00521ad408c8489206e43340dd80f5086a212c30885c1256e18e422f84151c01122607180d110a1029613180a4886b038c07080d10c0e18e424d86452249086e0088023022e0bb41ea806d21ba3f7c81681bb03d2443c07b845b07d2444c35a821b0afe1614368848900de424408c90c7051210d46db821e891301bc84881e105b641c221ac06f21220a2403092bb24364a1c924808d21623ebc13891fe8437443c1f491130d6a116c07b83d50a1e1354037909100da40b406f80d103ba0d640cf905a83d30f54366401183d20f841ef83db05da045c036821b205e3f8488b84dd002222aa10dc58303d30f7c1ed811707aa10d410d92bf03d110d61ea92d284374afc7f041e9a6120b6c839401187be0f6c08b806f2126438426a8025003213d40a682db20e6078417683df07b6045c036902f0376438435a806f21263a6c230819f034e0d8482e8e372192023c00883c5256d045e17683d501c6034401480190982045c1dd84cf03d2086c1ef83e11fe6160c24c421b80d60f5401480190776133c07180d100da3b547198eeb09ba3b9c24c911d0a0644520f4c4350d6a179c1ea80290032045c1dd84cf05da130407180d100da07a410d83df09363f1426e893112b6256497a862f08773864412421b87aa07a400c8029022e01ac1dd84cf09820bb40368ed509ba24c41ea80e301a201ac24d895908f23b9a0f4c2ed0a8a01b41ea80290032045c1dd84c709e619ac26783bd0b660b8a08bc43505da15141ea806d0052006408b84cf1dd20efc16d81e90b721ad4286821b0cde1994279421b87aa10d408b84cf00320b6c01483bf1dd20bb42a281e9087616e20f4c4cf0cda3b744b786b30a19045e26083d500d61d9c0f481170a72086c24483e112ae3fca244c06b0911086e0f4811700d6086c244c5831dcd086e21a86b505da13040f48117043613740dd853908c20f5403784890d621bc421f84391f9e37cc7e98fed01260dd400846f18b063dea358c3d508c2107429c821b03761ad424485830d623f4a244c06b0ece0de608c8362843714e4035876707aa01b44ab8fc4822f07a426083d505da01b408b84dd257e3f1208bc1e900d61d9c17684c108c210d41ea806f00da0de41f084890d6a4afc7e28fcf1be606ec3788f7b088a10e42238fed06ea0d8c7e9809300230a2407a83e100c24bdc94380732506045c1e9801104364aba378c06b0ece0f5495f86b5083a1ac47e9811906c6132c8ca46b181de00ec0378fcf00c2) (q (ReplayFast.packedGroup 6 0x5f62b38011023205b401183e107b6044423084dd00ea218c0be873509fa217c3c388710aae122497a411980c200441b980230232160c174802300c201ac25c42e981c6038432341e7834202da08cc1e707aa046428741e787aa01ac35a86cd05d9046609983d501be034408c8511095e134c29f81dc82330f5403586b5257e0bb2030c01108760dcc03086b50bce04641c383ef0f42209497a88d2827b149425384bc8277044443485110ade12ec2b8813b00e9018608c83d506e6008c008806102da04f40f383d500de01ac3668f150b8623020f3c16d07aa0f140f3813d022201ac2e0836505d20ddc3bf8f5708ba0dd427084f50af244847ad44e180de01ac78a850f09aa0d641e98f430f3206e417591a302bd0ba60b683d5078a132c17443c5a5c200a400c83bf0776368c27083c50b1e4b1437186af0a19138635985850a210f16037806b027a0f142e186cd1e290f164a281371101079e28184f9251204d209ec06b0d9a3d72030c02300c2079c28184f9027a04d20f3c37300c21abc08c83d5070e008c036802900320efc42f92c525b613f443481350a56151427984a3097a1ee43ef857080c3212408c83d5070e0044088802300520064438867b09c20efc28685110de2473c412881d0f421f14962886d078a17cc1f7803d00c206ec0dc86fc80c31354030815b0e5a1b9c366806f00da42740f38579094613ca3e2c3d509c214446d1821b0cca1c0a270c871023213844348737104e1f942b8852310c9122640f8525094e1222378c6810d0a4b1443644e18de2008c0be83b109ba138443585f90aed1cae316864e8de3008c1ea802900320eec281817d10e2137427085e38daa453c8e7424983c24ada08cc02307ba11641ef83d506e6046412480df01a201ac014801925c207741b285e307760ef426586d10b5e18ec05c8ed28bc70d641b092e100de01ac2a086d1088e10dc31c8ec31da63b1c7648ecf0d6a181c07c828903720bac04985c1106d092608c802307ba0f7c1ea837300d6086c97085850bc6092476945e38d6a0ba42b9c5af0c210ba697086d08493076412441198046004408883730086178c378872b09ea132c1ea802900324b842c2857902320ef44c583dd07be01ac7ac8f610846137449841198af203cc04e808d07ba11641ef847107aa0384037806b00c2009c20e918d0c7a092c08c8f171eb23c847b08375051a0ba40dd932c82330234037806b00c236fc1b087c51e1a3cac7938f19023206ec1ba85728f8b01ac0308eb512ee2152395c4cb07aa00a400c802725c20d941b086d125f21f141de841d0c7a1cbc6de80f307ba0f7c037806b00c23c5c796872b1e111f1607983dd07be01bc03580610b5e16d478b8f591e5a3c24211872a8f470d94368477f81c600a421b84148e57078414480a51e161c3c0a98c028de300a407193b28bc700a4071809d27660f546d1802900320eec23880df01a2178c8c686dd8a8207722f1c02900320eec6d1844e8afb46fc2b8457385d24cb226fd3190ec6492225ccf5f07ae3d3a244c7b9097911fe25c8678827714bc09d872c88e718e48b443738022214c035802307aa01b41b98ef507be1b3497243738022214c0b6837300d6008c1ea877f07ae1b3479b437380d6214c008816d07aa1b3479b88fb00320f540148853002205b477e85b3077a260c265802706e618f410b437380d60204381806f00d6214c008816d1e1e020403686d106be0c0479782eb102d05f627a8862827b13744314075837613740ad402387aa038c068802300ea04f489a817c827b008c03a83d501c6034409e90ed07d205f68fb90e8827b00440368075203e0444011816d007a0f5436690e901ee05f437f8723269604f4836417d80ea008c008806d203e05b408883d50d9a43a407b817d0af243ac0dd845b06e611cc1ae90be88e701bc842806105124bca0bec02300ea0f54008806d203e05b436690e901ee01bc842806102fa43ac0dd845b08e642fc144873125e61bfa239c07500460044036901f02da04441ea86cd21d203dc0be90eb0376116c1ae837380da407c037908500c20c04869829105d6213492e417d80ea0f5436690e90a8a11fc459413d930612ec09e407587aa0dcc008802306c201ac3d5806d0d9a11cc6df885302da01d481b901520060d6481484891f0a09240be81a102263ffa244c06d00de05b4804803d01a20184046826309120654379923720721d3422d92408913098c244870f0e9a48da0bec06d00de402414483d500d61eac366903701a2018400c8249034205f47ff87450e86023c0da876d07f211d422b82b1206a094c21c80b88493037c068801903ba02dc2bf84470e0505f6036806f20120a2407180e100c2009c0ca81a11ffe023c0da8dd902fa404c18a92a5049240d412984572409136622383bc8913098c050447386c211cc0b6835908e601bc244909b2246433c885828901ee2392244c06f07d242648669109051203d4472447380da40dc1f4903a86e7008c00881e906e610ee0b6885286e701b43e290368317062c1f283e72245062e88783e92225008e03580111e66008c0c542e981220794373418b80d601b477c811107aa0ba40c592bf1ea1062e035806d1df20d647a081b900de3c4c1b08f2505120bac0c580f906e64abc415808d1e020684766437388e6) (ReplayFast.packedGroup 6 0x148c2978ace9fc30dcc1954fd78ce619a47eb4fdf86620cb414e824a9fbb148c5234fd7844e17927e9c5511a7d3f4697e91ce9f9f0e1c2694fcd8cf64a827e4c24705013f1e34e86789f8b3f14555852d15b13f1629a852f19f13f067e0852d0a5e2a927e1c53514913f06679853515a13ed62a487cf1086218c7d7d1e302e639ca5fdcbfb04953e1e8da92f49f0b189c9078e9c929b253490b8da29eb718d43f34f5987223a74476c8ed0fe13d5e25384a51a7902a62a080a89ea70e4c1c88ca297f7164c5fd4f4f8a4a14ac6ae4f498d7245a2795c4a71e013c9e1c98e8e99d71494298852b19d53c960b9832e9e4303f405a4f1f857e0cc278ec4dd1ef93c6e3fc879a9dd33ba43f8431185963e7c1a5869b06220dcc1814f178a961b523ecc7d910393c362c4868525cd39be2df85b9076a39ba785c675101d3c1e34f83069e0319fc92d4efd86e61e1a77dd13b0dad3bd602b80bc9de70e0486d4bb98c4e2ee2778c2cb06960cb2777ceef0c6a18cc5dd4eef97ce18dc67e4bb98c5618a45dc4aaf894612fa551caa31dde2a742968aae9ddf14bc29a8cda954714c4295853315453bb602b80b69dd72adc29a8ce29dd31efc2624ee78d3a176a772c54b0c253b8e2c586271dc346742d04edb8b16189c8254ed986c2460c0404ed78d2e179276ac0d727653b3e34e85e49d93154428c4ec38d1a154494c4ebf9d5615aa75cd3b308c6114a75ac5511a8512862b684a10d4d34d62a58d349cbf14f41d98e5e9d471df41924e9b81ce058a74ac687114d39f6018803304a203a49d94e6da5ea386c2fd8b731c122cd272bc49501d5393619e86d89c8f12d401b4e338c4e391a718c383276538be2a0881f104e1ee43f28e569c4f1efc3f84e25a2ce390a426c38306f616da389c6850e2621324bec5ef1b4625f44214e1b8bde3f0a704c3a711f137ce1828de7838e049c0c64dc38216127a6dfce95098536e623e857c9b6f48546d5c8090c9d368e34586d49b17055c8134d0d8a92152c6864d87894e25426a0c4b70cf133fe2a88d4099a312dc0b08e7c8d5704dc3554ccf9cd21312664c2bb0505331625092f48b930f242e447fb8bea0de2310c7fb0ffe1882601c54b0ad92fee0f685bc95433aac4a9498b874e16f24c1c3a908a5084e1da82130b7925f641092f492ef162c4b14973878616824b7c6251b19258e341916092b7207c35349598bee21c24abc3fb0bbd25560f9829b04a1253e6c9862d1b15252607b8daa928b0a2c8f6442d8a6a10b249fc68f1d711bbe0da86ee927b11ac9d940618bd6018249cc68b0b9124c607b92b8920b040c04448fb80ce4902472c1bb1c6101fe07b807e8dc7189c37146af88e21aba0cec3370339029602280a489830f842604881836e4a12438c6271d4521be312912a90db00fc91b486b8bd6333a434c0f31b8521960e2924490c7148c736485f81e6379a417c28f105d208e0348822903700ec40d477f83ea1dfa1bbc45706ed216e0e5818c90ab15044a44851838205922d1c6270b45213e0e692ac909b18944a648498bd24862402c0ef100920ee04780931c4e024470d93a91c5d20de35c8191006648c407393b3039201c2014c0e100da00a407193b300de4a7c0384817a16e42cc1ed8f1e8f8b11b414f80ea8df31be48a547a183d608aa3c3c2cb06051e0e14a82308eff0bc4117474d83d608ba39bc62d0b3d1c4e72691ce8de303d437246e98cee0c1a373c2c5065908ee235823a8dcb24a437241d188da07442b0422583ca0892359c5250d651b8e1c985a28dbb1b74371862f0c5a33f2371c6dd1b1218cc68346dd8c4a18a43138cfe8d9b2f0c3188d2e8d6714cc2988aa089b317dc26c46b18bee17c42fd8d868d5f0f7c0c546438d3e163c2ed4641967e17bc59c45738662099c40744e1966e13662fd8b8a89730e4c1c88b2e891317a42fb85f519a110ee6658cc9198901de01d807682bb48ac0ae40fb81f638921f7c1ed042d0676294819c878b165c01b43798d0615da1bbc36f083e10321b9c1f317f501de07791db00ed0bb608192bc8097012c1f1859d072d086e32080e90c8507a6047811503661ba209dc70303b9041608292bc823318cc2cf40618d0a16247fd86a6804718cc8b0401180da01ac030878306e6008c1ea80df01a201bc0148019002204ec77886cd06ca077408c8efb06c206544828ef3232a36fc2658eef0da220ec2d784d91d7d04ee036806b0f060f5407180d1005200641ef83e10276126408c903f07760ef41b284cb131504ee1ea80e301a2127c0f4813b00da01ac3c18119088e1e8a0f4c0df01a21b7209dc3d501c6034424f83d507c20f7c036806b0f06037c068806f0232402c81f8f871b7e077435a8379200a065441d90168023160c036806b00c20dcc01183d50232004477d89050d6a15cc09d417d8e1e1d34101413b8046018408c806d00d60f5410d87830e0500461ea802300c204640368373002200f41ef83e1207e1ad4036806f2016086c0358783005200646df8585200a07841bc901701ea0a2409d85af077a181c20e84470b823e1c10f8713014904ee036806b0f061b4208cc06d0d620f6c1ef902e80c3008c030811907b60f7c09d857912fa06ec0be413b86e6008c08c83db07be0f8403081e9222e1ad4008816d007a0f5439b88270fca04ea174c53d09a5)))) (q (q (ReplayFast.packedGroup 6 0x18d433e82570fce206477188090fb6194412a906c84af095c40487eb242a24bc12dc25b20d9137e14384dea46317ac5be520f8c6a189c5e1515f8d4e457c497512b8fd61ee4497912b097d400e34a81570a8e400c28d47d781c22dea2abc3f90fae155a7f0c2cb1fc21e1a7acc6270bee3d6286dc03121b53ab675686d8a3d741b490b86daa2b7148c9279138a2a3148c309512b82664c32792c47b0af92fa62a4858b0db63c9436a497383fe0b7212bc58b0ca2095c130897320d92f9e5f386250c56189c5f44d3b8a92152c69d51138d1a43ae75686d4a0f31a343478c288817152420550738a92152c50b506d8b16187282ec52b0a46346a795c3911e5536ee23e8dbaa0b7204c2c5927aa00736242714f4988d63bcc9d94e57891e395a777d0490c353ace09984c49ce30df41de4bb997723bba736c4a90a8e400c98d4e698cfa3b8a713ce270b49396615192929c9745448e74e1b8f7e209c7324e098cfe14ac4754d7f8d0e392a612c4b522d52ede236855c8d9b20442b54515a58215aa188c33d046a394a070c5150c7248c470480e106222dfc82d86cc900f10148f546cd8d060b1472487ff108642dc5be451581c22dbc0708b7f06221a0c0708bb71c921f3c3ff884320ba2d12070c8070c7248c4704831101c214545ba854923c634bc4be8d2c8a2b18e470486cd16a642cc31c82c50a561454736881f103a48548a690b716e51b3631c8e09074e15043664967896a0e12366c54923c61b345ae87fd080a1124238907316b1201e18880e1100e2dd48f18b5a900f03843d68311177649b428a8b53100e1a0c70d9079058a48dc89586b9115e2d845b990eb1cd2396228ac2c5246e44ac35c8d1b12ce1a0c87591cf103e207441387b9242a45343f290b71ada39646018d3a862348c428a8c251afe35741628a2b06220c4c27f8c3d05ba156c6a1880f0aa2055c8b79022984b14546128f490dbe2e52612c515184a0b146b8854901c234c4684900b1b2611ec8ad8e70984b038491891131a3241b467682c50cfe35bc23d831309fe0b7c69c81330a963acc612511381c2492c5ad45158a2a3c2e9428b789cb31a7433c84a3096e12d425f916b02660b8a403c47b1685145628a92851705145691880e124e63d2428a86df16be0b147a486df202618e470483a70a8203842a48e590ffa1014403844908e2193c2f38f0b0b6e444c2854e598a92148c6c88da3108e483c3f28e58a4e70384942924b24e54a16162831305ba0b7c0cf880ea4e7338c20387fd1a6549b6070924b16822ef45ae525d88d2105a925c2c50a92148c8ad924aa4b712d433c524988c6105a918d23101c21442922d2452339478e2a4852b0d0639243e78843233a478c922c173067a1b9a907cda3129a210420287b9241e11228adc4a70f721f3425e84bf233a0e1c099817322b548c691886df0d720b1418982dd05be203c2d881a50da149063e5851aa46f051410a82e2a463038436f831324571adc34c850890231f9440852198952151c8e1520f870e04f2903c9030b6d47b6179832aa3d30ebc2dd514983d61782403c809100e48548a686d50db6196c8a451e58d1e1b528edc7e7276930962958c24a3930e348d94e1ba072481c70d4ee78b1e3b9a78fc2a3045533ae2c785ba99b708d478f47ad99d6336a215c4a7080e0e3423b84bd08561eb43de51b5a36a473a8add15b101e3f7c2de801f0d9e46e28dfc4a722ad46e60d780fd01714566253915899b7336c296852319b1336e66d85271a2d46162c791849957326c2968caaa0db41b4314862b17694676253926c976f4674314862b176d467667a863717c143ae2c9859121d51b3636686250c562f128cac67b0d0a16349858e1aa2c71a3c36b45158a8218e401080af076a3ae21a4c5150691444e0c48187012e164c2c8919f222643aa8adc6750b263f7a8a7c0950136033c06e9272a257025c0168fde891b0a44175816d01ea123288ad11508a54486778834b030e1e8e0b2830081c3038429f86b9058a052416f82e30b6a1e8a88ec58d0c39229e33d88a6a22b104424f51138ac23b72070c14901c137f68e4914481c314fc2698dfd0cee12c425982e305be45ac10680e10496450a887c32d065e02648695109812e026419750eba1a600dc86dc1891fbd434e16882d3006d37f604b8dfca18b164c0fe4e9b882e3a6c2794eb99d7211425dec4070ff92eee5dd86290c5618945de50bf88f611dc66950b78b1a452491950b3a16635bc3158bdaa16718943188bd8a027404c315862517e9426e84d86290c562efa84dcbf30c6e3422792c65d067a18748ab82351e4941e62a58ebf25bd41ce34185ef237141b65ec863719d941762039163202e186c11a833d0cbe0cbc0b991589e1716dc78585bea0b718943158be2a097154496f503da4164bd281cc5ef0c9d40d611385e0a05318e47044f498c723d2280fc47b20793b262548ec8a02f186c32d86d6a02b4b2420150139b2618c45f9500b8a56148c68c4efd9f3e0d2c77e50098a96479a5ddcbbb1a0e18dc5f850058a5e14b455350038f9e1f1c8e14fff86f610625ddc62f0c622eea6c4c7c70f9d2f9e6c486310c5a2f9a6c4cd890c6a2fc27fdc05501693fc60b184f29fdb14bc2918aca9a6b152469a4fe98d3e165c33c4fe78aa215246a34fe59fca35842948ad89fcb) (q (ReplayFast.packedGroup 6 0x216a9acc35f0da136c60dd8db08f3f1ee43cf535781ea01ea3c7c78f072d4d5634686f525d94d4629687e6923f004448f511787b6445a9a6c0110a96247a7e8c52b1fa14d2e037806d0cea199c18346eb857e1baa8d5d1ab00f549a693486a6a69341b40ff823504f94d1e33c84c905c54d1629891b2a687207c3dc91b2a6830aa41b4533d875623e2958c29f03f24ac2498c45912614b962a292e49c4302cc7104d918c4e3642836c62720d9084e31e82129d3b189c74e4e758c7239d2052c0f101494c3631d930ca673047c428521d806a4872226c2d10655112e22686cf08954cd61f2804100f13d6e33e8f5a9d5715ac75586d8a6630aec15c80eaa65f149c3c051b180ba46c40a64085809e0212994c6870d4d472629891c8a64b01741dd526d85920b7a916c10b25a91d262f7926c833b14a42538137097e1d240ce4d93853248b2684d3251b2618bc68453258c4a18a4685532385060a0415c8250999315248eb40a7814e332298fc0950136114298ec161060d4b1627792c4a63316441d185b6928b03c44a253178cea199c18245d98bb219e2655c4a709853286655852b0a623282988c69f0bc14a861db92a0a61b164c10585b8a61706fc8a953098b862ce26b0c2cf22a5343e7f38d0f1ac1496e350925a83f707ec6aa5131842a44c2981c2c3230d487e3d3921f0ebd419e1d88452a0c30e8c25884d29a831a746a04f919f22419c12c90608afb18dc23b852d0af94bae04d92ea9e8f062409f81ae8f0b1e9c0388f470f094bf60298082a5af071c0b2521fa43e4b5c12c879c90d3011c43452f983da093a97bc2c505bd4bce1ac86e6a5d70dec01b52e78222056a972c45f1c010a7614e82509e8f48447a352e3a76601c2970c307060607340b24c259f1a4b1461250cd854208b20c2c185038204c2864c67b11d53e361618f8c86130c241804f299e5243241ed90cca26345ac95c9130a5b71a7c2778678a26304fc16f5127860e04ac33c4f61a24e3d8489852d387ba0fa479944e789ce13ac8cd52c58d423502960c5b90cea16442c982e3257f04fc01b52b9858e0b2401b52a187464a82277c2cd257113a627784e90cf14ae61678036a55b119424c52a58022226a725c6831c95178e34185e2a543052494f4d0f8a9634f2686cd0d1a1d4a7e4ae82e3058e00da215c62908554a660a482e4a5131a8425b82cf0cf149d61088282a0e702cc93a4d0f9a1e154468b4a19a0e628942a88a18a50b152c2a48b60a4f71a8c33c4c6b98d2154463552738d3649ca091c123024a19e286dc68321b549ce16783029c43150471046418c822cf235ac6b521c13b0e2938ec2a4db18bc35448db8cf6236a6ebc34d1bad40be2538525240540b67288e529def40bc77b83df2059362634a84a9080e149c2a891c11b121462927c26300ed36462c5861a8bdb17b46c852458bf217d459e51c18aa24702920c4a516c1483e292853119d9470625491c09e5714947954dab8fd636aa901d2411031457e34687c90da9436e346868f18613f8634685510952480c36a4e5f83b2018260ed01d0d6a40c23ebc4a709523452070c5e904ad018603087d7058a01840708c1d1c9b148c5b84c1d983a436c03080e11fc2052416f82e30a7e12bc7268e5f042e07b48a14fe18d0634d47e84c1d9fc2436c03080e1183a457c8e1c549228a467640e914d25bd457e070806116e1307660e91e31869436e030928501c22e2a030c2c500c13a6e92e8e9aa093186c824851c97e71a7433c83c58b2a0f12030c06117e62dfa7d7cfe9006d2fce5f98faf0292189c2c5868305c607fc8b085f500c22e027d7c06116fe2fcc0308faf16aa2bd4292892f17013ebe0308b6e979715445e54be98aa22fa2785c39f09a5393625784d309ee37f602f83bd197b00d410b4bf3a50a01845c147c98f92138a5f4c81f103a1f348a68faf0a35168e14580f92409096e2958b5280c301845f98be923c6096c5ba406181c21ae40a4853f05be0b8c0ff8f0b061a168c341854917ce32f425784d31c9a0e1c02f80612426085c8cd869d1b1d32f640781731afe2da42a48d7f0a463934251851b1bfa2c222d1c683239e2bcc40f86350fd6436c25784f709a60e1c2d185a50bf232f286dc683239e20743e1881f0fd62dd42d18387161626c45b084d30a96128c8e150038c4e457a785c14905c60b7c942830d1e162e542a4880f02e614fc0708e4d095e400a726c1ff0d72134c1c3805f0b46085c3f481ed2336453419586811c99400e94289bd162e39b45b64ee38b46101c3f487cb0a393826254900284b7478c34186271dc638248af86a7103e4854579862704b53b8e2fa8b7697d32fcc7f08be91a32402c60f854925fa45125f4d20f17e63b8c34186a7103a453440f92150f9a2fa45a94ee38bea2d725f9c2c501c24a145f98d2b1af235a42a4852b1fc2311c77187b71dbe04cc171880f02e646743e9884723c92fce9428bf317053f8616290db1fc12fce9428bf317293b8e2a4852b229a1f2c92291d697e74a1477182c51e162fcc40781730a5646742a4924e97e70b1429582e302662fcc0b9919d0f9e1eec76f4bf3858a15245f986e706620cf411a91eaa4970e4c77486e2a24312d48c34bf38c6a189c5f94fe19f3e0d2c18683731fc21a848905217a3ca485c30e4ee3a50a2d7a497c5f504af) (ReplayFast.packedGroup 6 0x15962b28f7c9c6b3d94158c2fd1ee5080e10181031d79080e0f181ff1eee174c7bf85c101da035c01f83e100f638d438087071ef204243a5876d1ede0a1c12a820305623c0c326837b1ef610bc20a519189aa13740b54f1b837606dc78d49e3a46a50144f18f770b82174c1e883e11efd45be7b8924d1ed115d61ef85751ef53e2e048828f250d31fe144828d1ede31fc7b64f1d86fa464217bcf7105ee3d92029c3d71eea014c1ea80829ddf078414480f908da11ac7be8f7901261164034940d1dde1e6c941921b250e08740dd81b705ce3c6e7b28e231ecd3bbe1ba82ed0ff30f342e18f7e869350340348f6f01f200fc03d86ff246a48fc1a48f6b0512078410e8f8105ce11b42358f7d1ef2490c9ad81bb036e13547b2916f1ecd0d26a068f6f01f200fc03d86ff246a11543fc85c11f0211b42358f7d1ef2024c9ad84d509ba3d941a492d705fa3d9c7b981b51f151fe60bd8f7908d63e023d8c10324023af4a06803f282505ae0b58f648bfb07ac0fa82e280970db4a06845910f23e04a07859d1ede03e43268f1b0b863dac15185fd07961fe42358f791dde1ec402547f9820601ac1b880eb1eca071478e45fd8b3a0db43ca878d00963de43cd87f9281a3e04a07846b1ede1934a0485fca82703dc03d54099f02170c7b582a300de4ccc384928310f2116403480f91c52502475e810301d606c40e1928705163dca78dcf1b079950467b7940f86c23dc2245c0f90c9a122aa06c3df07ae3af4a05cb9d1ee950262e080931ef202447b6823b1f01501e17b8f709e373c6c2fe540585e63dc2888c0912221500e2178f74a8033dc49ffc71f024e3d9c0da93fd86b23dca93fc57909e517462e8927ea7f7180431d8150a71707ac6f5526b85ba47847e3c05b02993e2e145933e9e4b03bc9354eef883e4e2a740c0130795072619881c90655041e295852f14850216083808493030f7c1eb8f4c9243152449048d7895e3f1a465c68711b522fe2968f24914311ec2b8488f8c72223a44ec2391133026c04a8099012e027c7cc8f8b080e05d4489488f8a7a0ec498f48799d8a4db401688bf0036085c45f882311ae19ec45888cb119e2264447823910f217ec19a889d2052228420385271d0122fe93c88bf1302235a28cc4070c523bbc28c4edb8cfa3b6a7eac63d22d13c6633586750bb53c160b68fd48317179c1f0818a91af235c2f3900d1d89146e254851a9d8f191c2ef4ec5904621da760cec51e0a3b0412a8ec69e0b096412e8f049e073da42ce8f749b5b133c1df48238132025c6d6479390461e4c4404ec59d8a3c0c1318f189cdf18e473753f98cd60b729fbc6390b6d0fb629e83b107da39d24b2c6290a6a1f9a227c453089e0e1c2028964a7eb0a049f9c0ff016d4fc62c9820b1ce93fb67f68ad50a5235729f7c625114d4fb619c852f0fcd4fae1c98e9ca44310146c852138c5a484a6cdd2210b3d01f66cd807ca7d348d43c553e7887e38f29f2c1b925cd4cd607b93348693058c018823284470a4417583490445412631484070a4e41229f1c68f06820cdc93b52978dae4a5c3f0484d909a10529f0c1bf1d314d261549348a7bf0a848f9822b03ea0b729eec2a125254f6e1818307039a449c7df81649d1f3a3c4ad53d98cf217940fb93d89b6b007c6da53d985420bec11553d780aa02f29e9cbfd23e24f3616382dca79718ec1089306a78f18ec2dc52c5820607726c9d2c5006d1e162368d928b9317c42e442af80c60aba3b4c6c704fa1e12157c06500d23be2100c0f5050e078c01f8255055e1da410042b581ea193415a51b78a924b7a3e4c6870a8e46da36cc68d0f921b6229dc53b03194f16971837b00e14a2e254928aa78711b496353bf8c7216fa9dec53f09a5405e1488222907f170c148883e91eb01041b7842511ea2116077807a907b0a7c12846578c4a21143fb861b202e195c41e4845908a204c32a86d6a77719fc29987e6839f073c2b2417d82fa2e2c5cb85e9172105f60be8b890bde2e120bec5eb0bea2e3a022c04504c605f405243bd805e0ef29dcc03b01413b8e2938ee282b704540ad53b79fe60f7c7f5476b8ed60aba9dac6a50c214ebe41b875ca7570dd422e83cca75300ec03c53a1803a4e829d2c2c106454e8e048808f1f15283e5078ce902ae30629d0c03307794e7e048828704aa481215ac287056945fe029917e9c0f041c703429b83e60a6c11552d7824e4b5a9cdc23727330b0c186805b05bd4e5e72083cd001f003c00a8838a72b193c1bb8d908dab153436a5393823e059a9c8c1cd02d14e3e29988a6a71b151c748538b88ae121a9c4c67d0d52196c770538782924782930d2610db14e162f78772a7074b7c8f28c40a6eb3ac49ba87eb11d30cf440488e8a68347bc9a0903ca6ff1b5c9a0c33d26814de629e84528b47116c0de85a2868b06f41a2936aa6eb48cc94b8848a6e30c348f0536f866e1f9a475c67b066e14d4475536d861a37aa9b5c0f908b648129a4c58b0fde1fdc9a485a09b6f36dc30d536980be4baa3bec77d0a353e4611a825d1f21416e33e905aa6874d0c732536580da443c0938036a25b117c22d912c8de30a2437853638c5e2d2a9b0c6250c522d3237ac68f0dea475a9afc24500c149960df8097021649929aec1a303194cfe031933e8097107c025535b88ba0dd41e5485b824e))) (q (ReplayFast.packedGroup 6 0x17040628f65002e01940aa815f06ee103c9e781b91b5e3dca0afc18102be3e020c0d40f1ede0a647c0415f82aa01fc7b580c51eca005c08782a5053e3dcc7b681b905d639aa0aac4d506663df42b98f8080ff3c0c03f81811eee03147b2810f0062012c75e83df02be17041e88799234608ac17390a3235d01fe0c083331efa3ddc0628f65002e00c426a831f02aa012c75e85790aba3de42b2807e863f17f40628f6509aa06041998f7d06ee005c087803109e2144c0dc8f7300620c7a2b9c46d10c91576234918889e33ddc1ef83331efa00cc0fa809300023de403c8469082a1c242ae841d0f6a0fe62b3848483030ccc7be8025005606047bd4377804a00ac0fa80ed1b9603ac2328f7a86670ddc7b5803107f213c4a078f6f052a0ccc2b2c5c1045913c67bb810f018a3d941fc81bb09ba005c957840f1f010fe61bb8f6b05ce00c4781822a86ef3e041fc8f6f018a3d940dd8f7709ba005c08782990aca103c1bb92ae881f00cc20743f9a81e00cc7c083f9081f024c49e8f7887f303147b2801703763dc47bb84dd021e4abc17593fc801f390400783d2878f36bc7be43779ee20bac1ab8f7286673ddc0628f65021e009401581f501da372c0758f7b08ca118c7be88e51ef10c7ea02822a8633174c7c04203840601ea121d3570407001410e41cf9ef645c47be412985d60872062cf77018a3e041518f6b04060a7c7b6871505ce07d40b480c51f020a8c7b58203053e3db40f28017003a0a647b7821f0b863dfc03381271ece0a947b9831d281e04a419981cf011e04ac08780311b92505412181830e8a1d0c3b183f9105e11841298f7d042e13c46e24243803a031406a8f8105463dac14c8f6f053e3db410181e5002e087c8c18ebd00ce503c0e781271ece023c1218701265a117422c83c71ef23dec9ab8413107d090e0628f8105320a940948127053e0ccc7b38f731eda0c7400e80d505463daca0a820303ca005c10f85c31efe460c75e80e9006600c4947878d105e090c12982172766166c2d98f791eea0dd420383db00820e5a101c0c51f020a8c7b58067024e3d9c14c8f6f281e073c074808f002e00cc95d85d9250d073e06280e9024e3d9c0db8f7d09da073a062cf810c8e3ddc1bb8f7b018a3dac2b982031eda079422a8067024e3d9c0478017021e371c7c0846d08d63df47bc81b70a2e50341ba83f9250e1c8441c874325060fcc2e285c7110205fc9ad840f081a0c6418f84d70c2e4f521bbc0d706ee3dcc01587511f0115ce1bb8f7300963af407a835d1edd080e1bb8f7304063dc417a93fe840711540628f6b00ce049c7b3808f002e0fe43a18f81021e00c4236846b1efa3de4101888086ef049c7b38129021e00c419e8f810ae61d0c2eb846d08d63df47bc8881063a0dda2ebcf810aca049c7b3833d018a3dac09480310bae17047bb8377036a005c01991110bb311749d98f788baf19247c0457382523e040938f67036a023c00b80c51ed6019c2b283f908aa1d5c19e80310c92170483b83768acb009401581f501da372c07584671ef50dde7b68329865a0942062d4070189080e18a825082bf00c411640c5806208aa00bc0171f01014e194815e802f005c142810f0062014c233846d08d63dec7bb8f7d1ef2031411982e7281a080c7b284dd1b620ca68d2935a840700c400b8285018a08cc6e4812702560bfc17e8f7325625072062c0531eee11ac7bc837508da3df42338f7b002e032c0878033003a00940158dc90b82174c7bf83dd079a1e5491d80c5062a434c44080c1025e3d9a062c0530b8211ac7bc846d1efa3ddc00b8285021e00c40fa82511eda0a3c7b98355109e0b9c4728f6480a7005c1428025005600c40fa80eb00a609447b6828f1ee608b4101916e80a700ac1428025002e00cc00e80311b92434c029822d0183175c2ec405380660c54142810f03ea04ac09784b71eca4ecc7b38f790c9617047bb87930ac9005e1428f810c8e3dac1468f6d050a00c41288f8108d63de47bb837508da3df40128c7f1ef60a347b682891ede0a447b980cb018a03040878033003a00ac18a90d306523d9c28b88810e821d1c94183f306ee3dd42b98f6903c2005c01f8ebd1c2e014c3fc4c7f9f0207d42338c7ea84307d40b2541f82ca3d927ebc2cd1fae3fa2a0ec28f1ed9506e1959152a5ab0a6496a42b38122095415954178f6a12126e5c0f70bf907d67bb81f51b9520fe0208f7490570f5c6e941f5907e3dec22c81f51ed6012c0df81c503863af47b38f7d1ee603dc26e882a907f20fc75e83fd107e3af406980889b9707047b2483f907e3dfc07380d323ed20fe0fa8f6b282e07047b281c51efa070c7b98f7705d6170c1f084dd107e00546e5541983f20942a0bc1c51efa11847bb540f81ea17f60258ebc83eb07d4a0385fca35f50147b941f59f023d9407281f504560b9c7bb804b1d7a3dc40df81c503863d9c8d78f7d1ee6503c6d841f583d607cc7b681f5037e070c7b383331ee63dc418e8361282b3db47b48f6f04f60954574540f8e5a1cd49479333281e077c0f581f31ed23db4417825506c23dbaa07c22d0b82174c7bb8f7f08c20f8426e83d0a3ef0fec8fb45fd81ca17f4115540b853602447b6540981ee4cfa926c1091edd490e1ef941280970bb47bf8e0703323dec7b48f770096502a781c2a31f01) (q (ReplayFast.packedGroup 6 0x6fc96243c7859635821bbd1a70ac50cce072822c863f101c437851c86374f0c90643198c5a17a42c4864f1016167a002c06f00090be61d183b709a24a7a17bc2c9027e3a3215ac62522390ace31d85bc856312a45f441f583ea2dbc121c5510bc508ee1c384051c4108ce1a082c102ae20a210fc23905820d0419a832083eb1a745b141f3894a0e4c29884bc839f08247e4416b841e052c17140ed8c7a0182065c101016901fe33f902e80e718f4839405388b606f43d2404b854a48ba00bc4391ffd003e090935c800f116c07984230a2e05fc3a3874307e61c4420680070145003600690a104ba41aa006c26304b24192005d37123e1000e21d886b0912335a000c001000604247b7828b1ee60a1c7b68f8105123dac065816b1eca012c75e8f7700161bfc4f184d509ba15cc7be400b800604247b78f7700020a2c7b982891ed61ec48b74001800201fc7bb400180a6000c926800301da012c75e806302d63d947b981b900164a1c95d87a50dfe00047b582eb110a090c0fa807324863dda000c00102d63d947b981b900963af4031800301da002c3d286ff01aa1e840068f68801700040b58f651ee6002c7b582eb1125002ea0580019ee600047b5800f039e3dd400b80911eda07cc0498f79000603449b48f6900160b9c0b58f65001a1bfc92990a309aa3ddc6d88f7d043b15e42ae400d801a000a0e7c003249a003c0488f6d000648040e79235043a49620e7c04b1d7a1bfc7148f7f06324962007c16b1eca06e400180ed00963af403187a50dfe07d40e7800f1ee908767bb85c1040507d69008002839f05ac7b281b900963af4031800301da1e9437f80d1019e005c6e48f7105e20be40028f69001b1ec47bb400583d63c72000c2e702d63d947b981b9000603b40258ebd240204247b78f7707be0014000800d1bda4d5a0b5c00302123ddc7b782331ed60a2415984d503ea1bfc91a923f02d608740e7821f002a0f3a10ec2b309aa07d437f923502d63dbc1198f6b051248fc00b8f7b08b20f2c00a821d05ce1c7a0b5c1f50dfe08cc7b582b309aa012c75e83df1ef6073c276816b1ef907d600b81f502c63dbc1198f6b05661354173831b0512012c75e800308c24804a0692430486001c6fc875a8467005c0fa940702c505ae23092350006012c75e83d107be48020aac5c107a1000e0018f76801f01041f294128007005c0fa800f0192000a029c3591ee1003e0aa8f7b00963af4a08940f00a63dac14481cf063e08ca001c0031ba2000c036800f08ba11847bc816b1ef9003e0aa8f7b2822014c7b58289281e003c0e7c5c3046505ae0aa8f7b08ca012c75e81f524ce05ac1ea83db0aea500c24c416b82aa3deca0880531ed6012c75e8f81039e0a7c2e18f6d20ee1d6c91f93330dfe0f3c0039356800705547bd941100a63dac144804b1d7a503c7b28f7102d617047c081cf07c20c7c2308f7d04764ff417590170eae48fc8d186ff2146000c9ab423b82aa3dec26a871682d73e040aa8f7b2822014c7b5828900963af40e784670b86230c41a88331ef23df42bd823b1eda41dc91f86ff1c523dd41f8842f09310556a0880531ed60a240258ebd281e07d40aa83df08b23e0437285c102d63db404c829f01d601b47b282b11096001603187a5250e4cfc9e786ff257600149a7815704390ac60dc82f71ee505ae0298f6b00963af4a08828908b2503c1ef86e50b823e040aa801702d63dcc15282b505ee3d946f480971ece06dc15842f783760f1a15ac0531ed60794048845900963af41ef94110512503c031801703ea1e9494393cf0dfe4aec26a934f043a055ca0f416b80a63dac0f2809108b2012c75e83df28220a24a078063002e07d415a9287279e4aec26a816b04390ad622c804b1d7a0f7ca0880531ed60a2400b81f503723d9415a821d0eb648fc37f9357000e059426a8df8856b06e41bb40539e06014a10cc3e91679014e0298f7b00de0864119c1cf1f0108660fa887901d6119c7c0405380de50440258ebd03ea135c7bf887907d203ac15a8f771f020864236846b04663df47bc82e706660bdc26e805326b6000c999870924850ad67bf8f770b82012c75e94110c9a503c7c0846b1ef205ec3cd876d056a0adc7b6825306e5135e18c8f77282207d411682192089126e24d815f093e103e31e870286ef0b9ca008f6482d70b9c175816a86930a6c8f8828083ef07dc116431f87c21b9218dc4ed1ef90ace00b942085634cdc7be420388b20f5c6d341559eee3dac0aa8f6905623e020aac28900d2372c22a80d7002e07d47c0846b08da3de47be809306ea50340aa939725fe1e9494385c324361bfc9418f7f0796464417382031c1a3af20aac01703ea06ec7b2804b02aa3af49ad879b2666486c384831f04050ac615480e903ea3bbc1a48ebc84333e042358f7908da3df4a0683750126077c0348dcb08aa005c0fa8dc7043207ac0f98f691eda0a1c12a837705664bfc94384df0c9a1d8c941917507960f3430c919109b6135c26e86631eca0c6c15843779e360cce0dd81bd1c690c7e1738162839f3dfc0c0c10b08ce47da0afc49b0a72127a0aac01703ea3742062c10d25a9005e7bb801700ff118422c81ce802f009401581f506663df40af8f8108da03ac9008f7700fe3daca06802b004a3e041998f7d0f0a3dbc0258ebd0de2) (ReplayFast.packedGroup 6 0x496c6c9438187024c0a49ec63d09111f1654e8aab153e1acc7204761a62a0b7a18dc31b00e11d26298874884ab1a9c40f92151a6e095430e4731888a38f2396c52d1f851c966bb854b1a9508fe0f2828d047d1c8e7828f2e8e3305b449e47059ed22aa42978cf682bb20ac71c8e0e825306e4175815d0251186e04c87c4895b023c63a4427807e25221a4d0631f2609648344287884e107c30d4267871e43920f7c5350a622a42096ceeb0a6614c455540c386722e7a050d0bb1f760964868400b85be0b248f0871f01864bdc7ec90210016028486091e105ca0b7c38281ef04a609b478d90a920a20d0c79b846d025a1d84844822b054643e2096c0f5050e43548f990890ed61cc2050c00b01864a44172400b85ca3f647d380432042044406192f70016094c16f82c9032241440cb812d218203c4050412d81864bdc00582df0592064482891e104a6408413a8267069212b4854908906ba1d8486a400b9fb23e9c02190210222030c09690c100164224256835d21aa385439692230272065c82881bf0e3112b60bb846c825b030c97b82a9025a07b491284ad01aa03940ee86e106d11c6670e82de825b3e9c7ec80c325ee42a438c819720a2064409682de8e3309640788fd90086408408880a181421c3c3938139033211b2382c0c300ae3c82061cdd9018501f61ed807c81873df423682df05920b9433b91e1032a3f640ec81d302c64084088871920a206847d3804302721c8c39380c324a61c3c3828dd91e6e1c940778f811d1e028486a825327ca3dfc26a93bd0a1137660cc82e48e330b9438c81991e6d1c667ec811105ca47840ca803d02721c8c061925302361c147c090d50e323764844829b21513e061ae90c10e6247cc8444f7f83de017c10b90e90b660f8487b47259f4e3cdc0778fd9008606541ea871f1e6e3f64810846d02221c927bec2df23c20b2438f4f7b81220a1c943410d821a127a03ecdd3008201f2759ceb327a24d6a5dfcbbf1a0218dc5f54bbf8c6a18cc5df4f798c6a1e7e3198aec87d746cc3cf83ea9eef48549104f758cfa18b49b743238eee1f34191866122ad3dae7b5881e9ee711ec32943bd80360ef27b8cd2f0c5233827b7c16102611df63be93a49edb065c4a2407b87aa01ea7b5c7b91dbd3da6296853515ad3d9e8a692329ecb337c3128ce09e4f19d41679206989b31143138c4c9e473c8c5188627146d3c8e3168625145d0a3e148828f20f9177633586710cee50620fcc6750cd619c433b81f912aa20f42ee4f1b825a064278bc34125d93c2e1a091d698ff18cc63f4129852204a2781c68d1e2d26061ee89809ddf189430e4ebd8a4e4a2a3b4c6b90ed125160da89449d671174977440f8a72103a415c4591055158e34e85629d5709b48ec4e978a7a3c2a74ad239243d3a3e07793a8908b00ec422474388d64e721fec1a70e8502161fe80848e8b067c3a24e6b811a4e8a733c10127cd391e017921c8e931a143a44e418cfe3a5271ac2cf224d38a631391ea9c1b189490b41e980ca07a26fcc68d238137b6298924a885714942154cbb859a3fa2659ccb30a9632ea6f4c0fd1c79079e07e81e69ba3016c8ee415b8366056a0e5c259277106960e58121034a063214fc29f1ca11ba633486e891fb23f48744dcb874e1122150c2a10461372629683931d1d331666291e69b8f14b4450456582ae15926d8c1571b6137162a48eaa9b7704dc0b846038c0621721bbc1c506ed36c61a082c126a9198e31786629b5f163c96193730bb536b62958dba9b570b048e64da78cfe399a6b0c52902ea480a69bd20b0d4d32b61c38eb298ff14c479344f18cfe13c2612c13724d12fa631e8ff893c70ce431887808df314cc09b86f91d5d261e312903c927b023403180ef25f50c26184816291cb19f433f8cac918718dc9f648938c5a36ac74e488580ba36b218fc527063d07de1828307054207da440c5af0c1521ae1618c2490231944408856c90cb0b0440a484f87f6125a2aec3a7277d12e619c8337175911a6234855c871f12e41c78b4682f703cc01d904102f5212e00f803102990e3e1c784b9071a2cda41fc145027e0f1241cc05d1b9d12e625c838e817703f405d48358dc23fe2419c46109ba0f4a417c45f23f5202e9218459238d1fe602d8057035d1ec6031828924a11d860f28761105d0ad611c82b48f270494723477b8c3a1dec190476385864c0c7d747579cba0844159475184224a7a3a3c12103191d1609081bf03191d0e07e80b780aa02da3a0c21105f31b3c17c87179d2e0b8a358c54921d517b62f685e90be22cda2f6cb390bee2e12001c0030d6217b42fc85f31b0917b635885ed1b19103e332840e8bdb166c35885ec8e2b3c8c86083e521791c46018801d042d020e02880828de30cdc45346e59cba16ea331c47b0c9d18661c184188c2f3acc97b45fd8c4e416a289c1450a25176695c82e28baf261c2dd45c7872604621d9c3b305d117162c7860123d115ee9cc936c8aeb083c0a282e28ae719742998e668acb4bd40b78739104d158e2ca85da88130b0c186836908120c0a2aec37b2765144e1078e8a89e314cc09b8e6689b72fd45f2847b177d135e04d8469245112f62a3915a801b00347d08f9504aa3e6a24cc6cb06d11226249917a88db40847ec816d1e6d119669b854b1ab510ee69d8d5e879f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9426c906b09f6424a854c143006d428625284f0a1272d9435284d9214241ac52589b50df31be484950a393c62bda850c1d920d5424e2808b56a0d741ac5bd5077844e4c42835d06b16e141ce296852b19b941ae2a485e29be71a7c165834b1be63bc2834c11f060d38d671a92e0a0cb0d4c0754fa58a96178a64dc4d920c92fce25a8bf2952b20748a6881f242a41b418886d6951f04840a6487f9f4a2a3c54a41ef90fe07bc64d5065a05e2cdc97a881d229a207c90a868320ca394c19e86d6a0cb08d48368b3a86470cdc1a08cc90a9205d41918840a0c7070c8fa81dca0b70ce47ad4cb5866a3d6a659ccb30a92154465a504582ae4d521c5c54907151bd60ab85510de940be8178b3ea08305d429492aaa05f136458187731631147e11c851e9d47133416f46218472188228fc407095205d4751851e9fd314bc3544fd9973e203a704c1751c113f260ab90249f871fa43ed906c9f5f12bc5f94fa58a5214d464f4fa38992050c7d14a8f8a4e2a3a7d1c3c50cf13e862698f7f096612c41078209006d174e70a82de8b9b174c2e693da9f3b07040b44eb38a2e3aca793cf271f373e6c211841f1f453e6e86f84291f493c9e7d390f1084a43820d7d30b035d3c760a492f68f93148c3e44f1b85aa295a76ec26315d53ab642582e2973f06343a387111d1500460088b9e8c37004430d4a9f80222a7a6e8c0111ba139be0088f268ea300443a8474180221d02372c0110dc9176600885d88eaf00443ab44d78022135a3c9c0110f250f1600883c497e700445f9483f802220fa17cc01105f11d8e00887629cbb004478e4e5780224da2062c0110189012e008804a9c93004496d4e478022397271fc0112661375e008922c9b9b0044932478580221e126e0c011258131fe00892ea97d30044898486b802221aa4adc0111bad248600892b8923f0044950491b80224a7a277c01109dd24260088e569207004488748ed802239ba470c0111205234e0088dc0919b00449e048c78022391a460c011237922ee0088e3e916700446e648af802245aa455c01122d903ae00880ea806f004401b48a38022450244fc011228d226e96b8304912f1a1c724489197d2397a445c335114d21fe2998531151d21ee0ff87e08e6f08e43bd465d85ea4e4232dc5f50d820e4c42c865b0cba23b439b48738c7a3aa208cc5310726372432d865d11da046242ccc7f12b5214e37b862d269219422e4c6890d510f0e20383c2872b31fc4704135817a015402b8e8a81c707fc0998e8a804f18e48bd40258022051495f4019823e0592008c0270626009c00c8025002213f448f40118022009c09a88b31242009600c8024805317a49ba4025804e13fc45540198032135401385030a0a038a00cc019004a22cc4608026804b141c0134019872a004448d84a51236216401386df0052009400c81d90afe053443d86d125ee188c484856d866e13c21cac4d5072911b61ed9092872b009c071c135269a22ca06fc58d0b9103461b6839480db12946d3406b842218ec43f4027a54a01ac469802708e201b41868891228a209c3f288b301a2148c45740d18ae222ca036c06b004e037c06883f100da3c640ee406d804e01ac45988d308e2228c285852b01c622448a288270fca15c2035c583004f01ac95288d300da009c201850109f60e1c45188ab2296207c3dc8f1b03b221ca013c06d11a64a941ea80271176226c236889f115e233446384c5880e1c4a236c02900df18e43944027a54a234c03685e70dc200a400c80270b362334316806f0a721b44463863d0b16222c10b936d1dba09548b0406f919a179c44f846d00de0c3476e8f85118d01be23681d900de21cc90991cf0a6a07fc40f8f752342225a236c3930a02228a037c68125963b72036c8d3254a01b4186889110a6451440e87c300de13dc7cd406f91a601bc036830d1122451440f87b9070e228c09e88ae80db4a9403783871166234c03684f701c6228c448852b228a207c41387b90fca131409982df0ada1514756406da54a01bc459806d00d6214c28583a5099e227c236847b119901be952806b0806179c45988d300de13dc4559329104e1f949c688ae9f3722ac6fc88ae80df142c45188d3254a01ac03784029dbb1a24448406f8bce01ba071c30d1f3501be45980e301be158476e806f25ea22bc40e914d1122478c6648341112d3e6e9a5806e9eff3dfc1714f998292395433b93bc9f1b468c4984ead80da4c3a374c68f06823ab2037c02900de01b418686e91f193e561ad86d09b9718e46e54f938d1a4a5a7c0c14d05c53dfe33b84d2918304d42a388ae91372304300889a9efb18948b24f698cee39527aac0b30c7a0a0a47bc62b11ed3cbe05f80789b9318cc6e44f1b8a6646ca78cc1490c2a4ef2782c62722553bae312864e9cb314a49b74e418b1217a42cf4e39866a0cdc53446af8d5e3d7488b91229c2b19d433586710cee178472c8f1894af017c7084981866a0cdc52b46af8d5e26047aa4dd9874e4fda6c9c12f23710a1e143864e9a6f164c0f585b8958b108c40243c39d3a0f0c6c84abb958a154455d44e189c23e9c07c8f9c89c303c407990c089b3136492284e1171113665cb84d9167d34ae214804707ae0db410193e9072d0f1e1e3941a99ef19f433f8d2a98eb024404680931f312e7e8a084d2953f) (ReplayFast.packedGroup 6 0x424e35991a4a0bb1a749614fd1969614d45274107a40e041c5aa44c1898217ca310c2c10c4130ae343868918553d460a190928bf746bc13e44c1844e1a942f384c10bf64f2c64d4f45841a228a4a0c3b7074600da2fdc5fb20ba130411386a51936250458cc1d90a1d25060a4858f044e21e425793bd173a247c8c88b1911ad17ee2f3905d0982089c3528c9b128221fc2608f450bf61a2490688a69e8b2bac19c8a3e8bf7130490b457d8c7a376a260c57d0bf6417411385e7098213d44a08b1517262d344dd8b6b1b122dda677ccef1552149c5664cef8a6a14a467749418b1e3f422bec5e709824f2c4a080610bce130482e858f1fa217ec33d8b81169a2bf490e857c928317ec2f384c120ba163c7e88bbb044e2c545c08b4d15fa2cac29689408bf30e8c16390a8898317ec2fc8b888317062c2608f4507c63d42874d2d31e6e0f848744c158a6a14a460a505d8bce47ec9e5905d166241742fd8b5ca0bb41740ec86a50a214176113905d241a2bac5818a3f0d12477282ed21b03b217ec82e921b00c2179c8fd85fb243e089c911cafd162a2504595521b8bf6486c910c5330a4a2b3290dc5e723f617ec90d921f8c4644f4983521b8bf6486c90eca5106722bf290dc5fb044e24d458a520da41a334c3158bb0a42f089c581520d8c4a18c45d7520b8a6614c455452078a6614ac524451f8582147a816c0e5069e40b2901cb7f1652293c1918b74a4030cdc19a8a38a3f71a9426c51dd86724e3a8c8c5e71c29463e10885bea06b00447b8c5370a1d0e861d093f681ff0a0413e80ff016d3d96091814c9a0b0c2c2f7913e97df3d943178f7086170c2c5f74243848617bc9b08b928487090c6c786291a093f461d893f69b5f035c05a4bed847242b259ac63b0e050c2e312863117d90bce51b862b1391090e312862f1a05089e1858243044e14042f942279fa2090c43c82270d8e0b0c8c284b1096622bc81a42279fa2163c34f88790bce4cf498c85b7232217841d8822705e64772121cb351b5e463c2f78b7304862d9a8c7cb6b04862dda70dca510bde29326d7cb350be613ec1854b35966a0b0c7e8830b0d4a1b1c70d8daf230a1a7c2f391e9231e16d4114858f0c86445c2488646a31f179c67582e306fa463a70dc58f10f24db4435850c966b3f441858b351b5e386c5a8824316a5386e7e8830b166a179c6d790290b1e16dc1c38e1b23ef04f45b0934516852cd67e885e7260e21e42c785b7070e4f2c8c88b1910d647ec2fd8b31166a47dc59951fb96ee2d745b591f78a4a4d0a58cc6b925f21e748fb85fb15d62cec11c8b18a3ef49bc57e4daf8d3e179c6d78643258612449d651f596b217bc5ae51e98d3e4b0a8d2cb410a6a290a185d36d03320c2a8bac63b24e90c2e18691e1061646942f984f722ea34dc8b251759fa20c2c8d285f30756392c1068215028646cc92b90cd0931392e43c85e70b76175c2d6c59122e90c2e9b685ad234a1a9428585f31fa234dc10a820d058621e4350830b02c2462436391b29a6f0cf472545ada34a17cc7e886a510f24db40f5822d219a03a469b85ad11c24f14944850aa39b035471e4d37a34a179c2f98403061a46942f98fd11a6e0e9c8e6938b045934de8d285f31fa21a942f391e903d608b406a80e9093a18e49fb8d3723ea058428551f59fa2164443c88aea3d741742f78b7d0a562d6282ed05d170144fe89f8afc97df363c3158beea3d315742dd8593045a473606a80e9093917ce2f986a50c8117ce2fd85f3171d46967e885e70b1e46948f483ab0b7606647e891cd234a47a42f383ab080547a67e891cd234a36bc352850a9b5f163c34f88790bce4b0c113911711c236bc6685117a22e16ea179c41905e5469635291a50a1d448e7938b2ea06b163c34f88790bce16e467586c7076e0e8c81a9122a34b3f442c786a510f2179c161851111ae1b1c98c91a4a3bb163c1db9122a3b308a432351cd8bce3f448ec86a5239a40a424e8e1f0c8547662338642a3af042c24e51cd8b1e179c24b93f7238f0ec428851c5963a0cd45774751a1521d428e0d0a909a5424e2f3931910f216dc339866d0cce424a8dec5e72795449e8938070a36721e42f388e11c8e16da8d7ceed04fd46969b69371028622ba69bc6751a6d464604192fd0b7d34de3338d36a31322bc2c8886aa2eb164c8544d37860e0c1469b90cca2e347140914cfb99f6360a8b7c63326a145b601a8021042d337629a8cdc9fa712bc2794d599fa635628b5c5311a3d459699c8300a2b70b0c186936d27360c0a8abd36d0af6085a8a3c2c32625450617a8306a26314942988b42a257149c556512784823a5275aceb526ed448e4518e48a22f06642014d0d9a1a4b7a1d4c419075202c475c48c78042231a888d2d70dcd0bd616182f526760592179c07105e60202854c14b2151226e165889b0659443e4b2932f1559430634185230a9246d2849cdd109a53f4686086a51fa213ec26c4fd18d4a430484985f509b22e0427b8b5d0d06424c2fa8fd10a922dda860c6a502fa424c2fa90c10d4a136486a90930bea1a7c8878b2b05960d2c77892d72625443e84985f516d6129486089bb03b2294419b84f121d7189c5c950d58a022d72860d0930bea43045b550d3861a4e1a860d0930bea2e0485ed14b104e1f949c68b76a1772cac65a8afca127)) (q (ReplayFast.packedGroup 6 0x2992375c58b0dd5247e94a891e8dd712943758f049f9f344c1588d189ea3090c553885915653d3e34e86750bc92eae33b82d717553c7e33a866b0cee0e149d885e49ce34bd44298824984305ac7384a87950e308261fcbe31afa30fc10f8c8a9c370b6c0084d93a52a34de7cc921b1ca9333e41182c525ee050c7d74cad9a4214bc5594c1b83fe0b6c7e785a488d311a42794a7194e214cc2928a7494e3306c2948a70986b19dc5d5ce9707652e3e78f8d7496b329dc2948c3496933d3c5a443b3858e42a41d989209693402c6904aaf868236aa49ac80910824dfc328489f9a26055c50944c1a00a469429a8cf4848713041218935113e2d2431d85e7042216e42df8675070e0eac746813316b23d4455791f496b3089c2f78b1116b22abe3448aae969324d48de889f84861afc44f91f9066a2d247a88b930d122cac16291cf103e207490a914d216e2e3a5a4c4c1126a227c12191f90672386c19a82270bce17bc5888b27171a1a2403086e10a0236645ac8b49239e207c3e68bab1a6e1b9a5d5c17322b22dca44fd06b03b241ac11384c1126a464412186c10bce01846c991c511f2451440f87b9113e08346758cad05c5227e44f906a91f32c0419a8ae6913f130412189351b2601848e28227245e4644814858f10f2179c6c490d511f2227c01b8bab247207d440e87c3199e0cd44d18ae715e248645794ccf934e2c045909219163d227e814858f113e333a86ad029070e47dc3df8827247141ae1218f45044e130449a919120d614047178fdf02e63fc491286892052473c40f87cd21aa0ce44d186ab15e543565208a4f22b2291a835c227098224d42f386a51b2638bc6c4850a9fe3290c19c8aee9e8b480451e833915d1364e91790290b1e21e42f383ab267a392c367820d114600448548ccf9c9a0e125d5c6cf0d8e19e40918d92955f1b046674935926a2abc26081d91376294427d8b6b2296207c3dc88f121a924d655781d90bea2abc12186c1098224d43448a4b136a2eac5ab8137239e207c3dc8eaf09f62d925d5c4c10a022abe5d58aaf1ea130be568833917bd2e966178a8506722e92617c335066e29825e2c1a304f52eae5578b8123862dda557c5f520d5299e9a992d91fe1236e5578678917f22fc545833514cd22fe19b83391755090e113824311b617bc58882270982236c1218c2f0bde2f1445f850120522c1c582853109f648fa726c58f2492445a45fcc2f0982236c2f78bc50486089c33d8b0d162240a445f8b04985f090c46d89358bea089c5874243985e090c46d85f5126a39345bd4f1f8a5e2b6a773cb7b0a5e292a617c4c10a0230bc12188db0bea24d45ab85f50a562dea617c24311b630bc49a4a11942214cc4cf4c2f8bea2d5c29981d9149524d6121868911b617d49f78b86848724d42608c2f09ee0eac81488db0bde2f1412188791a0a1cb4113923e9c5f08347564935898230bc81482430f5a130446d85ef178a24d26c4d05d1e3e3b9a617c8db0bde13045e2824316fa1a2443c91eb114e0eac2978d051c352f163128b8d205245aa121c2430982140446d84c1126a2f1481484fb22622d444d68b5b168236245a94bc58bde47d42928b72950f34bc5e2821f18e1236e260822711b613dc6178e2f150e236c29f84c110f205247a286dd17ce43ae1d28fa09e8b49145c088a70a462dda717c879150e236c26083ab1a0b05247cc93bd042a3d124bfc9851c9e25fa46dca871a0a2d747a88689248a2e04295914511b6229c3118be721d602cc71784a71acd236e7a886890dba236c5a6524583b22a1a815c2732055341634184c11a0a40a412188a7169a14c45ae4d05a3ea3d4434482431a0a47ae8f588a69a0b3d4434484c10bce090c4538531169a0e9c9fb86390cda1ca244fc035113d2a1e9228d0509820eac725820d042a21e44518501150e089c27b8c2f0486229a543c5210e0a18e45434d05a48a090c26086831a0a386c8148cff114d34163419245048634149c791f49a0b491412184c1205233fc7e642438982179c92682431a0a08442ae524da0524f2c5dd524594a249149268501098149367a8868909822e042979145114e209c87587e509ee1c948f34ac1951608cc5604d61895215446b0524b8c46376c36e52458d0629445ae8533114e43ac5c4523f8cf61e04410914b114e1a245845239a2964514584522f842a1712916c531133148a67578d4a8f8b1acc3e28535241714a466c51fba3f629042938a46a3f714d42948b42a25744ac5598531154d44ae299853519bd1f1636086b322561f1267fd20b19fd45ae3129362a0e70cdc8204f51844e2c52617c6870d1230ba67fcce10a6a2ad266ecd351ab1061e3738e53030e4d7c0754ab1a3f62ac2615c68518551196232854919fd17ae59285eb164d2e9e839916b19e52ac666e8ab0950f3d442694a63950e298c19b8ba6950f0ce419a8a86a44b28ec19c8ae69fb346841628fd89f0300d40198021042e3e02752cea505bd487e0a48f1905be486e1d6839b1241485e16e82e5028a2482012c02505c5481e012892105bd274e4e9853313251cb63968b450a5e29028fdc5330a622a92800d00113a13f1e16e8fc705bd4776072824b235d3f1e3888fc69d5b0b1c7565149a292227a8d7c34f1ca546968028ad498274694609853514e14696299853114dd) (q (ReplayFast.packedGroup 6 0x170c87f442d84360c4c9058f0513722c4c6c58b68871b11e41c6842c8bef09bc19845f19e4e328a2cfc17917290fae5ec861082f305e45c9419da34e370a0bcc313033a13e40bc89fd196e0fac42e900d04363c146c58c0e87d724ac0ce86df06260fac9b693710af60b0c0ff80870992050c266808114ea1b4439f8ccd0b6200a466343eb95320fac661852f13fa0c4c36f84f9196e3c1460781571c06381439f91a71b86408485f8ca30a7a21cc5d783391dc905e618986df033a0fac0bc936d26e215ec161869b201a021c2648143099a02048cd86d10e7e16c48ab91790c16130453a87e312e105e618986df033a13e41f58f0502f2217435b86650cd61cfc16e82df03fe133426786d1175217c4565859f171e14bc2fb8a2b187a3f246a14acba2f22b2a2cfc3130dbe1adc33582dd033a0b7c33281430e7e21742cf8bc3901e40b40c64ba98c722b2e041849715962b5687b8f3707ce43822cfc31309f23c141f5859e8e7f492c5ec8c1c85db293c19b8b2882f30c4c36f819d09f23c141f582ed02f23fb439f4179978618b49258f2302f2352239fc2ed0d5a0674189873f0c162b5435c8823058a4bdc0b58fa295ab0bb41f5819d09f21f8c56a8c89066e2ea23f1c47d0bce15c470c87e28e7f0bb4189819d09f20fac39f82c523424bdc407902d0286063239fca891752469c6e1873e975335d456a8c891a8619f46b08d5c8e7f11f473f8db885db1ab418986df033a13e478283eb0bfe2ea45ec82ed010230742cf85210e7e130260ec6231bb62eea5ecd2d1099e1d025d4c6b9058a468497b85a90c2f132433c459f95120ddc30b8e831c0639e426e8b68833b482c5ad867f07d61b7c189922b195a167c2ff8a5b028e067462c8c0f153248349f14a5ba5a208443f7ca5b05c9067633f8cad028e2a2430b863114ca271c5d4819d17b1185e40c914d1b7230f46bd922d1911167e59d83eb0dbe0c4c91585e7170e32b431683910b3e1fbc8d0861703fe389a565c47d08f233d23f7cc1d066e2b543f78aca983b322464087ef8a9236b22cfc67f10261fbc1c8859f0cbe3c021f5c3eb172517c656d802915c10fae28183eb16b5103e23c918687d70c4c27e8c1d081e140c8958c2d07d61b7c63c806b0d6e2eec0a38a890cd617c416f4c79983a0c4c27e840f0a0644ac61683eb0dbe15fc176808126021b445dd8147151216c417285f18266369c25384a51a710fae6c18cfd1a92331c89885f108f20e341f54c2d8b363d4c30583b90bda4392207c503062614e420786390e06086c744440f8dbe0c4c30586b70cd6103c7e34c1d8a062d6c189885d0bfe2e1c189885d0bfe140c61683b90bce13f49058f051ea630747a985ff0a060ee427e85830af21ad48718c7919ce11e465b4c7989ba4372616c31310ba17fc5c3862d0a7219fc189885d0bfe140c90584fd0dbe0bb404091791f8e0b145448f2b241e31e461690411a71483e2528f2b0a664284780839113f93cae54c8f2b1595482e189936d26e20b0c34d8f91201a021c4258125023e02048a383070cf246ee2e790cc9d4b0e4c7525187871a0f241f54a9d9a3614a455a47d98fb21a9a080c3ed111e0ec429e863920c23ae402b801127e202d406b8101276646ea314c6c10c52482c54e4bb5976a14d42938a5e976b29642948bb49c93291c2928a429a2334442998abc982b29242948b6e94eb461c1e28e488ae715cc3544a6f982a29bc2938a74a28b483c8a24cad995a14ac2998ad4a46f0834008522d868248ca90fceaf19cd3a963f587b90b3e197c261471781320254140413d9dbe04f409983870e2d387670e8ea4a21f18ac8644d898c023622314c629221d1f1635e87c4a43741847bf83b71235480606a8328809b013470b8282a3f3084493c92d105ba0e741d7892092e7162c3f588150fc20afc4b951f7841217623a0c74124f208448358e8d20c20edc49042d185a247d6123899d866207243a348ed874222bc476499991c20aca1d9c3b305bd25964cc89650a5228124ccc99d265e26628f5c211075641aa61acc3505bd47265a5932f16e947162c788d6a3873c6494a83a317d146f676f8d66a35721644d541479c5e0b148d092f71fbe08545474141828e050472351a5a3e60a6c7294c7f90aa31fc0394a57a532052452b8f188bbb177413e51918a5e43222d1c625130e47bc96f85a30c9d45ae02a8a8e9ea33d4456d514ba2e20532647cc8f10b2318a8a2ccdf265e3462898cd830792331a504d1c902ae283406f8a089b8349e431d85b90cea370286ac5332459370691b8dc09ceb18ac9f645ad9cea223c2d683eca0d725743ab82b30cea05aa3a8d2790c764c6498685bf076e1d421d9c6770765326e3528c9a9123150444841cb81de072a476c3a111d9247e48f8d05a52a341282ed295243d402e300905c9c8318b472043a18b220e8267bc67b19ed3a5e2588e96a00b18b49ca47b180c646aa32ac0f50f6115ce32a85728d63148c3584f91858649aa6dbc6251b6d202e1ef880a82f7108c0bd4007836e001a28cc5270a31088e0dc8222989b02747c84c43a2124d923a0d2790e811d5e93c875681bf1a4406f4be997d2485a5e1cc4d0c5a18946214a8186722f0a52dc05d1ba9030e52d83370185296e540833514b53c169c9926d02cd2a267828339066a2a22782cba9066e) (ReplayFast.packedGroup 6 0x248a4fac5b313b1097682f8f9704ba41f24f4d203162523f686b902305d6422a146c28d052242ba236c46d11f9271e61586a88a1b090c5ca4179946e18c44e34125824a05e428649e79e4e2d2a4f0cf27182d276665e83be93a70cdc6b049d1a3e247cc1b449bfa3e247cc36948db806600840a64445856618ec22287028e633d1486445dd82660b5c46d4445a6460164222873127e637dc06a85dc933f035407281dc93373d1435449958532177a4c9c5950bbe4ec41c24971857a387c2ef495985861a7c181835305861a7c8a04943821224d69bd81dc91fb23f478a491b854a4b3a47ecf1107ae3c4a473cb331f262cda236c46d07ca0f7c848446d88da4262000c03d00760002357cecb1da20f5c766418b83161aba472c3e507b640da45bce9506d1220602e805f05c90f9e1f383e507d23eca1f3cfbb07ce3ec243ad06306d1167e23e859e90e3335c3128ccb0c7e112c3468f771269219609280870a1e160c1ee4779861a208c43a473b8ce619a48a443c9937a2db458b83c902ae40ea1e4cb6d07922e42386c53705b616c4269866f0e050f7609280870a1e14dc38680830e760f743bc86ae8f7b1a8c9a3477990f21364725820d042a386a1eec53701061de43aa890f07ba1eaa3bcc6e10a6e1b44267877907460edc2da84268ef314dc04184d90af23d845b6855116f11c661ef90cf1fd63edc81d910b05161c62041d2a301064bf47bf473b8e1a183c308850f0e761de448787a907ae1eaa3bcc5370dc21b4403785b11efe132416b85d1172e2d3c23c91251ebe0f6c88c473b87460edc2d98737899e109a386c50f0b060e44386843a87c72b5439b83e907c63cc239bcf3b07ca4392386c50f0dc214dc1c880810da218442d785cc8c2f35342a88d68887743a421d45cd91fa22dc6cb8f368767133c1cf83b2884f0c3448d8e8b10e90e46951808305c9021e28184270a06021c06cce1f26a60772043c50306260e4436f8697010e0da408481dd01b21732043c313010e0e4610d8b330dbe0c4c1c8836906ee042487e81dd21de070426e902687230e441898f05204e0ddc87e856d89ba43ba213c6df0626109c34b856d06d204240ee80d926a617360e08389228e4f4c76b456d8626109c043c69710ba021c040840f20c64dc4161835305ea0c1c26485cd0b9e4f62213c6df0626109c1b491a7021204340ee808921d2039415e8bd90c1610ee79d90f707be43b2213c21b0626109c8d092f70106133c47344278722418a207c823058a4bdc1c48616877734ec21d439186264db4161869b06a20d4c9239140871b19d41c243898cea16542cb8321a1520b7a092c509024a14320f4cb1702ae2db20f2cd1502ae308a0a3cb4f080e2de2092c313241604940a3885d10ae086c33590ff05ba43bc3a69309211d051e0928b330dc20c4c39d81250bce051c2ff80871662020431281e5058a4bdc7e3813322ba07bc757868d0f7224d20f2c6e10626482c39d8125028e17fc59884a50bce23940f2862503d229b42b68bf683d31b84189920b0e7604940a385ff1662179c47281e50c4a1a5449a877910c9079631289f513f61a344b84147824a0c4c9058f050ace086c74490270642182c0438e2f14b601bc79e822f028e423c12781d50afe160c2bc80bb215a387475490f921fa3eb40f2828d20ae22042d8845b01ee00ec0f490e720de0e24213432193e6302c0ab8ca8824b0c4c092885d10ae086c332866b05ba0b7c041805b029a00cc47383bb00de2212092c313064217fc0438081024a0b148d092f71f8e016c0a68121066209bc38641258626482c39d86e113d20c8434b85ff010e049433f85e70c4a3c141c68391126a1fac4ac8c771a2230a49f18abc87231a3c83c87c114e50e3604380810c4a1b84252838d22ba21c40ab8c131eb230042b68a76871b129431285831286055c5388f591329049604085e70dc20e3416291a125ee20e402d814d024a1744473438d8c4a0e344cd89d513c21a3c19b93bb12690e36252838d13b2274c7ac438d894a19fc3128695072228444cf93e313cd0c8639d86e113d2179c189920b1e0a086c3058e2f14b6051c12781db011202040378321071a2c2439b833d06d20af40748ddf068243e423c8c5e871b409c0ab87bd14d62fb452a43218cfe189486a838d0642266c9f189e086434354190840e871b19fc4c989d1071a26fa190c341064127a6189920b135a3c142bc8b5113d2055c58349e9a04615445a9499594ee2e948504737963e3d14160862516ce1cdc57847bd91e21ef43f980df16211de63dc88f086430c844c7440f93be103c4f44321866e0b044d18239064240443bc87bb0fea28223e0c533026e1f021c8c67f0c4a162c1c88f591b3614cc160899490e30ee41c7901c8e6f163439b473b8e762daa3e0c3911dd221c239dca5124162d744dd88f1026e1f0439d8a7c810f4a8c04382e494fb05bc0ab8b1493fb18f409d46078006181c87f49738a6614945674971894a25cc49a486594da2a4c5488a7d11ca2a5c34784a50b16219449a443b9a8a154421d48b7a26a0f5c79846cd995e304462d88b71761194e07492a68b3f1b34329442d885a167a439c2dd05be016c8be45f7a5ee468416287470bee3f623f1c3ab0c0248bc99e8ceb0d9e0b6c91b442d972a0c4c30184ff0a0a10b239fd0ef211e)))) (q (q (ReplayFast.packedGroup 6 0x183c09287790c2209240a886cf24360b5c36385a70296228c33c85d50d02143c4ae90a9070a17442d693fb017a04cc2e085e7061a059c1c886a7104e1ce42c1846d081e0d841ac8579051a0dac35784cd02e20bac800436b87b60f94892428d86b2059c207836b02660a3470983150446441a146c359081e0abc9798e3b049e105c735828d08aa138479f8f4b02e20bac4ea44e19c6e4a1c94192bb09c20bac80b44e1a20620cc88044cd9e820f5c7a142498492021c18981250ef20b6c81a8215003a10b609280870626143c29b84d9061a0b6c269873b02ce086c1ee89a91fee410c0b68f6287bb021c189850f073f160c0c5439190ca10b2124c08706260494308870d0a1d021e1c8808682a74b5c18040c1941a28b423c8a06810f16049b682e5024a030412f82dd02a617e404385370ce21c0c0a582c705760e7c31f4153810e04942c082dd0b06030417291ff0a0619d49b685370bf6049404385810dc219048d082e50b0603048ff83690a064db430885ad0ca6105c891858126da021c370864106d2468409282dd0af20304281860f0c2216b41728e130ce2194c20b891b0b82179c8ff82c7049e39ac19e85830c2a14dc3818623057e138438a83dd0cf61a0c7a289e7099a1a9c354882920de423c87e881f104225940a9912d0491190606080870b024db409282dd0b06140c33a867105ca14dc6ff86410bf716ec2fd46418182021c2c0936d2342076c15e829901d2049416e857905ca0d743388dff0b06140c30885ad082e19044338f9b21f1190606080870b02468409282dd0a0618442d685e70ce214dc38186230c8222fc67790c9172d19060438581024a0b742f386710b060aa429b87030c4640f41ee4615810e160416e86770ce219ac9b686e10bef4f4c9ee83688bc32774787440f9dee239420745ab99362cfa2c0c1250182021c2c0805f0a6e133c9b882df04be19c449083b30e060e8c31f425f9046097a2c0c5e1024a17dc2c080870a6e1854264850301821b848ff82d913a217ec43883e30c821d5438185ab24f521c606080870dc2049429b85fb004e0f8c2ef912327620a6415283688bf71b8426c87550e06062c64d8cd510e232e22fbc581024a021c29b86150992140c06082d90bc217dc2fd86978436062c32090fe8c0f203492b83688bf7163c8c286c70b6d17de281939b12b2086c30345e18b06021a2c0c125010e140c06085370c2a47fc2c185808ba7288c2a88a288b0318442cd85b10c1e1c0c2e087a9121e1d7c69587aa899b3c9c58244999fca272c5ee8b9b175a2f945e98e0914d1103e2c08ef887d7208c43e40d98c2208dc4ca897081830494060936d05ba4684172867101b20fac37085372602182c504902f099e160c1f143eb97b2143c3058a0881b3049406082e505ba0b1c33891a126da021c370915d0a060fac0fc80d906430ff413d40d98cea19ac5fe85e0810f143c04381248183049406c80c1042207fc305850300061d547538275024a160c19081250c16140c0018499067a062c47343218c16140c267858326e24bdc21d902e81b303041078209042207fc092860b0642026c15d837b0a1e036436f86230c7a125c0c58029966e2ce40148b3c86430304108860b0642049428780d9201a12640e185f720c5036628780d90cca215a190c1250422030430582750482036628788571d5219ac75140c1824a030406c820f0412026c15d803306f6228c28186e104220fac26c87551d4e1d8c13a849913a2177c152899281b303040928209041e026c15d837b06424a4406c4321824a0824107809b05760dec20786c70932070c36786968577248419040d985720824107809b114603649b882df05d22ff478f841881b30aec13a8209013642a406c84970a1e133475487ab0f52243c92e83d71966244206cc53d2229030651c820f0412084409280c10bf61b1c31e83bd2742228c3b180d90a06133c30885d291cf239c59d40d9947203042fd863d0d960494363820f04224e8410483bd11461d8c4e883890a1e036476b4a0d88ee11f450645fb8412049453686e11d4e0da4338923d05be02546f4839f21511346268839f229e42a2060ca39042204942fd86c70d9e12640e18697024a1b3c30a849903861b1c28185830c2213642fb80c08c2b185426940c189920b640608a7187c640ba060c959018243fa34bc20f0412077406783891f42228c16c86790d2e143a2fdca390412049453886e10a6e3a9c1b48835247a03f414e85fb0b061122538ca3914db0824207c1250a1e1b7c34b8369133e469c0e188bb04fe48f4207829c9473084409282751472217426c87551d4e143a535c53d08a128e613a8211024a184451c84cf09960b7c3388ea894734a4409282750576084430886970a0628e422593b50ab629ac120840f06ba3c9c43383dd87ba10b2535d371099a3aa491e80709473125c24f853d08a203741d949d7a8124cfc0778fa690cf302462989d710cd170e84785c321dd275e64f8551193927564ea855113ad284636f8ed727b22ff41b449dda10a0f7c844465d8cba44424e0c18b205d265e4ff89c1132e277450086310de1282618989fba7f2215a3e0c7c11345242e16b805d1f020efa3e0caf715f628e43e08aee91bf19ac7e3489d80b6466c33c8dd10b22085a43ec92b1232242c46f887d113a) (q (ReplayFast.packedGroup 6 0x25143ce41e1801a36f41068215051a0b543bc81471399000e18980030a21054610681478b1e04a2001c147001a0c4c1ac8365234e30140f080030422037c0c585b5278a132c368400383c20034186899f0f42469c6028359028e0b6c189800301860e1c9d0871f02a107be6fe80c283c30034186899f0f42469c0a38ec682a30edc64d8ccb197e33541e18ca6828f0c4c288800d1b7a08542d985a9041a0b6c16a877906260a3400886c911ae183a094cd4117e600da06fcb3f0be6037a061c60d092e0baa006c28d02a21b84094800d0a7201bc31c85ad1ff219bc332866d0ce23ab42de82e3076a053408f846900e20a743b4400d82520544189830d051a030c00684f505c63a2c2eb8ead0ce219ac33a84451776093c47f836b0a1a090c0968f45028e2c5c5cb8b2d0682195a006c12901860544189828d09ea3ab48d885bf19d616ec311863b21260ff410d861903fa093c006850d0be6051c57f8fb9189a42e2006c00d0721030e0a88313061a0a34307869d01860b8c33b81e0818704a418981510c1e163c146869d09ea3ab42f3830d02660b5c8d885bd27f6188c36386791eca128c02a81fd049e160c1a381ef16060f740618a9b097213c465840c3a1921a2493480c2868f0d1c760834907ca0f7c86390b1040241c21a4cec11e52205c100834887bb273c4f98a010d1249a2094c151061a0a3409482e30cee19ac0f0c2c90e3e49fa094c28d02a213d4189861109b21d54370812922ba0c34485858323fe136430885ab0f8207841f383dd07ca41d413190ca87bb41ec13190d083c33c2479682631da504a6189861109b20544186828d09aa13d41dc840f05c60b241ac871f02520a6c1c783dc82530ee41c78f4d20ea40c484a8fe3220a07840b68128881f0a340a884f507720c4c308830d0b062704124c35904910f767a690752196080485a43918e622bfa0a8c31302a20e442d68510872305443bc831307220f6e1718bab0a210e461c8831327010e46189830d033a0e420a8c77906260c340a882e31d160b24163851105f240bc1ac91a70e3e1bb411583c98c2213641dbc39f1eba44348688ff3207e123484e42f985f2486a1cfc39f08ee11f45a6439f970211e45a241d18cd63d3c0e88fd282a31de4189830d051a0b5c8d38c050a224e044ae814b072217ec30781510d8e3eba1c8c61105d50dae006834795fe2ed439842eb831616aa146c083051a0c4c175834703b214221a3d29507663c62175c08303b2020c14686df0626142429f81491e324a648e18f1d05be4e8433886d103ae36540d7428d9632020a137c54106ca45e2092c4970822370a050c30d27362562043c53f0a820ee2041c125010e0c4c0508f71010508ae4cf822a84931d1437341fd858a07a67ef91dd0e8d05c60f489bc814307f40b880a1024a021c1868249062616ac98683b101be090c59f40dfa41a037a0fec171049200d400f808706260494308820d0e6d05c60508249058e00c40438313061a05c40fe820d03da40bc111c331235e06320fec087061a00c400f877906261b942d5417184920b1c04383130c2208342c9860f024a16f43639347061a4fec0508035003e109c34085ad0bce483459f850f03aa1d1c1ed40df965e2bac59f8a3f0a6a036619c90c8814304941248171041a07f46da853d070e021c189861109b21d540f68209061a131c1ee919b0c4610f421b844707221a0463a86a7103e1fac60d84d90c2207b40f5803102ce077c00f80df15ee2e245b289b5161e170406c80a102ae120423a900f203247bc1a392b683fb05c40438313049208343088031085905c60928087049200d400f8427099e021c189850f073e021c1898611072204942d68249003e183c9fd81510d8e188c2e085a70bce00d4213830d00620b1c28784c9268e174434085d503fa059c0b883150b06059c236840f044647ba0b8c6a7104e1ce4410881f0cf604cc7a292110d52472453789650b060bac1b581708493021c189830d04de16ac0928087049209bc1db805f05b60a3418983b1042216d405e83c907b9140e4ff89f108f627e21e4c8370eba1d7c3b387550486065c54d43b7824a021c3bc8313061a25744a085aa84df04941e480870ef2092402f88a309960a3418983b709b21d541ee862305aa085c31e8c210d020e44353881f0fd6306c40e914d104a1bdc18693a102ce0abc28786e1088209bc72b8c7504a6140a119cc91146231141198d4a8a07140c5c343c9824a021c124828d06260edc26c8755099e0f74171830d12ba059c1c383131c2a0f2430a8c2b0d4d185631180df904a1fcc40f87eb01be4c1474e8b8c81bf2e145c48b6501be2e1a1dbc3b704860e421dbc249024a021c1d183b70ef242a421385b5051a1d541eec0870626049428784cb0e050a363bc83130c220edc2d983a32152109a124c0870ef20c4c18681250492257414685fb07b916062c08a508bf7175c0a586e487bb0f742d545818cf62ddc72c8b2a8a6f14d482d43dd851a0f72281c5a31711138633b84b121520b8a266c34105821bd2146c12504922574043877906260c342f386110c1e05442d693fb0b4e188c36386cf2436052c16b88a30cf21a041468b3f0a1e07540c683da85d7441c81982eb212d0f6e353881d0f864bcc43f86a9132e26045fb8c551bf2315a146c0870626) (ReplayFast.packedGroup 6 0x1ae0028003051a07540a3806b05be19dc335927e80d7000c002825f00160a3416c805b00d601bc0a884f52362160c27e860f0d2d01ae27a8fc680530ee4133400b80060b9416e866b0cee0014146873d24fd0016001808100060a34014869909f2215c00293710af60b0c4258f6510e64c5c8dd8306800b000c14680290d32215c27c800514b6002c44089f50fdd002e00180290dbe001414684f914b63b14455800b0c721a6442b92cd0b52057c33c4005800600a414680050d32238a002c003051a00a434c885709f2002c2ff826f0c7a09e416f82dd1072212c107806b025200142ca9199033a08b437942798052000c14686990dbe19dc2fb826f059219dc34c86df1e9e469c9638a6705720da2137c69910ae17fc36f84f91f8e057e162894310e900a6014851080d702540af914e805300a49b6826f0412002c31e828d0d420b0c9b884af0a7a050c268931f033a01aa137c28d005215ec9b8936d00161a841618511095e050c8cd889d111e085a0afc09b019e03740af844a845b03f422541ef9c7212e4546418b95be35a46499073188d0436153810c8053144400580031d8a30d4001800b00523b14307814311da000c00580290b56183c0ce83b3031501ae8cd889d1cba19e46e8863d07061122014c53d051a12bc34e8029233601ac3088e1505be235c0a58389042e18f48a7406b9d0a0b648e2402985ba16b4151400b80060a34005936d26e215ec16186a100521b7c27c900d1eca21cc18385cf0c0d00a6288849700164db414681ef26e2183c03586a1095e050c8cd8029231208441f54029a6da0a340ff86a10586000c4cf822d06060d7c36e802883df0a3400593710006144416184971f7e47141c4861100d6248c495892d12322ef449240df892e0e3c1cf86b48017002c36f828d00061a6442b84f9092e037c0f78369234e267c19e81c303ba051c45d80cf06aa0b1497b805b2362212c7b2814d0f26161c2d48033024213cc1988545082a08d42e685f104de3c9c7068ca484df38a460641ef851a13e40f7827504dd07be146869910ae13e40f7860b0b6209be2a18ea883df1b7c4e8869910ae13e42ff8fc70cea07bc2f240df8006002c14684f9092e0b946ea87ef004201548d384150b9a448a061c73309e501ae06f818a80171444001800b25ee09e443b82e50c1e0b7c164829503a240ba005c2790c1e002c0018143018601ac92f826f05b217e42fd426f8c1e01ac92f826f05b9030e13c80df018509e6001800b27a609e416f8e1505be0a34308874105d707bc7a742798006002c14684970296050c667827905b23ebc8e283bd0c2229c213cc00305ba09e4151c6111c2909e616e8675051a1a749e985e517b207be14c82a70c8d074624b843a801714448d38497000609e417292f703a20844817839f0015074600182df05920b9412f81d10c1e07bc14ac8af26321b3c83041d180060b7c70a82df05920b9414684af0c2216cc26986d3137e1c7c0e842799cc209e4163828d215219d4267841712cd09e60a1814b00060a3416e8279042239847d784cf018509e600182dd0286052c146825f1f5e09be307849703de22bc1d18696849f1a741e285e4828f1cf46ce408793ee15244fc4003800607640a3808700060c4c146851102923a146de8346828f021c332866f061a0a340f0928c810f000c0ec808700060c4c0a391c704f1051e00180870a821de4189824f2702051c1378711052a03b422381ae852b000c043836522d108ae1158510810f0d8404342799a0a1442127c28d000608ac13c408780060764127808700060c4c14a85b505d6144214ac08700060c4c48f851084f30c4c288424f8006021c6828313049d021e0018313061a0a3414a808707724e840a484f5092e0a8c1a4835906ca1c7c368836b04f206ba1b5d02f0c220ee427a814905c60f2470a877e8693000c14a83b90c7e0bae1b28dfa8547000c14a83b927420a3427a8497029236d43bc82c51d16017c72e8e571f5e13ac10d846f06b2075c0c3429580060c4c146822b049f0764288422b895e4bc2001c3610005078674d80330831051e9c083da822f3a341088675278d037e26791b0801b0a5494940058d3a05343c9811f09e5000e189828d001a0b6c00180df000a1ae433688370eba1e9c3b3835900e21d641a382111d0a4fdc97c8e9f0f3a3db43af40058006003416d8313051a051c1b280df0006003416a8779061a0a3408b81eb0f421d34151822b01d21a742b1915d0e2208dc00280572766160c225411786260d9406f8003001a0b6c16a8779061a0a3408b84f522ba160c2d581e100be062a0f0c9d90315045e26c836506b2267c8d3819d022e144402f8ddb0a7a18f422384370e223944397871f1f5e450c63a84e70c8a40bc0c88f611c764b947b18001276e1c6484e90d1207e05b432a41479d0a01bc28840df8006003416d8313061a0a346de8215042216cc2d881e10cde1994364835901be00cc9718daf1d71037e38f927f022d000e146800309ea0d6412782eb01be1b1c336897900e1037e00682eb0422083410a824f00060a3416a87790626051c2c1857f0e0616d40c580de868f13643aa42eb851a000c27a83b9049e0c4c18682eb0b06000a127c00d0006076c776835905b636f410881e10d7220dc3ae87a70ece1d643af92f9032e))) (q (ReplayFast.packedGroup 6 0x2902228c40708f636da222c21123d6183c3a8443d887a2b3c2938aaa887b14d42948cf08877090c353881d103e19ec32d86eb18c510de634865b18bd10b630093ca8857322c19b8ad6884f180470a4415847217f2208cafb16fe4fb4527440f95d22c8c5948e75147910266188a7b11e2276a1f5cd4911e228ba1f3c243191e31ba1eec4a724810f261e48b9517222c5c5968b6d16be2e5c2c682c1094a19fc7be422f845e1d349e643db8c66338215dc16b05ba082415d43c9879230c43488c4a87931a4c34a8d5080db2e5c57f806d16bd0f0e8c888a70a5a29621aac3551ad2324c0ba8ade877f267c11843bd9c9214a42998b52876f07bc1db8afe87732dec5a28b55246221621dbcb7914a614a45bc8b9514a62db458b8b2d0a3e2d3a1dac7c517760ece1218f45138d0e8e106821500220eac287439f9a4a0e4c67c4267907e1772061c26701850e464a7862712dd0e3e534852f17c90e3669e815714510e267798450856b2b7c2978d7880db18c433f88190fb601b46a88c7b056a3552116c22d1ac50dae7ab8dbe86bf212c0f441e58cfe285433f8d1d1a62079467184071c150d566bc8d691a9a28cc7368c468183030428140cb9d72015406580b50892035c718434f8cf61aa4353912b0d66207c4108628807f00fc921434986fa11fa0a9c15306590d1e11390c8860f3bac403871285d716242e542b981961122153d2211539030e6bb863117bd002e00580c2854715342f14295874a4de2146c0e50496072213ccc931466311c6d58d4c84e702cc1cc893c84df0e6c854400d801a2fd43168bea84cf18d43168be28017002c31689c4849f06bc05c80d322a508b667d8d831b0a1ff46b9422b8cd2199c1c241fb8cee0e320afc15f1b1a078631686331a1507469fa827c835325cc68e8529156d06764798239122d064e63d81fb17a5057e317862d1a01057633e8ee082a3388c6d2832c828f2adc6398bc719c634740f2809f02ea3e0a06fc0df077504968de8d28821b0d3c37340df81be11942f48d3481bf11942f48d588187002c4e4400d8c6218d46c6400b8c6218d45184005917e2e9454480e114c5000e482800503b2002c9b6828d000a000c9c3800d0a2240349b880c30d8a04fc35082c30af6037c2ff860706ba0c0a06fc0df04a60824139810d233e0d74971410d8ebe04341bd8192821b1eac33684d50f52259c0ae8125121d037e153916d27660902061c6c5034e22da006c00b26e204cc9b681ff051a1a840028003270e0b0c2bd800d0422373c061809b019e0374710849b0b9a2464493891d1bda24aa061c00b05860a340028003270e4db4006821100d64484305900d0a210036002800b26e20a343508003270e4db400685110dbe403420485b103524d62006c00b0af64db4006802d042d0036005857b05860a34350800500064dc409f936d113a08dc33984e9060d002e00281d90006002c33882dd0186084400640c3851a000c002800b0ce20b7c0a48511033a0b7436289d10c1619b4332866f1d9e4d4c93880c2801b0a340018005001619c416f86c90cca1b14363866f03a6051c0d39127116e11a40f0810d08a5002e0028003001600348e182110c760b94288802983523aa2006c003051a0034002800b0dbe3f5424b84f9077200a40a880df0339054604d80951e4e246206fc3b901bd00a6002828d001a13e400586df1faa0ee4001819d0d3201ac01a8033004212d430583c51422259c23581d303ae012c71f8368801b0014146800d003600bc94a83bf045500360028003001a3c74288400d80060014005806b001a00a2035d2170412083c9034029800600140eb902f001600d40198021005224cc63f849b01d20942014c61103a10036005800500060d9c288929904ea37ea005c00d04be00140018be90b220a3445591c300160b1433c86990a21002e006825f000a000c5f48591051a22ac0af86df0d3219e4005836903a6051c329815080170014006815f0dbe11cc24b828d000606742f3825f17d200848e182a9054e002c17285b32056074c0a3835d1776105c1278029045a01aa014c02913c21a3c358400b801a057c12f800500062fa436f8473051a06742f385ff11561a642c891c303a6051c7fe85af001508b63d6822d1e4e167c2a48b42849f3c9c5a2400b97760aa424b896709e610142a285cd1942002c661894d198108b65bb8b5d08562d320afc005000600348e1851080533c9c676400d800a0184002800300520b7c0a4828d045a0014001802905be051409f82dd001a097c14686110dbe0da430589d11236093a014c003051a00a40af822d833a14420afc2c5001a097c0028003051a184430586df06d2075c9ef865300963d3a0a8c66b0cee1584279406b9e4e057a006c25f001a00a48f8800500060a3403582df027e0514288819d0c160544127419d8d32215a035c00d23e219ac33a82c505b2043478d806a82bf314c60489f106821c8c80d406b800a000c03586110c163b5c0a8c1d71bc101ae42b89c0805300140018a56801b000c00282dd0cd619dc94c828d0a22215c00682eb0c15002e40886cd19a50016001800b0ce20b7416f805b000a0a3427a86650cde45f493f400b800a000c146800b0d420b0c27a8f9110e612dc93f400b800a1b84001828d09fa002c035915d0422184426c84f50051) (q (ReplayFast.packedGroup 6 0x55c2a5879b09c6139425583cc85e74bd441387e52012371c5e842678d06041c33d86a7103e209c3f2826705e60ca44618a4a86532a948048ce485e73f046798c2f05e5099e5ef8a6120122f32041c1f704ce1eb4083868301060ca419a835500c211ca133c1f70f5a041c57b8083066a0ce45928061149507d60fa8c870d7246841338e8a83ef000c28081f686ab4bd440f86832126020c82d8ff110b22902194caed072a2bba130c1070d4a05f4194810706aa000c12f8d370d4a00143968bb925ea020c41286f706be0ce45258a491482293478682611ee648721afd2f5104e1f9440e914d103e485457c82c5216e13dc5f08a6520122f3a1aac4790653041c352817d03ee1a0c08383b906522ee43d692f5103e19ec1aa93ed196a11a4030847486ab2bb442c8aee8653041c97a88250dee2d1c191c663171107de0ec92f51042207c0838bb904be1a9433d800521263a2c86481331fe248740fb8ea51482278c57641f7a146292a0b0c16103ed0c2e410881f228a1f9a180c4c1154e4dbc631413d80aa04f2179c63721910506339814127790ace7cf8ef124b20bca0f9c1f30565054e165834b1f3e0dcc0a942f39bce0c02177c1c1060109e63318d1683a30eac0e84251868233220e8c60119d506962b4864e820f041c93c80ff1b820094159815187ea000a09ec1d1016e035412840ff820e18ec13c906b25a20acc336867505c603fc179852104864bd440f87b926da054409986670ce6069409e92f5103a453468682ef06f10bce1b18f95050645ac19641a5820e09e412192f5103e48543dc82b30cea0b8c07f936d02a204cc31d86670cda161c339906b0e0601bc290899d046a0bcc09ec13d1d5e2d842798545034a39cc37e42f397de18745ad42ef8a8a13ca07fc243020e09e431d82b30ce6199c33a82e30b264c8c02a8757023e0de42a284f30d4a041c13c906b056619b433a86670b1e164c171863b2646015454780ff00de142a13cc10724f2090c00191eb075e0e7449085d9151e09e4196833d23dd09e6083800323d63ab431d83af074e074499191cd04a107ce1fa93c6820f041c72f936d03e6041c48f82430006109c171813325ea207c3bb87b903263b7c0f241f3a6da041c352825f004a13140f940258cea16442c9802483e7041c48f824325ea207c3bb81931776000c0f2852508ee13ec228922283cb2c2c5ba8af3043e2c820c9cb0715de2c7410f8b5a831749648f6412d86be3a2a083d36d020e0b14745835f020e468474582c50d72097c352895d0296000c72387e309ee1ef2083c25f0d4a090c00285ad000640a434184c50cda01bc353881f0cf63d14083840f219244fc1858631270a2b9a05ec5491989020e34192f50d52207c05e8f5b0f3d001600282f300db13dc0014005810601b40c5800503de33dc5df812d10621efc0f282bf03de33dc5df812d10621efc36186fb21b60edc204834105de09e450781f3032507965468c7318f623c44f7418b80da020c0018501177e07bc0c5867d06a9062e7e288310fca062c5468c7b20123232036c08300da04b40f780050006109c1e44147868249da036c06d000902f657b8637168d020e041838d0652020e00282f300db19d416482c7000623842de86cf0cee134c28090a9234e105c1c24005800a020c19182e3076a007405e811f2136000c0908133025a07bc019806d0c0233ac1c38419028e07941b54147828e2852036c133025a07bc036432385e6020e4ae8005800a0b8c19183b3029a020c1dacbbf19ee04b40f787810f760ed21dbca151a2a2abc61143b594a62db45af88f11379020e2e2808287670c8c1718005029a000c917838da1262ee47a28fcc86470c8c1d981ef177e2cb40c5c43d03162b7c5678a7b15862aac33e83411d85062e86d818b0cfa20643b7838d1862358461c438d85820d04820838d05dd062e0c58c471ad2185c32c834102ea1df21d9c3230653000c7a28bb91f9a14043964323800a000c3f182dc85e72eec34182432126266a13dcac318f60c8c618400584f60bcc5dc872d02fa0ca400290c9076d0ca61d9849884f70bcc17186a304f6052c7238003075616f43638679077e228c95a899f04990bce23c827b876a0eda0bcc2f30c4a05e2127c711091a06bc02b824e81ff18ec425827b01fe0a74149832884f7212c8ba827b016e0a74900427b84fa09ec31d80552295131631c84c50b7105de1a1817704fd08fe3a9823e89a3294c5a7809f15fd131e4dd847b135513164c5860e89733f0c3f044b59fbe0a345fc44af858a0cc40e48b9e8937466c2cc448d8ff246e21d6d29502923e841d6839b090347dc01b43a3829214fc1d1847f035e075c05c925500ae3e6223fc71112b911e6280800288a31eb45dd8451048611e457c8b11066a172223cc47915ce2bbc5798afb0582129c8ca44798d0a222a228c24316522c9c58d8b231642163422843a38006052448f853f09ee0e8a23bc2430cf611dc23f8479160a2d045768b4b05820f7419a88f688ff2be419a89c688f330ac33d847908fe2c5447c874888ff0f741608481066a11fa240cafd232a2bea23fc243138d11e65ad8aef160e2d4c5a8858d080e12a4310447796522c9c58d8b2b098a2c8223ac5eb16022c943448473963a2c8c6e48b1a88db322c6628a8a88d3292c5248a430232) (ReplayFast.packedGroup 6 0x1f940118003149e063c15182cd09ee2dfc05e90091a710b3634182cd05e602f468c42f3a3c62dd2166cd5d1a421aac51542a38046098452789e9031f000c31e92f5103e1a0c29c86e122ba20d40c78501054605d44f586ab18dd0a8e6b78c811a3214cc7ba4261a5ea20748a6881f0d06008c20e867d0b362f9c130800307aa0a8c16682f315fa2a5417a8e59236e2e8a17ac7fb25ea209437b864f08b61a0c40e914d0dae06f481e828b01f2207c90a8e4f1f0a19f417690050a5e0fcc9b788dd0e410bce97a881f0fd60b343f0858b0546000c130859b17ce20748a688250dee4854341867d05e639642a98afd0ff640f454a8eef0c9e155407c88dd03c6137a179c0230ace0f542cd8be7083a2bf4176c6831f0a4bd441286f7103e48543fd903d0c9e401407c845b0f12367a166cafb0547000c130859b17ce4bd440f87eb0cfa0ce49f693bb059a162c3f082a316ba14045c042cda5ea207c2cd8be70cfa1044130859b17ce000c28092f5103e0ce49dd8b5a85471a0c12a426184c24bd452786831529098697a881f0eee28f41308a4f043e28ea130c77314a907de60a852f1fb9036606c85230a522b5a06ccd5f0a5e2b32011c59b0046098400281ff05461afc78686c10b3603641078209004607dc33e868325ea458440f88270b0e162c18087e5126e33d468186b9058a04a46018ce68547166c00281ff03ee0b341519388859b166c36e40d98b36008c130859b004607dc06c42a3800a07fc4bb84c081b329043968aed1ef20362011c243000a0a8c107820903fe18cc0fb8f0d0d064bd401188270b0e162c3f284c1149e23ac16686b9058a208c17682f50252371c17942f59b1e11ec8608d6a85db1ae41628209041e208c0ff92f5103a1f0c7868d7b187a28ac0948d431bf23572166cc891142325a158c54b15710a8e00281f703fe18cc33d868325ea008c40f858b082107de151826100061404151800503fe1b7434191610cbe162c66f8aa703ee282a151c24305461a240018633000a07fc78680230d4e161c2c5881f0fd616941c982b127120b34280820f041234b45598947066e31bc35c82c502523f3a166c0030a022a0455942b18a0244aa151c003000a07fc319868325ea008c40f858b0fd616942808393183d0a1e7588f670fd104f609e932284f33dac97a42678726130a130c5f51699073600f91f682df07340b742558c560952128c6011c9908b633e8d9a840300841d441f78a6630920b7c2f5272104961668e6e810735f46a98d7f1add001612180030106041c0928d93000a07640b792f5103e1fac74e858b0dba20748a688250dee485434187ad219208b483686d7050e0c5c58d416f810604940ec80031b260462002c0031b26041c97a881f242a0014745813302de080411a906d026607da100ce8b23420b14729833106ae2f120fbc26725ea207c3dc81f704a2337a0fbd2f5103a453441286f70d06216413c91b71a4105be16286dd25ea000c3418a9525ea207c3dc86830cf60c2c3608260824b041c04186dd25ea207c90a87eb104a4db4002816f054604940fb82011d3a214c81e906d070e1b3c154823506423dfa100c1070dba05bc26082ed2191049636e92f5104e1ce440e914d104a1bdc40f92150fd61a0c0928aa321920ac42c58e9d0fc21b5c81e906d050e080418b8c5d14fe36ec4ef42b195461a0c1f386f11ea10a8e04192f502de0a8c3418a9500da1304162837926ee15241588d428457208c11a82471c6642a4202822a8647353c624856514690bce6be8ae32012354a151d2f50d0605bc54a811996fe2d2c08c8b5a84cf35f468381191a5d05be001816f0a02041c36e92f5103a453440f921500061a0c092834f0d8213ec13386d70ff641b418b8c6b087610da133d12b1ea23dd41f34125a5ea207c3f5867b19fe049413388eb192e4fac638426795c64fac55a416f800614049b68e8b02664bd44138739103e1ee40018683152a13ec895816f10b2487a0b7ca13183e227c0b7426189f63f3c42c82519dbe33b2124c2b11a2508b63418b5d10b22d320fbd2f5103a453440f867b0e0a432421581f726de29e41288acc83ef320c2a4846c83eb1a0c6418c7115161aac4f6412595524dbc632408384864db40838b470106000c0928d9300064bd441286f7020e098497a88250dee07d43318cc509ee1c920fac81d229a1a949c184f719b9049604192f5104a1bdc08381f7024a2c941918773187504960838ba725ea20748a688250dee207c90a87b9062a0b144118e8b0266049436e82490cc642dc68f81f50459092641387e51aea3a4c6b241f78492041c36e81f7020e2c92124d1a104923a2a130cad10cc62b72041c083020e2d1a041c0030a0207640028083020e09841338a770ee62a12133c8eb164909860838e8b25ea207c3dc800304c204cc558881d229a209437b825309f6099c45c88bd0b45099e9148d2884c3349c56d84fb07d507de4758a4a8107041c36e4005a6da090c13081f70006020c12f8d3709ee1a9400282670d0619ec97a881f054618d417993ed14824bd440f867b0c6a4fb474581330a5a43244c792250aca2912179cb450a6e2922151d2f5104e1f9412f86a5000634dc00284f715ea0a8c52c900917650a8e97a881d0f860c5400183d50b8218cc1e182a305e6264452a8a5d0676))))) (q (q (q (ReplayFast.packedGroup 6 0x137426a843f90a2401a206c0d325790ea622d908f0f0a422a154c0d323050a06703908884db0d0c7cb4263907a423a085c36d07964ccc384884481ab01041b6880a81a7035406b80d3241103f626a882a81ab03f484280d301aa035c0859089211622ec7cb8281210e10fc06980d501ae22ec7cb810920fe09b41298263053f096482f907d053e423a136c0d301aa035c45d8f9702063c3c13683a88503042c844810920fe034c06a80d711763e5c0818f0f08b609b41ba842305022b14387870b25061e249ad854708190a0606a828081fb422c07e8f970206113c1549086889f040c787803b0216422422d826d1292042c84480d7087f1074214843e807f3c3c01f905e887f4a6c84143ffa5662112154cf0f0076042c844845b04da108c4a4428184a6098c12c905f1ca241f2136c3d5021642242f0908507ae4bf4841426987de41f2120c4ed200d08ee2c580b3089e11c411d42138dbe18146cc41a58d7a069496f420b843643fa055c3130c06000a039c2a90e39013645780fe802f19b400b8211278d005e36486b90c76084c00b820b0b6609b441e845307fe047200bc6b9042601cc41b883b0ce219b4332866f0c7610ac1d3804d275e005c1418241274e047200bc6b912aa1e5c0338099083a005c055843f04d201c43ea890f0f4e115c07c8289023a22cc3d5891106ea20bc0db8ea0842719b410980730c76084414091770e3a005c70b824088e7014c6cf407380e611ca067c605000501ce04d80cf01ba07640398e21074e127a239c63b042200942de83a7000511b60be815c88d314fc0a48fa081b318f448480d918fd11862918dc487171a3c1a0838a88a313ec001429d8a8e45420c2c95505864dc4186936d03da061414e86a122c90c3e1a58f9f061e1a849b8830d24b24592187cf9f05960d2c1869259060504fe187869b000611343018505027d113627f800288772dec5b2843b1e062e2c5b28897108510ee5bd8b650a9610ec59b8b8908fa3c0c42387e50add10ee2a585051e062a845ab4437a1fa15b4813442b8b7a1b1c33c4427a0522132208c54b1d7e3c0a167c4a9059d103e72393f685670d2c18682b2881312a42a88df087e7084408343eb83fe00121f3c3410ef50f7e1218962879b1894121903c87930f7c000c00100f10f0e144896a849b018412643bf9e6a3ce428b8efe877710b400143b98a9614ac88943b7875634121dac63913150ece02b8441042d0ea605e88048747494c91a84dd08c23a0403a4395931e14cc4d6428d961a055c5b1418d851a06347ef438d80c601a4799436b87f6112a13fc66904fd0d8e10d855b1a1e43f21afd08508c2422a1abc22723dd0d562ad821b196643f20cec19d131105868f0805b041a0584435434fa5ba445a19dc21b02390cce92c90cd06550586339866d0b220582158c54905610ca6302900c82c31a842778161006d0c8e2a491d31dbd0c8674991d11dbd0a9e35082a6859f151c28c41e5859e0792185c4930c720e9c80a917a860f1a9c41286f7060d0c062c68e5a85eb44fc318862515f5080634f820085e7294c19b8b2c85df2e0c529900916d90bb633e916e85c30d2c159cdf3056504fe161813f23c20bb41048dea84b7096c5aa852516dd096e291825a8477224c11d8db6828b1a2c3468b66827f0b0c09f82ef05c21c44970880d248e0c140728164827f0b0c6f591e1028a04fc11b92e085df212c176c2ed219a41a497042ed860a0c0c1998018859b0bbc15142b993560e4c4d642878d7e0a1c89d84b882a73bf43508152854f0b3c98e42a3a4e61e8a13fc6730cee38d2130c6910a96476a12fc53d057229aa100cf07023e4b820fad0031fd9079625b8f6e83af026404a827e8327091c226418f8ce23f520c2c29d12aa0c0a08cc34b0f0d03662a080af130502f699088448107090c01181d9017a001406c820f041207fc00180230232417494a853f02920eb416a88a3002213dc0c283870d0605a47c29213026205cc0414119817a00140ff92f5103e1fac3f0811881b3008c0ec802300c21a9405e859b1772097c00281ff12c6162c1d18118817b008c06c92f5104e1f9440f87eb03b2000c0c781d7017a0d941b38f55126607fc104820f01321f84903803318fe11c45a4857116fd02f6059863d0a823f5491e80710402460c05e8754831f150494a814921d5036601181d901b102a624a80a881b3008c03092f5103a1f0c40f87770fd6000c06c84f71b2607fc3f08b6903ca2dfc4dc921916250366011806125ea207c3bb80d9150e30fc29590ba81b3166c5f3802300c24bd440f8777083a000c1ea8193103e03640c78cb5125e2ca20c7c52b0a4a0bb45bf40d9903a453441286f715f6223444485a2817b0fd41fd88548047090c011868325ea207c412881d0fd648548a682610c7a063c31387e11f0a214c0ff8387000602f429e895d09ee4c7c7bf81330296036435c82c5216e267416883232152228c11583c51de60e1206cc02304c2063c00180bd0a0213dc97a881f104a18f442986270cfa07d406c83bb26de11b20faca791582268205ec02304c2063c97a881f0fd61f840ff88250c7a214c3dc82a303ea1ae4745872902660a9c68d80bd1a450a9e76f8b7683eb4bd440f86270cfa0a9c9b781f48547008c130818f25ea209431e885314a1063e13092f5104e) (ReplayFast.packedGroup 6 0x42141af908309ba042a022c0072112160c0698045093e119c8474045800e42241ea81950b0600247cb801b1e1e21140048f9700363c3c01d80ef000e42240698701253a028c847841d08ce127200dc00705010026003908900360164057800923263c3a004c00721120164219908708861074022801b0342411c0d38fcb022606ac0ca8e4502da401c06680b926b237d4845908120fe117c28b828b01ea002202cc045000e422424b801b034e3f2c02c8f0f02da401c00390890382025403280c5211d019600390890036069c7e580591e1e42141f8908306da0fec84683d502da401c02280b906be068482380cd038200f40478113012a41fc07a87b1267e24a41428dd70b850166003842121110116003803f8b06422200dc0072112034c20d83431e1e018c00390891cce420c72281b1037e07140e181c1208e422c8409007011e05b47e581ad07fa41fc20e843301ea0a2c843836f08be3a844174007800e006c1a18f0e803700fc00d80d3008a15fc0ee4045807e001c72281c30382401c0b686d31bfe3f2a01fc01b210a1164003847101a639140228567017602240328f0f0bc202fc02c80d30036011405d8065017e031c3708e45000e022484282530276110413b907f0ed600fa05dc0070686070480380071c8a3c3c0b685851f960ff48ae91fe80cb01142b3801b210a1164003847101a639140ea80891e1e178407b806500b347fc05d8f211f96107400e805902da121484190070f660db40b2928309aa0f2a032ce4501a6001c00d804503aa022478780f70dc2421422c8069088204ec82f827104ee0192044c0fb13fa4b22022c00706864214069801b03ba070480381c5211613740df9047011e070c84081b1234e267c22c8069000e11c47228f0f0bc203dc0b68fcb1bfe41fc145908f250e192494181548037421422c8069000e11c47228195034e06840d58fcb208e044c00d8f0f0bc203dc0b6803d200e070402280cd0112420c1b680b92116049c0a883cb09aa05a413f82cd09a6142a0a8c08f0f2a4a0c91d928702fe0a148478517117611ac8434127807a05bc26a880a819b06dc84580b989da156a044cf0f01ee023c722808926b237d4840907f05165022044c05901a63654223905f24aa446c1388065a0fe4e7c83e4045800e006c78780f70342411c0d5908508b201a40698e450af2161484586d1036e011484180591b2a111c88d80b9007e41fc13892b31ef641f2022c0070342411c0d38fcb00363c3c2bc908b036e159c0b69007038200f423885e1011e421407b8459267e2524142841f1176421c015c46b211d006e1a180079f2e00ac0df9047038a422c842806508e21784003900709ba0114843801b21063c3c0b68fcb099e039c0e988db2765019600d908300a3034c8bf404588463aca015c01b210601440039007173a3c3c0b68fcb099e0174722802b0afe07646fa814d1baa16d413a8710805701441b38007200e034c00d9083173a3c3c0b68fcb06ba42040328f9701e639140ee8195033e3ff482381150056422c22d86ef20fa0a4c135824c805703cc069908508b21bbc83e861b211d001e0288f9701a60704044933902ca4b5c7e5802b021e411c0cb81271e1e0114066850f0af2422c00380bda10e02f484740cd838203340b441278382059400e82a8808b0f540448f9700a207040b2802b075205a400d908301a60fd48468227008a421c05e85c30bbe2e44066c35d05450116211804481133e5c0e0808900a2058c01583a901e6421403481c10e663f2c7119047032e058c0878033003a00c41ae90810dde41f44818262817b0a64235837081130a9c0e0805106ba0b0c184405181a6006c841917f08e2178402881951f2e034c00d908322fe3c3c01d907f0112417c06693212825022602881951f2e034c00d908322fe3c3c83f805f0112421c04d837b108a1c0494e81cb017a41f2044c089200e07047cb80d30036420c8bf8f0f0846115c022408980a206547cb80d30036420c8bf8f0f007641fc079816d1f960174044908d10f20fa4a098701253a03348fe81cb20be421c83e837b017b07b4903408987ea3c3c7cb8471210a178404488850c160dec2e0817b210d022683f8f970b6616bc82f82831db9014600d908320fe014432681512119014600d908300a242341fa80d30de6422c22d801b210645fc787907f1f2e11c42f0803b01e6504c51f87070e121db43da8089090d0146069801b210645fc78780510431022604f82b680a30f5483f8f97011a11c40698f0f0076504c38486f30f6a0d7c245856703ba06c40e189d705164202022c03b28261c0494e80f3014625240ca93c88037034c00d83d507ca0224787401b9f2e10a41c384710036011405e835d00a102f6787812704a602f4707412786ba42041d48f0f00c603cc04680d3053e0654434870b057a4df414282930f4a06e40da9007208e049c1e38e22853f0d7484083a91e1e018c21480f3011a034c14f87af057a0a143d28053037206d4845900710b6411a14fc82d0ace24d2028d081012e026404d9109208e41f4225831d1219011600d8f0f20fe3e5c1ff84290e1e20140528253053d006e7cb8429008e0aa400d801d00a2417c206908d0b3a0e5c83f80a5008a1c3c00a878e872f4214214804706da34ac1cb85c30f161e1491a908b1056)) (q (ReplayFast.packedGroup 6 0x4d6a00ecf0f210a17841f0908d0302423a00dd007210a135426e908b0af207145db908e80271e6499991a30e123cbc973400181a600047cb801308c610cc00d4013a11242140038013210600747879335256603dc031803f008a401c96b81c1208e023c01581b7008d00ae22c809b01a64a1c142802b01d5011601f8045000e004c841801d1e1e4cd437f925300ea011a022c0091f96043c088843e807f004c8418007007e1bfc99a801d1e1d00fe26a801300b2420a00ec26d0003004c84180091f96007426a8001210a381c844804301e610a4415845907ae06540cb9283208e1ecc1fc83ce8003007404e8f0f01de3c3c26a8013210600247e58007210a225400086ff246a494c6e980c906be4b9c120401d802600247e58045208e065c0218e07112a00240098fcb008a411c0cb80431c0e3c3c8418049000e007420e803e808b0234009908300123f2c00392d7200e044410e908b037601146e68285210a0d7c03a84dd0e6a46a499980ef01e2374c787907f07b204148464045a5ae401c10e908b00123f2c08880132106001c844908507ae116403a84dd0e6a4ccc6e9401380123f2c00380451f2e004c84284132112010c0798197208e2e7478785e100021bfc96b90070746011e10e908a808700247e580072112012c02d8113208e025c023805f00a63c3c021907f00a242341f4864d00ee294459e82531c220e745f44051808641fc0298f0f0096011c02f80070b66178440d825304b209a2021c0530bc2014c78780091f96016c0899047012e044480390890086001c069801d084602f2023c04b00a2011c78780070bc2206a023c253013a034c023922704b9016e0298f0f211203cc0048fcb00860274003908526560f22029cb9d0097422484188690e1e1c9c941800700123f2c021813900123f2c0888113200e411c96b80fd2109011e787905f000e493c83f404581a610e471e809b06f601ac92a401389aa026c00380d3011a01141ea83f707e20fd48428f0f071a422484680f71d1e116437f923507960f4400985c300b611ac80384ed2116012c1b84045808a4224231842f0dd9011602280471e1d0116079804500123f2c021800700f21c0494e8053208e065c051841d1ffd014e26a9085008a03cc00380091f96010c03c84590dfe48d41e5801300b6401c0e384ed211601a4046809b01a6423c23580eb0097012c14280532101016e00389312346026c0048fcb01a64f9403a908121160156459908e808f034c045404588e22e742f0403f80123f2c82381971e1e001c069908310be4224231801b8b06127200ac14d00b64682004c0d3001231847878567210a00fc02290890bc2116407b801b2106133c00a841d090a021c3d940158036420c07b80150012159c00380d31c7a4c947cb837b1d1e421c3848423282d01162c18008807f4214004803f0012140400a88db07aa034c6308f0f0ace116407b801b210601741fa908d010e1ecc242848b083a41fc1e0908f053200ee8fc82bc803700540048567000e00ec99a9367105900560ec8009800e000c1ea801b0112420c02a8009032a005420e84331f2e011c00e80851e1d007674780ef1bc9005600d804500a9002602a801b01a6002421980b68013034c032800900060fec00d400980063e5c00d805508c6002400a801d0062000c1ea80070112006c02a846301a6127403e841d086241fc792825904a641f410b899f17f501f600183d5000e006c02a846301a6127420e8f2504a624d2004d08d00123e5a00ac3d51f2e001c7478701253a034c82f849d083a3c94052825304ba41fc9be88cc8013000c1ea80071d1e1c043a580ef0112420c0238009029a016c82f898f0b3a081c102809f002a240202ac0892106006c00183d50012034c843807d023e200478783fb211a02e40a6805500b602bc7cb40b98112420c069807d10023c3c020908700060f54003819501723e5c74780ef084a379205cc07d023e4cdc8459087000e068c8238517136101f6803807d210d02be82f859d11e901f604490830036001c0428f0f210a117403e801b210a135426e918b2115022600d83f10005021e787800706fd00ee069841d085202dc7cb401ba112000c1ea8009000e034c00d908300ba0fdc1fa8f0f210a00ec379814d22fa422c087900709ba3e3403a403ba11a21e48448f0f01ee001c0ca81a71f2e00ec7478701253a028c8fe841d210e0dec5f490a68037006c98a8f0e8037001c069806301ee4cd437f92530236006c37981dd211606c40e081bf0386116c8039047021a42040ad811517fe12b419f89e50a8e060a00dc007032a069c00d4059a46a20ac842401b90be3e5a004c009211212ec06984cf2106006c20e805900cb3184787405980b2001c02093350e021e34068908480b30f5c842401b899e420c00490890976001c00d83d5210a0db403280871e1e010402c9334810f034c6304065899e420c21483fd1f2d006e004801b2111016697487008037001c0604009800e034c00d84cf00124ab48458085112a021a004c4f70011011606980448013001c2ad8008808b118c24e401b883a12ec0038e45010a133c78790830082421444a80d10f221c2474780791f2e03d40d6907e80132864845400780123e5c00d8f0f000e42240698583008a077437981c12116401c00183d507e2) (q (ReplayFast.packedGroup 6 0x89c19c8635271214bc97a881f0fd61f845bf411386a24192088d1eb0c1104360cc80808217064c030410597a6020c5e6410385361e0c13e40ffa4ee1f9c47440fd85421e0c1b440fb9a3214a4559409992c202646b340f583ee090c33d92f5103e03d455d80fb067243243158eb481f72f2c5ea40f58562152c2a4840b1cea34e2079c57f166903c60908e13033e0052077c21105b903865cc80831735037678188470fca4022067d29508d1028e33e8da08133189412192f50d060f347e688251fd247bc1bc828b0a6a1bdc04c864e80ef0d048b14063814626d4067809f00c6037407789bd00ee0c4c36f80ab05ba26e44db818f01c101de06e80f1014626d403b81ff1cd226e2077c0dd01de027a06ec0dd1366148c4d840f1813e028c4da85f5137a17a405589b681bb027405189b51372162c031809f0c5a033c4de85f50d0601441ef82551345018e4d580dd00c602744d9406393560374031844d135d018e03b80a3136a26ac176806281bb028c4da809f0c5a01dc33e89bd0bea4bd4410932f1361033e067839500ee028c4da867d013e18b406e80f11366113477289ae81c303844d140dd814626d431680cf072a01dc06e89bc81e3027c067839501de02744de40ef814626d4316807701bb17d486440cf80be000a03bc00300ee017c4d64077814626d40678077137a02ac4db85e9013d01de05180771369033e05189b5019e26f434191ab019e26f405189b5010603744d18335134e0c340a940dd819e26f431e80a3136a027c73889b8819f12ec35f80a3136a113436f813f01560c4c4d789a5136e05142528589019e269c19a83370582268c4c786bb045a07fc15c818f05b9033e05189b5058a46840ff82871371028e00180a3019e03744de83f313460ce40ec898e81bb141c06740a3800603744d780ef137a033c04f80a3135618bc46585011359028e06e89af01de26f434380cf013e000c31c853920520e9c4db8243014503be04e80ce81bb000c27d80cf81ba033c07880ef01ba1b7c18986b72456199c6ec40f19366131c077825b01e210444d740f1889a0372077c0dd0a0a000a06ec9bd1366037426390c1136103764de89b3013e000c81489b712fa15244d840a3860e26e204fc0a3172e000c04f850516b9036e0018329027d03660b0858f10d5028e0518b8101b242f45b540d9800613dc5ae80d9162a399440e914d16ee028c5c08cc923c60d0459540d9800613dc5ae9371044e04cc13c8b7681a740a412840d1826e0c82066c53104cd03262fa872a818f14fc1d640c58a4a37ba060c59720ed02fe2928caa817b00b40e640bb8cee12d205cc2f1031502964118186814707644dd809d172e29440528b5d026e399440f87eb01462e2405c8022814b2e5c0528b890046022c40f87eb0173089c5c980b78fc202be0ff936c814b2e5c73283f315fa03fc10682150cf62944467881f104201545a6853d0762021c008803305b244f40c685808147294429983f30486487417a8572813f11345b580030a0e0ee45c04013866a004a04ec507000502161618303060a07ac0428c42813303e422d84728117089c97a408990de3af2043c3b10a7a228c8e04085858a1ae419982fd05fe448444d40558672015203ece410fd620243f4914d0c5a48cc18c8da3068a194203cc5ef2079009e1d3802680eb31ec4f78157180d018e4208f0280bf017c28289bc80bf13dc02f8a210d0e018c03a8a3104860edc4d0854b0a5e128203ac4f700be2884343806300ee1a9c40f87cd00ea020c77881732636289a03bc227010501d627b805f14421a1c03b8a3100ea398a03bc3b700ed01d63f5807700be020c1138a3700ea1f8203bc05f13da018c4d0833700ee28c401182271e46464203bc05f13da268419b80630a5e13dc510868704861aa4083821102f101d60ff8d9280c7017c2808a2c80bf14044d9868300be090c353881d229a018c78183ab09ee280c50f853d0c7240a41838a1c80c7090c27b80631f4a218450f86830d4e20748a686d5104a1bdc40f92150fd61f84021906d25be261c36b81a5125e4fbc24181e3062e153c26f4065997642a2031c68304861a9c40e914d09ee3c0c50d405f88f614b427b82431f0e010c2a58a1e80bb44a422f911e80b72b94567840715550166195832f05a614ea02ac5350c6e1e02029c24501b101462a0863d0475012e19b88128093152c88940479d7202d476a825e808b0cf482640438c4a10d201fc6850fb2172a01ec22f000100760678a0880271634315823905820f9a003c01320160024003808102c2004c80588c50e7e037406d80132016192a009c009000e13541ea81eb002617046c482e7071a007404b8099012a026c43c8fab1e7642ac87990ed20aa03bc9d5845d0f324a0c8d19263204a0bf486c802b836a3e2a00ec0130b1e00240f58d89000e020443540138012001c3a6924701b602040b0400989fe15740838b95169e2e5c5bc8bbd09f62e0a003c3f70332040c63085d68003000400381c100123672003c00926e1000684280d3200e004c00084dd21161bcc0ca83431f2e381c0214001a10a0004843837508ba401c00383d3211e006e2e0821a800f00247e58111000e034c3cc91a300ea056c9f2908b208e420404b80548027401c8428001210e00247e580071e1e00f400d801d0026) (ReplayFast.packedGroup 6 0x7401184ff16f1008e08b802316a5045e312862f19d9008e077842d0046007400a867f0fce1e0442087bb022e18145678b911a7a368c85085d2822f18ec08b918f02660e1c1ee84c281df00745bc8003002a181428284ff01de40a418590b304b6046433f8b5282332d843f3884102323c0c6ad411984c22dba077c0030a0a181418986df1412215c28381510cca150c36885b5234e475c20140238d66336429a8aac803b008c00e8015013e2bcc3188fcc804703bc0fb401d8046047c00e4107800a21ec7e8401d804600541a3801d01df11e41de402387e6008a00ec3f3003a008e0118b70803b0fcc00e867b0116207c0778c7d158e3b9c08f936e81df089c3418015023e0d1c9b681ff03e902663048118803b0074011808b0d062a545ba401d802a000c1ea801d12be2b1c04c8d64803b0fcc35c801521663f348fd806f03ed005600e8b7101de00545bc40ef81de008c170830d0045005607786b9003a000c52383130156054c97b8505002a45c435680de81df291c19b8b20803b03bc08383f3042205a419b801d159d05a600e8c84820f041c52f83371741041e19a8339150503be5238153020e0b141f980ef062635c2083c169020e2de4162831301dd05a6523815386722bca083c823058a1ae435f80030d06041c1f98243042a08340f492f70d4e207c40e87b9242a453485b81690fc6054c523833917822f2447889c282d32f5c19c8ac882c3090c19a910e823f4db4108897b26da08242bd811f006e0c34311816105c20614186937126da0b0c4638177010105869b68211027e0c34090c21b02fa182487f411fa6da084409f8209061a4dc42bd86230586048408f81431de21b740c2918102ee0204394816102c72a7c2854161a62e0d4c0ee41598cfa19fc5c58b5f00b6000a095c68b0f0249dc051927d23b61fd440481bd05d61944148812a82ab1ffc4218efb20d9038653b80e116b2278a092c37d071103e61d2844a80f308fc112403f8bd2162431682e7011600fc4be80791e1a0d5c41283c30fe61bdc95d89392072116407c8124802f14e400b8b34825f18e4833408d811a155a095c08d26d5049604688fa82470234943410f811a4bfa060c08d240900ae01580c1045218042c7834f0c85030630091e8805718041ce802b10f20ebc277869f0b1e03046f58199010216d40b191b2805737ac30081610056119c2c781548057163c3009311033243b40b0802b080501a60b0858f020e180498890ed04520d3c015c60103323cec1f885b521ee00ac879846b084d00ae07b84590c02001c03483d50b824eac3cc92832346043c165812503f20bec04b90ab21b200ac82a410f87561804743858f0d3e46141a48e8705ce043c095812f0246409482a8fdb036605b40ac416382460b7a0b0c6010c85056e287806d0a21055634f931123b2176a0a9c1290b1e085a081c74d020505460cc8a08829b15242a88c26828b05ac451403d862602ac01e40f382a2018a06fc14510ae199c3328699201a217436f80df06d2027c19e80f300c605442f4843b000618ec2db821b07e205320a8cb1116ce2df40ab90450a96198436c40df8dbe217442b86990cca05444fd82751bea15fc06f922b1bb6132c24b83e306a9037e42b814513f609d43328df50afe465c34c885d043647e42bf80df21f9054642b866b0ec10536861864d21f103ce28380f30bd9051642e820a82772d5466c847b1a3504e60c481e481a713dc06985011a1d034e27b80d30a02156a069c17520a638ac71684f700b60c341b283590afa41641a08c471862306431989d280b747ac1db805b1046223c479888712da24ec0ce889880b7016c26480d280b713dc1d582f9042a083400886cf267a2e4434591eb076e228c1748ef50d9214046878fe50ab6426c09d82d5061a1a8c33c8619043644bc09c8ff51f7a476c0cd805a82770edc8f583ab0a0213dc2ad8d0f041a085445182e91dea13447d440d38a02034c5bc85491705034e0a184f7075614041db8fe50296391c8f5855b01a622bc49085ad0bf6074420c909b043610ac427912f1d6e1a04899805b23b60ce426d40d38a02156c1db8fe523d600d40698b9102761a2c2d6909b04360d8c75b82d703d207bc8ed40d38756034c1c2413b8a020b6c1b1413989a2377203ec08d00f9049e84f8b90812718ac88e4091870e033a047c6250fcd0236093808d239e1a0c093408d903e485409c897f103e1f34410808d000625a41628127011e024c7218fb5129614044ba408d922a049c40f813b0eca023404883f326da07fc477833504ca18ac4c2413b824e0fcc3bb8915028a04ec46c4145811e024419a83250582241a09dc08f01220c9a09cc81f242a024c048861f1191049e093809d11a9049e46a8003089a141445a88a5077222b208dc7630c1104662ad846521f504560418119022a18d4129859b02364db40019371061a0b0c0ff939b09ee3c341008abf1f4a2b4a08dc08321a6046604182530b364db49b8830d0af607fc9cd83ef1f3e04cc16182270232096c31a8683011643248b08f0d103e0cd432f87b9097e0804636411984b618d4129859b0106089c350936d26e20c342bd915b03fe4e6c0998119042e0cf40f8811b1e1a0cd497a8963103e197c3dc84bf22aa31b208dc22704b618d48644115832a008c05781950046)))) (q (q (ReplayFast.packedGroup 6 0x3ec124805c80bf04cc3dc8edf133a01766378ab31eea34ba000c0830116207c3f58227016e017c316805d0106022c40f87eb044e0b9c2cd936d0af60c340ff939b042e0fbc42485a50002077c03c80650eb64ccc04588250dee032410190a480cb022c40f87eb10920b9c110405f80ba020c045881f0fd6089c05787e117e1017608a80830b36015e001936d0e220c340ec85011f21014e29f8e550292093a027cc51189e2ef460c40499c02117402e4047808e1b1c02482830686011c363804904fa4c9c14180ad1eaa094c3d380810f2e019c144835903ce01c43ae841724ba4aa473b8455018101263638047014e1ae40249323003e3b62024c3430479011e0cc808106b201c41b08047082e11ac08e40478d921ae405989331cfa0b6c0d7402f8016000a016c0350179007619c86128033074c35c871b0656042c029401184123ab2007d0e321be145c827400d876e000a005c505003214040178083001a003c00a83a50a7a13dc34180111dce00b48e7881f103a1f348a6800b0c7a011c8da84710892101489b801d1851011e5918f0b1875002e34191cf103a1f0c410881f04663b9c33d8015174a03843f3801d0016486406140118a0213dc2ad802f001a00641d2853d111e40a431c84450b5a1a8c1068215010e228c008825f07060e8416c80f50802244433c402f8a020034007801500320e9429e84f71fca018c02d8d0f009e09ec02486230c7a07bc023867d005d012625484bd080a1124238856b0a2a1f7c6288c4714f63dd4603400d8a020edc29e83a50292134c25984a300be006427b800f002a00b40d780b30092003402780571862311c6038b9b0cfa0cd414e4057801a015c6a68c7b17a619f419a838a80af055c8af404f964631042668d468093020c732881d104e1f0c3f28e911a7e37e461d402d9a1e020c66e400f801e14040a483a501da14f474b8eb901660182007c501003213dc0078639005a020c341824319ba15da023c7810fce1f1c3ef88412706479c53d8df9158500b627b800f0c7200bc33e80191fca18f431180490fce013a007c53d00ae0e9498f800f09a63e8474584af03da02ea007c02d058a14f402b84f71a1e3f942ad86b900320e944ce829b008e00d40fe8245005e003c14a812525ba255c351400f80320a6c031853d1ff200541d284f71d5646841ad86e702e6003c9a9806508920fec4ab812680cb0b1435c84051de614743e787d10f8e1fdc1158d551bf2313a023c14b0a7a4c7c85482d1008d015e02d802d803213dc341808304861a9c0168cdd233900b629e83a5263e1ae400c84f72052040435184450b5a00b416282151de6097a027c7df05dd0136082838f1dca2f92024c6c114a60ce4082804917c900be6bc8d4d056a0122016c1490286013402d4019805e00642478495074a13dc9b8814b02864db4186802d111e0fec207402d842e4e6c016811322c900be00c8493092a0e9429e84f70c7a4c7c16180cf1f42052c0a191eb230614149b6830d023e07fc1048081028a1d8c1fd855b02fa0d8c04c90fb1e1a337200cc0190c7a0a541a183a5005e100c2828110805f006431e829501620d0c29e83a5263e3e840a182c3099229d41868080803300bc29e8019025e372c9d980d7009e015c1db80b4809f18e444783a50a7a0ed41f6814101950066017804f0a0a0e9429e84f700ca4ecc20180e70c120064161857b26da0c3411b8f0680cb00bc03483a50a7a112407c86c70d96023c032853d1fae02541d984e080cb0e9404a806505d1023e1d2804f0a0a1824201402f9d2e47fc2588021006600bc0278505074a14f414a812f0d8e046c201404f874a14f402783a50686112c9d993151d2d013e06b91831b52013c7bf40698a0a4dc403483a50a7a023c14a812f08961b1c304846b07024eca047ce1f02923fea034c069011e013c70f9182811f0e942014069874a14f426986690cde19dc7a480f90686100a00cc01902ca12cc269403f8c5a0f6a011c6770289007649f8c76802b000c01f84ff004600fc1948505002a084c2838b6104b600741dc813b0821007612d8069186600fc189801c80d3289450b8a27140a014623d8410804700fc283803f027e0c4c0318b61161600762ad81570046007201fc06900a22de4041803f0116207c3f58227011d01465bc80690106022c40f87eb044e0144047d36d03fe1f846b7405196f201a4041859b002a22c45b9805126e220fc047405196f201a400a8b750106022c40f87eb044e1f8402883ea811f1a7c2bd936d22b608dc19e915480d32dc405c80ef16f2090c97a881f242a1ddc047824317b635bc11c821f0006024c61b80691ad903be00a81d916ea2de412192f5103a453441286f7011e2dbc57981a502c101a6186806881732dc404780150172018459040b983b20052047c3f316f102161e2883f027101ce186830f06961a7c04240258422009417b863b058a4684001842d1332091c86280b9020500767ce9022802b045c055801d022e000c00a8313089a1b7c04f85050a0e096c05187df00e62b246ad846523cd01ce316867d0d1617a407f401d803a2dc2011d28516dd0076077801d23d6000a00ec09f01de084400e80150046000c216855d0bce18140d48d1d172235c433f808f0c4a0c04404823500e61942011c0230005045e00e8b788047) (q (ReplayFast.packedGroup 6 0x94093858b0cfa15245de804b018601b406584a7000208d47068e29008a0322000c549065e0cc419e82bf059649843478000809712a43468f031082485440a8cdb1ddd006600c80b0806f03042038df1028a129c076806d006d006600c81730026148c2a480210002015c42087cd237e4c6c02a804a80af15248f240198a9206240b9801900b21f343ef805700420c7c4a9803680b30064291817300aa008200cc5230a9205cc00c806d00b2030c78191df0a350166005815a80330b2c0c48173012e009409380590696006400140598596152406591bf0fa21f4c3fb8847004241b489d86da80af031c0014055880e218c764915901ae01b45aa404b818601b4065403582a643c200bc0030016004c05880bb009e0172009c823058a18f42a080b30a263d1c0e78c7f0006123c24a80a5002603ac46082971265004e46981c88023004c31d805700060154280805900fa09f411a8013002a005c0ec8159006a047c010858d005e18ec10d80110c3a02e4065809b0fee19fc025407d80b2000c009863b00aa140400a805703b2005c0ac9173010e00460108417080e3fbc008813c80b3015c009863b00aa1c5c41a81db03aa256c075824500b1015e009807d0422015a03ec11f0042163400980030a02005c2a28559002a040c28c808680af000c2488013002e086c0f98591083211ba02ac21100270154304817d00261c6c10d8eba802705f402a811f0dc2008402b8073013e01e40938257002600bc448808a80ab0434093817d00aa021c0ec809f015e00bc129867d023e04ac08c8003061e01cc03e839302bd01560be811f024e162433e8003010e01e402a85c702bf140402e40558fda01540ec80ba82b3000c283847900ba000c28381d9026f018c09b80ba82a743d428b905082a302a489c80ec8297148c29380bc828b1a342044069858601a2012c8230049016e282805a828314941914089880e15440444113a142018a017c113005e02ec299805c827f1fb43f0413b96460384167809a82731524374412f89ee034c05b80611b620192068c0d71d7a02f2027c0d100c50006000804e824f00045c5412580020562026c0010099034e00080d280b7000402d4075800201d208fc00117210476000819c82370004268411980020bca08bc00105dd0456000839e8227000421e411180020782086c00102bd042e00081ee820f00040b8410580022efa081c0010fad0406000901281f700047f340f98002221a07ac001131903be0008d1481db00046ab40e7800230c2070c00118f5035e0008d468197000467140c980023062061c00119d103060008d0a817b000467c40bb8002294a05cc001155502de0008ad8816b000461140b180022e0a057c00111a102b60008be4815300046c040a78002310204dc00118cd02660008c98812b000463940938002245a048c0011735023e0008c50811b0004546408b80022cb2043c001169d020e0008bd2810300045b6407980022bfa039c001162d01960008ac280c3000453d405d80022d7a021c001156d00de0008d32806b000401a8017072100d60008d0880131804004402180022e52006c539106900166c481eb201500060008e65104e1f9474980148003000c000809f000a2dec1f98af50c6200d40068a490e5a0ce47e6400d813e00140008b7b07e62bd4318800d04b63f3419a8020806b2bd4318800b04b63f3419c8335149200860308b22800b018c0018001000a0fcc0ec8a4b08a21be45b24005800613ec00185010486027c3708063000a2bc45a8863100422c245b488a90d064bd440e914d23ca010c4c391ef037a076422d82ad05562914355808c8043027c1869340800b4bd440e914d20960052000c0370c66020c113808b103e1fac0108065000a07fc3f0803500ba12c433b8001056601a444188eb122501a618682ba80cb01a40ff806480d300dc041808b006a000440f87eb044e18cc04885a480cb01747b4803480bb020c01a90d3006e18cc113808b103e1fac010800503fe1f842d085871d62089c02f803f15c223ac64a403f85860c3434f810d0cf100de01a808321a600dc2fa80830116207c3f58021000a07fc3f0805f007e2a9c7ba8c62807f020c01080370bea022c40f87eb020d00de01080651a0d00d6041803526e204cc045881f0f723b7c00a4035806a00845a04035806a008416180010aea00fc045881f0fd6089c0ec804726da2d540ff82090fc216842c389471a5e2a7c23d8d130f92005201ac021007e022c40f87eb044e19ec00281ff0fc200d489587e6806b008400282b3044e022c40f87eb03fe1f84360805c8043020c01b800300161a94000806926da008446d937080430e64005863d04e638840548da9061a0e0c0108035058602040b140378106022c40f87eb044e02dc01b40658106089c045881f0fd602da01bc083006e017e9b6857b00e500de001805f092614e4000800b0106022c03480790022023c0588037058618f4043844923323344032813326e1021e043936c80bf0004041806900f2000c005805e811f0004001800b010601a403c80110c7a4c8c043848900bf005412d82c30116207c9b8818500bd021e00081ff0116207c3f58227070e047c2d24079861a01aa034c0030016000431e80950136075c6f1912726e24a041b3916880cb207c3dc80151dbe) (ReplayFast.packedGroup 6 0x9d4014401380021b7c19e8369021200ec001401181b60002006c00911f9002e04e8000801315442a48b62800f083c24040058096135a000c0050006016c093806d0002001c037811f0b120c349c3805f0216002c082802f26da07fc236400780020c34002800300b6001c258812126da165401f400780020c34002938700be000c0348015012e024c06980f880030014001805b0016000400b8009000e0044010810d058a047c009914d0fb6013a003c003000a01b400086a3002e002402d8019000e45b400686b9101e40b45fc849a8027001403687dd022d001e00c80170006001c002806d0012002c17193d702ce004c00a4019800a000c005805b002e01b400482c50a02018c00f810b020a00bc093867d002a03ec026801d01610026002805b001600646c980c70011005e002806d00021a8c001805b006611fc16484b312ba005c023849a802f0014001800b00b604340938001023e16244ae81ff02fa16843f887e50a0212cc164803300da1a8c031802f0046007c0ae8017066e402407040238d72126a010c00500da059c031800b06ee469c0c891d7002a04bc07d807501362c8c80f8098803f00140368065016d004e07d855b0236001403681071f110006001801300320004002800b026a01b402d847f02ce049c0038063003e008401180830122009c0ab83771f11008e017800500da416c3ef81168043006405d401f800a000c00080130032002c08d40138002003600280030016016c0868007024e19f4031800d1b26002682e82d500a5000600280030016016c0868021000e049c33e806300da0024000800d252a364c063905d0292033c7ce802303fe0b54098838702e6005407d814b1dc6004a006c02f001a2c8c05b93e3014d0036017800500da019406e80e127c6039a000c015000200bc00280630012208c01182c500b6049c010858b001601b407d800d05be0b8c32e81ff234a007c09881732092004a00fc005058a05ac000882300b6049c010858b0016043424083c500fa0e6c1c282350e8618742ef87ff0bce04fa006c00500da03ec00082c502d6208c011805b024e00842c5800b021a050c13790a9133a0f141c28235080a187440187d301a21ff40a84009800a00c4163802d018e47d40028031018e016c09380210b16002c0368015032204bc09d400788f200160928007013e0014001830d008600ac08f868b058615ec9b8801f062a0034004810b004a016493b91db01fe0cf4370917d1cf60142003c00500060c34021801f062a0034004810b00b2179c02e8007006d010e00282c3061a00340048fc6800b01cc04f801f062a0034004810b004a001409380a3108201da002c01f00860d04006831500aa047c0318003000a436c004810b004a016403b9277108619fc3b88aaf01dd010e006801f062a015408f806300060014004810b00b2018405a90a101cd0026021801f062a00940068021001201e4022812680f30614186936d00060034015821b215a3a2408e80d88013010c0018055023e01e40938005800a002203cc021003e00940068045808a01e202ac68b003e0094006805900f2017403983350cfe051a028c0fb0029009e01380ac809703948ea4045866a1052021c1d90a15007e02e808b0032003400f805900aa00de04081130175009e2a58082804b096c0ec802e801b0094001800d09f602c2006c05d001a021c04f847b004e050400a402780ba0034043809f08f6009c039803701160d04039868f08c2005201bc001026d00960068087010a027c0408037024e00940ac8051016100de02e8089077202c2012c05d094a009c039868f001a021c042804b00b203343db87bf0f76453441880250232022c0ec8f170161009e02e800d010e4db4108812726e204cc0ff8ded004100961628155004100360258015004a1014046863d0006003438d8493106e0c6c2af834323190036006808d00b2022c05d805d02ea0cdc058854900fd005e5918337016d003631e800d002e0052012c015011a009c01280ba804f18f40068016804b02340178025004e049c01081191db500960178059004a2d5404a8549066e459c0214025804a0cdc022402580b2206401287cb02ea00da046c63d0006027c0ec80471faa0d94046806b002a0e64710840500421ff4058408d86ce075a032c06100ca36c4046406f81424db2013c00300de009c8148343067502261dd8010810b021c298805c80b3027c3128020804f124c01340578aa22d9a00fc01900da007c03c802f00ba015433f811f004204043ba83110601007e35c82c5003e163c6a0807d06e6402c001401f80ae007c042405780da12dc02c8056810b1a7435c806d1b66015a00fc2c500da3f1c001801f09f6450c4cf824a80fb0b141114059858a2f0a02bc2c50259015603c83390175013e85b80208087031428e81750085012e33f805c808b013c59140379646361c04a40258a4a389200cc0011cbd004e7f080c28003076400a8025024e008400981110296000400c86b901ea02a40608549080e253408f8037011e0b2c1988235048e38cc40187d30a2605440428128806f03042038549004a049c2c5867d0d1e00dc33082bf12a20cb43e9833d108e3322000c013003200940938021000202f420380891b22035c3ff806d0fda1eec08a8b550dc6038c05f40018042))) (q (ReplayFast.packedGroup 4 0x2c2b0814d000a435c15290fc800b0004005833d0dbe11341b481090022001c0028015001a0534007829921f9003e000800b089a02ac36f833d0022001c1b48109000a0054006814d21fa11ac324400d8002002c22686df067a0da40848007000a00540088f9d015603f40064007802a000436f833d06d201c400780030a0a002c00385430da2267c0848013057a09d41728dd5007209dc1358253089a0ddc8d380ab22e60fec02480111f3a100415783f51d3206c49f080fd007a0a3c1df80351e4e03dc087814f0e9e21b47c740138002000c005899f0026141442b801711bd001e00080030dbe0cf4005800f133e004c03883690a0a001c6ff884b0032282400b91ca80330fd41b5401781be0002003c00100061b7c19e800b001e267c0088ec506d2042416f82e50cd60b2442b82bd07ea07ec003400f80021b7c19e83690212002c00b80e9014a074c0018505001e03c48d682de801f0054000844d0016005c02586df000600447ce833d1c760da414c8285007a019c00c840107ea0fec1df800f009200d402080f702464acc03d401980021134005801700961b7c19e83690532004405580fd0e7e015c87e401780021b7c19e836902120af4000833d00e20044762800300d6005c33581fb07ea215a00bc0010dbe0cf41b482dd05be) (q (ReplayFast.packedGroup 2 0x2ac00040078006000427f80070016006c782855b086d001e00d80070b8208c439f840107ea0fec79e90ef21ce035487c4007802a001c005800d0011001e000800701ca03a40058561000a435c4cf844d00063e741a6905d2046096c0318157051a04e458f400780021134003400d889a0002003c0e501d2) (ReplayFast.packedGroup 0 0x418980110002000c27f800b0012001c00280f28013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38208 : (runProg 6 (evenMask 217) (s38208,get4 s38208 0) p38208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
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
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h76 h80 h84 h90 h94 h96 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,Z7185,(R u1 Z4 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4847 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u108 Z1864 108),Z5425,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2695,Z6192,Z2695,Z2695⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4102,(R Z7588 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z4969,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2049,(R (R Z5562 u109 109) u117 117),Z2049,Z2049⟩,⟨Z3018,(R Z6552 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4350,(R Z7769 u99 99),(R u71 Z364 71)⟩,⟨Z1388,(R (R Z5088 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u108 Z2279 108),Z5741,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3352,(R Z6772 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z623,(R Z4684 u120 120),Z623,Z623⟩,⟨(R u65 Z1703 65),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2497 108),(R Z5850 u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3603,(R Z6900 u55 55),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7252 u28 28),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R Z4873 u76 76) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1926,(R Z5470 u120 120),Z1926,Z1926⟩,⟨(R Z2744 u61 61),Z6260,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z268,(R (R Z4148 u20 20) u84 84),Z7641,Z268⟩,⟨(R u71 Z1172 71),(R Z5004 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u120 120),Z5656,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3060 121),(R Z6628 u55 55),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4482 u109 109),(R Z7824 u99 99),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R (R (R Z5107 u20 20) u84 84) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2348,(R Z5770 u117 117),Z2348,Z2348⟩,⟨Z3390,Z6827,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4748 u76 76) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1744,(R Z5227 u109 109),Z1744,Z1744⟩,⟨Z2582,Z5956,Z2582,Z2582⟩,⟨Z3656,Z6990,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,Z7290,(R u1 Z39 1)⟩,⟨Z1047,(R (R Z4910 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1965,Z5492,Z1965,Z1965⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6404,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4170 u20 20) u84 84),(R Z7692 u28 28),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R Z5026 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u44 44),Z5688,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3193 62),Z6717,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z473,(R Z4560 u109 109),Z473,Z473⟩,⟨(R u63 Z1566 63),(R (R Z5138 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2394 126),Z5797,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R Z6849 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4772 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1763,(R Z5269 u109 109),Z1763,Z1763⟩,⟨Z2613,Z6020,Z2613,Z2613⟩,⟨Z3715,(R Z7046 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,(R Z4013 u76 76),Z7506,Z88⟩,⟨Z1087,Z4931,Z1087,Z1087⟩,⟨(R u7 Z1995 7),(R Z5534 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6476,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4212,(R Z7743 u28 28),(R u71 Z328 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5047 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2209,(R Z5714 u120 120),Z2209,Z2209⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6740,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z535,(R Z4627 u109 109),Z535,Z535⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5821 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3521,Z6881,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R Z4817 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R Z5294 u117 117),Z1828,Z1828⟩,⟨(R Z2663 u99 99),(R Z6100 u55 55),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3760,Z7147,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R Z7220 u99 99),(R u1 Z11 1)⟩,⟨(R u90 Z895 90),(R Z4854 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1885,Z5443,Z1885,Z1885⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6208 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4121 u20 20) u84 84),(R Z7592 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z4975 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2054,(R Z5568 u117 117),Z2054,Z2054⟩,⟨(R u57 Z3022 57),(R (R Z6568 u28 28) u55 55),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4374,(R Z7777 u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1392,(R (R Z5093 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5748 u117 117),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3359,Z6804,Z3359,Z3359⟩⟩,⟨⟨Z631,(R Z4716 u117 117),Z631,Z631⟩,⟨Z1717,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1717,Z1717⟩,⟨(R u57 Z2509 57),(R (R Z5857 u117 117) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z6914,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R Z7258 u99 99),(R u65 Z27 65)⟩,⟨Z961,(R (R Z4881 u76 76) u109 109),Z961,Z961⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨(R u62 Z2780 62),Z6276,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z288,(R (R Z4153 u20 20) u84 84),(R Z7647 u28 28),Z288⟩,⟨Z1182,(R Z5009 u120 120),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5663,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6652 u55 55) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R (R Z7831 u55 55) u99 99),(R u65 Z427 65)⟩,⟨Z1487,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1487,Z1487⟩,⟨(R u62 Z2358 62),(R Z5776 u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3417,Z6834,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1751,(R Z5231 u117 117),Z1751,Z1751⟩,⟨Z2590,Z5968,Z2590,Z2590⟩,⟨Z3666,(R Z6998 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3895 u76 76),(R Z7333 u28 28),(R u1 Z44 1)⟩,⟨Z1070,(R (R Z4914 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1971,(R Z5500 u120 120),Z1971,Z1971⟩,⟨(R (R Z2876 u120 120) u127 127),Z6420,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7707,(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5031 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2166 108),(R Z5695 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3198 126),Z6722,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4578 u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1574 u32 32),(R (R Z5143 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 Z2404 63),(R Z5803 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3454,Z6858,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4781 u76 76) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z5277 u109 109),Z1773,Z1773⟩,⟨(R Z2634 u55 55),Z6032,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3722,Z7090,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u76 76),Z7517,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5542,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6500,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4224 u109 109),(R (R Z7749 u28 28) u99 99),(R u71 Z332 71)⟩,⟨Z1355,(R (R Z5059 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u108 Z2219 108),Z5723,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3320,Z6745,Z3320,Z3320⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4639 u109 109) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2456,(R Z5826 u109 109),Z2456,Z2456⟩,⟨Z3546,Z6887,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z827 1),(R Z4821 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1837,(R Z5300 u120 120),Z1837,Z1837⟩,⟨Z2667,Z6128,Z2667,Z2667⟩,⟨Z3775,(R Z7155 u99 99),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R Z7228 u28 28),(R u1 Z15 1)⟩,⟨(R u90 Z908 90),(R Z4862 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1898,(R Z5451 u120 120),Z1898,Z1898⟩,⟨(R (R Z2718 u84 84) u120 120),Z6224,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4130 u20 20) u84 84),(R Z7605 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z4992,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,(R Z5574 u120 120),Z2061,Z2061⟩,⟨(R u57 Z3032 57),Z6584,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u109 109),(R Z7800 u99 99),(R u1 Z389 1)⟩,⟨(R u96 Z1427 96),(R (R Z5097 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5755,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3376,Z6810,Z3376,Z3376⟩⟩,⟨⟨(R Z650 u109 109),(R Z4734 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1726,(R (R Z5185 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z5866 u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z6953,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7270,(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z4891 u76 76) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1953,Z5479,Z1953,Z1953⟩,⟨(R u62 Z2787 62),Z6352,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z292,(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7660 u99 99),Z292⟩,⟨(R Z1205 u20 20),Z5015,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),Z5670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3114 108),Z6680,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z436,Z4518,Z7846,Z436⟩,⟨(R Z1498 u94 94),(R (R Z5128 u20 20) u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2365 62),(R Z5784 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R Z6840 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z705,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z705,Z705⟩,⟨Z1755,(R Z5255 u120 120),Z1755,Z1755⟩,⟨Z2599,Z5988,Z2599,Z2599⟩,⟨Z3690,Z7011,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R Z7357 u28 28),(R u65 Z64 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1975,(R Z5506 u120 120),Z1975,Z1975⟩,⟨(R (R Z2900 u55 55) u64 64),Z6440,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4181 u20 20) u84 84),Z7725,(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),Z5036,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z5700,Z2180,Z2180⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6726,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z496,(R Z4592 u109 109),Z496,Z496⟩,⟨(R u96 Z1584 96),(R (R Z5148 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u63 Z2413 63),Z5809,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,(R Z6864 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),(R Z4802 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R Z5282 u120 120),Z1790,Z1790⟩,⟨Z2644,Z6056,Z2644,Z2644⟩,⟨Z3738,(R Z7121 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R Z4042 u76 76),(R Z7539 u99 99),Z141⟩,⟨Z1112,Z4956,Z1112,Z1112⟩,⟨Z2030,(R Z5548 u120 120),Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z6516,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4244 u120 120),(R Z7754 u28 28),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5064 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2234,(R Z5730 u109 109),Z2234,Z2234⟩,⟨Z3326,Z6751,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4660 u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1668 1),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R Z5833 u109 109) u117 117),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3575,(R Z6891 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),(R Z4838 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1855 108),(R (R Z5307 u117 117) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2672,Z6148,Z2672,Z2672⟩,⟨Z3782,Z7164,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,Z7246,(R u65 Z19 65)⟩,⟨Z917,(R Z4869 u76 76),Z917,Z917⟩,⟨(R (R Z1922 u109 109) u117 117),Z5462,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2738,Z6245,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4136 u20 20) u84 84),(R Z7613 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4998 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2078,(R Z5584 u120 120),Z2078,Z2078⟩,⟨(R u121 Z3047 121),(R Z6604 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4472,(R Z7811 u55 55),(R u1 Z402 1)⟩,⟨Z1455,(R (R Z5103 u20 20) u84 84),Z1455,Z1455⟩,⟨(R Z2316 u61 61),(R (R Z5764 u109 109) u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3384,Z6818,Z3384,Z3384⟩⟩,⟨⟨Z661,(R Z4740 u76 76),Z661,Z661⟩,⟨Z1739,Z5216,Z1739,Z1739⟩,⟨(R Z2556 u117 117),Z5890,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z6976,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R Z7275 u99 99),Z35⟩,⟨Z1032,(R (R Z4904 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1957,(R Z5486 u109 109),Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z6380,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,(R (R Z4165 u20 20) u84 84),(R Z7677 u55 55),Z296⟩,⟨(R u96 Z1210 96),(R Z5021 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2131 u109 109),Z5678,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6708 u55 55),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4542 u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1520 62),(R (R Z5133 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2388 126),(R (R Z5792 u109 109) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,(R Z6845 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z5262,Z1759,Z1759⟩,⟨(R Z2608 u122 122),(R Z6001 u99 99),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3708,(R Z7026 u55 55),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u76 76),Z7367,(R u65 Z68 65)⟩,⟨Z1079,Z4926,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z5528 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2936 57),Z6460,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4195,(R Z7739 u28 28),(R u71 Z324 71)⟩,⟨(R u90 Z1322 90),Z5040,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2202,(R Z5709 u109 109),Z2202,Z2202⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6735,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z514,(R Z4610 u120 120),Z514,Z514⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5152 u20 20) u84 84),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2432,(R Z5817 u109 109),Z2432,Z2432⟩,⟨Z3505,Z6872,Z3505,Z3505⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4807 u76 76),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1821,(R (R Z5288 u109 109) u117 117),Z1821,Z1821⟩,⟨Z2657,Z6080,Z2657,Z2657⟩,⟨Z3756,(R Z7132 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z163,Z4064,(R Z7550 u99 99),Z163⟩,⟨Z1121,(R Z4963 u120 120),Z1121,Z1121⟩,⟨Z2042,(R Z5555 u117 117),Z2042,Z2042⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6541 u28 28) u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z4332,(R (R Z7762 u28 28) u55 55),(R u7 Z344 7)⟩,⟨Z1376,(R (R Z5068 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 Z2271 108),Z5736,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3337,(R Z6757 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z615,Z4668,Z615,Z615⟩,⟨(R u1 Z1675 1),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z5841,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3593,Z6895,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z4842 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,Z5420,Z1860,Z1860⟩,⟨Z2680,(R Z6168 u55 55),Z2680,Z2680⟩,⟨Z3799,Z7176,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R Z7208 u99 99),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z4850 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1867 u99 99),Z5426,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2700,(R Z6193 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R Z189 u76 76),(R Z4108 u117 117),(R Z7589 u28 28),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),(R Z4971 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,(R (R Z5563 u109 109) u120 120),Z2050,Z2050⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6557 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4356 u117 117),Z7773,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1389,(R (R Z5090 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u108 Z2280 108),(R Z5743 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3353,Z6794,Z3353,Z3353⟩⟩,⟨⟨Z625,(R (R Z4710 u117 117) u120 120),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5853 u117 117),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3609,Z6901,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7254 u28 28),(R u65 Z24 65)⟩,⟨(R Z942 u20 20),(R Z4874 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,Z5471,Z1928,Z1928⟩,⟨Z2772,Z6264,Z2772,Z2772⟩⟩,⟨⟨Z269,(R (R Z4150 u20 20) u84 84),(R Z7643 u28 28),Z269⟩,⟨(R u71 Z1174 71),Z5005,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5659 u117 117),Z2083,Z2083⟩,⟨(R Z3069 u127 127),(R Z6632 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4484 u109 109),(R Z7825 u99 99),(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),(R (R Z5108 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2351 62),(R Z5771 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3412,(R Z6829 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z683,(R (R (R Z4751 u20 20) u76 76) u84 84),Z683,Z683⟩,⟨Z1746,Z5228,Z1746,Z1746⟩,⟨Z2585,Z5957,Z2585,Z2585⟩,⟨Z3658,(R Z6993 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R Z7292 u55 55),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z4911 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1966,(R Z5495 u117 117),Z1966,Z1966⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6408,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4171 u20 20) u84 84),(R (R Z7696 u28 28) u55 55),(R u7 Z311 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5027,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,(R Z5689 u117 117),Z2161,Z2161⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6718,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z4564,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1568 63),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2396 u109 109),(R Z5798 u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3446,Z6851,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4776 u76 76) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1764,(R Z5273 u117 117),Z1764,Z1764⟩,⟨Z2623,Z6024,Z2623,Z2623⟩,⟨Z3716,Z7047,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4014 u76 76),Z7507,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z4932,Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z5538 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6484,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4216,(R Z7745 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5051 u117 117) u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2212 u44 44),Z5715,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R Z6741 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z540 u76 76),(R Z4630 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1650 96),(R (R Z5158 u20 20) u84 84),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2452 u127 127),(R Z5823 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3524,(R Z6883 u55 55),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4818 u76 76) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z5295 u120 120),Z1830,Z1830⟩,⟨(R Z2664 u99 99),Z6104,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3761,Z7150,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,Z7222,(R u1 Z12 1)⟩,⟨Z897,(R (R Z4855 u76 76) u117 117),Z897,Z897⟩,⟨Z1888,Z5444,Z1888,Z1888⟩,⟨(R (R Z2715 u84 84) u120 120),Z6209,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4122 u20 20) u84 84),(R Z7594 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z4976 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,(R Z5569 u120 120),Z2055,Z2055⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6572,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4376,(R Z7780 u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1393,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1393,Z1393⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5750 u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3372,Z6806,Z3372,Z3372⟩⟩,⟨⟨Z646,(R Z4722 u120 120),Z646,Z646⟩,⟨Z1720,(R (R Z5181 u20 20) u84 84),Z1720,Z1720⟩,⟨(R u57 Z2512 57),(R Z5858 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z6920,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,Z7262,(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R Z4885 u76 76) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1945,Z5476,Z1945,Z1945⟩,⟨(R u62 Z2781 62),Z6281,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z289,(R (R Z4154 u20 20) u84 84),(R Z7650 u28 28),Z289⟩,⟨Z1186,Z5010,Z1186,Z1186⟩,⟨(R u57 Z2097 57),Z5665,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6656,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4500 u117 117),Z7834,(R u65 Z428 65)⟩,⟨(R Z1495 u94 94),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2360 62),Z5777,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,Z6836,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1752,(R Z5232 u120 120),Z1752,Z1752⟩,⟨Z2593,Z5976,Z2593,Z2593⟩,⟨Z3670,(R Z6999 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3903 u20 20) u84 84),Z7334,(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R (R Z4915 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,Z5501,Z1972,Z1972⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6424 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7710,(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),(R (R Z5032 u109 109) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2173 108),Z5696,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3201 126),Z6723,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4579 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u96 Z1580 96),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u63 Z2407 63),(R Z5804 u120 120),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3489,Z6860,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z746 71),(R Z4782 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z5278,Z1787,Z1787⟩,⟨(R Z2635 u55 55),Z6040,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3733,(R Z7097 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u76 76),Z7520,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,Z4952,Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R Z5543 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6504,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4228,(R (R Z7751 u28 28) u99 99),(R u71 Z333 71)⟩,⟨Z1358,(R (R Z5061 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u108 Z2221 108),(R Z5725 u109 109),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3321,Z6746,Z3321,Z3321⟩⟩,⟨⟨Z545,(R Z4642 u109 109),Z545,Z545⟩,⟨Z1659,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1659,Z1659⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5828 u109 109) u117 117),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3547,Z6888,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4822 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u44 44),Z5301,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2668,(R Z6132 u28 28),Z2668,Z2668⟩,⟨Z3776,(R Z7156 u99 99),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R Z7231 u99 99),(R u1 Z16 1)⟩,⟨Z909,(R (R Z4864 u76 76) u117 117),Z909,Z909⟩,⟨(R Z1919 u109 109),Z5454,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2725,(R Z6232 u55 55),Z2725,Z2725⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4131 u20 20) u84 84),Z7607,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z4993,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,Z5575,Z2067,Z2067⟩,⟨(R u57 Z3033 57),Z6592,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4408 u117 117),(R Z7801 u99 99),(R u1 Z392 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2297,(R Z5757 u117 117),Z2297,Z2297⟩,⟨Z3378,(R Z6811 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u109 109),(R Z4736 u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1729,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R (R Z5869 u117 117) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z6954,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7271 u55 55),(R u65 Z32 65)⟩,⟨Z969,(R Z4892 u76 76),Z969,Z969⟩,⟨Z1954,(R Z5481 u109 109),Z1954,Z1954⟩,⟨(R u62 Z2789 62),Z6356,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z293,(R (R Z4162 u20 20) u84 84),Z7662,Z293⟩,⟨(R Z1206 u32 32),(R Z5017 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2119 121),(R Z5672 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3116 108),Z6684,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z440,Z4520,(R Z7847 u55 55),Z440⟩,⟨Z1499,(R (R Z5129 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u62 Z2367 62),(R Z5786 u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3428,(R (R Z6841 u28 28) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z5259,Z1756,Z1756⟩,⟨Z2602,(R Z5992 u28 28),Z2602,Z2602⟩,⟨Z3691,Z7014,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7359 u28 28),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z4919 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1976,Z5521,Z1976,Z1976⟩,⟨(R Z2904 u64 64),(R Z6448 u55 55),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4182 u20 20) u84 84),(R (R Z7734 u28 28) u99 99),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z5037,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u122 122),(R (R Z5702 u117 117) u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3230 63),Z6729,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z499,Z4594,Z499,Z499⟩,⟨(R u96 Z1585 96),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u63 Z2415 63),(R (R Z5811 u117 117) u120 120),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,(R Z6866 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4803 u76 76),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1791,Z5283,Z1791,Z1791⟩,⟨Z2646,Z6060,Z2646,Z2646⟩,⟨Z3739,Z7123,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4050 u20 20) u84 84),Z7541,Z156⟩,⟨Z1114,Z4957,Z1114,Z1114⟩,⟨Z2035,Z5549,Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z6524,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R Z7757 u28 28),(R u7 Z338 7)⟩,⟨Z1372,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1372,Z1372⟩,⟨(R Z2241 u99 99),Z5732,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3328,Z6753,Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z4662 u120 120),Z599,Z599⟩,⟨(R u1 Z1669 1),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u108 Z2481 108),Z5838,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3579,Z6892,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R Z4839 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1856,(R Z5308 u117 117),Z1856,Z1856⟩,⟨Z2674,Z6149,Z2674,Z2674⟩,⟨Z3784,Z7165,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7248 u28 28),(R u65 Z20 65)⟩,⟨Z932,(R Z4870 u76 76),Z932,Z932⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5465 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2740 u55 55) u61 61),Z6248,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4142 u20 20) u84 84),(R Z7616 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u120 120),Z5653,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),Z6609,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4474,(R Z7818 u99 99),(R u1 Z404 1)⟩,⟨Z1458,(R (R Z5104 u20 20) u84 84),Z1458,Z1458⟩,⟨(R Z2318 u61 61),(R (R Z5765 u109 109) u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3385,Z6821,Z3385,Z3385⟩⟩,⟨⟨Z669,(R Z4742 u76 76),Z669,Z669⟩,⟨Z1740,Z5220,Z1740,Z1740⟩,⟨Z2560,(R Z5926 u99 99),Z2560,Z2560⟩,⟨Z3649,Z6980,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R Z7276 u99 99),(R u1 Z36 1)⟩,⟨Z1038,(R (R Z4906 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1961,Z5488,Z1961,Z1961⟩,⟨(R u126 Z2816 126),Z6384,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,(R (R Z4166 u20 20) u84 84),Z7680,Z297⟩,⟨(R u96 Z1222 96),Z5022,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2136,(R Z5680 u109 109),Z2136,Z2136⟩,⟨(R u62 Z3190 62),(R Z6712 u55 55),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z462,Z4548,Z462,Z462⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u126 Z2390 126),(R (R Z5793 u109 109) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3439,(R Z6846 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z5264 u117 117),Z1760,Z1760⟩,⟨(R Z2610 u122 122),(R Z6004 u99 99),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3710,Z7029,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4006 u76 76),(R Z7370 u99 99),(R u65 Z69 65)⟩,⟨Z1081,Z4927,Z1081,Z1081⟩,⟨(R u7 Z1986 7),(R Z5529 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6464,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4196,(R (R Z7740 u28 28) u55 55),(R u71 Z325 71)⟩,⟨(R u90 Z1328 90),(R Z5043 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2206,Z5710,Z2206,Z2206⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6737,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,Z4614,Z515,Z515⟩,⟨(R u96 Z1639 96),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5818 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3506,Z6875,Z3506,Z3506⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4811 u76 76),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1822,(R (R Z5289 u109 109) u120 120),Z1822,Z1822⟩,⟨(R Z2660 u99 99),Z6084,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3757,(R Z7135 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4074,Z7559,(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),Z4964,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z5557,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6544 u28 28) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4340 u109 109),(R Z7766 u28 28),(R u71 Z361 71)⟩,⟨Z1378,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1378,Z1378⟩,⟨(R u108 Z2273 108),Z5738,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3339,Z6759,Z3339,Z3339⟩⟩,⟨⟨Z618,(R Z4680 u117 117),Z618,Z618⟩,⟨(R u65 Z1692 65),(R (R Z5172 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2489 80),(R Z5843 u117 117),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3594,Z6896,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),(R Z4843 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1861 108),Z5422,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2683,Z6172,Z2683,Z2683⟩,⟨Z3801,(R Z7178 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7210,(R u1 Z6 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4851 u76 76) u109 109),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1871,(R Z5427 u117 117),Z1871,Z1871⟩,⟨Z2706,(R Z6196 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R Z190 u84 84),(R Z4110 u120 120),(R (R Z7590 u28 28) u99 99),(R Z190 u84 84)⟩,⟨Z1129,Z4973,Z1129,Z1129⟩,⟨Z2052,(R Z5564 u109 109),Z2052,Z2052⟩,⟨(R u57 Z3020 57),(R Z6560 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4358 u120 120),Z7774,(R u71 Z366 71)⟩,⟨Z1390,(R (R Z5091 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u108 Z2282 108),(R Z5744 u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3355,Z6795,Z3355,Z3355⟩⟩,⟨⟨Z626,(R (R Z4711 u117 117) u120 120),Z626,Z626⟩,⟨(R Z1706 u99 99),(R (R Z5178 u20 20) u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5854 u120 120),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3610,(R Z6910 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R Z7255 u28 28),(R u65 Z25 65)⟩,⟨Z943,(R (R Z4876 u76 76) u109 109),Z943,Z943⟩,⟨Z1931,(R Z5473 u109 109),Z1931,Z1931⟩,⟨(R u62 Z2774 62),(R Z6268 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z270,(R (R Z4151 u20 20) u84 84),(R (R Z7645 u28 28) u99 99),Z270⟩,⟨(R u71 Z1175 71),Z5006,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5660 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z6636 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),Z4488,(R (R Z7826 u55 55) u99 99),(R u65 Z422 65)⟩,⟨(R Z1472 u61 61),(R (R Z5109 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2354 62),Z5772,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R Z6832 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z685,(R (R (R Z4753 u20 20) u76 76) u84 84),Z685,Z685⟩,⟨Z1749,Z5229,Z1749,Z1749⟩,⟨Z2586,Z5960,Z2586,Z2586⟩,⟨Z3661,(R Z6995 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,Z7320,(R u1 Z41 1)⟩,⟨Z1051,(R (R Z4912 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1968,(R Z5496 u120 120),Z1968,Z1968⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6412 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4172 u20 20) u84 84),(R Z7698 u99 99),(R u7 Z312 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5029 u109 109),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2162 u44 44),Z5693,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3195 126),Z6719,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4570,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1571 63),(R (R Z5141 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2401,(R Z5799 u120 120),Z2401,Z2401⟩,⟨Z3447,(R Z6856 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4778 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1768,(R Z5274 u120 120),Z1768,Z1768⟩,⟨Z2629,(R Z6028 u55 55),Z2629,Z2629⟩,⟨Z3718,Z7048,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4018 u76 76) u109 109),Z7510,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,(R Z4933 u117 117),Z1101,Z1101⟩,⟨(R u71 Z2012 71),(R Z5539 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),Z6488,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4218,(R Z7746 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5052 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2214 u44 44),Z5719,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,Z6742,Z3318,Z3318⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4636 u109 109) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 (R u80 Z1651 80) 96),(R (R Z5159 u20 20) u84 84),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5824 u109 109) u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3528,Z6884,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),(R Z4819 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z5296,Z1831,Z1831⟩,⟨(R Z2665 u99 99),Z6120,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3762,(R Z7152 u99 99),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,Z7224,(R u1 Z13 1)⟩,⟨(R u90 Z899 90),(R (R Z4856 u76 76) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1893,Z5448,Z1893,Z1893⟩,⟨(R Z2716 u84 84),Z6212,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4123 u20 20) u84 84),(R Z7595 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z4977,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2056,Z5570,Z2056,Z2056⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6576 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4380,Z7789,(R u71 Z370 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z5095 u20 20) u84 84),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z5753 u109 109),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3373,Z6807,Z3373,Z3373⟩⟩,⟨⟨(R Z647 u109 109),(R Z4724 u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1723,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z5860 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z6922 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R Z7265 u99 99),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z4886 u76 76) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1950,(R Z5477 u117 117),Z1950,Z1950⟩,⟨(R u62 Z2783 62),Z6284,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z290,(R (R Z4155 u20 20) u84 84),(R (R Z7651 u28 28) u55 55),Z290⟩,⟨Z1198,(R Z5013 u109 109),Z1198,Z1198⟩,⟨(R u57 Z2102 57),Z5666,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u108 Z3105 108),Z6664,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4504 u120 120),(R Z7836 u55 55),(R u65 Z430 65)⟩,⟨(R Z1496 u94 94),(R (R Z5113 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2362 62),(R Z5779 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,Z6837,Z3424,Z3424⟩⟩,⟨⟨Z696,(R (R (R Z4758 u20 20) u76 76) u84 84),Z696,Z696⟩,⟨Z1753,Z5233,Z1753,Z1753⟩,⟨Z2596,Z5980,Z2596,Z2596⟩,⟨Z3675,(R (R Z7000 u28 28) u55 55),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R Z7343 u28 28),(R u65 Z62 65)⟩,⟨(R Z1073 u117 117),(R (R Z4916 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1973,(R (R Z5503 u117 117) u120 120),Z1973,Z1973⟩,⟨Z2897,Z6428,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R Z7713 u99 99),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5033 u109 109) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),(R Z5698 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3202 126),(R Z6724 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4584,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1581 96),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u63 Z2409 63),Z5805,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3491,Z6861,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z748 71),(R Z4799 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z5279,Z1788,Z1788⟩,⟨Z2640,Z6048,Z2640,Z2640⟩,⟨Z3735,(R Z7100 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u76 76),(R (R Z7524 u28 28) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z4954,Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5546,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z6508 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R Z4240 u117 117),(R (R Z7752 u28 28) u99 99),Z334⟩,⟨Z1361,(R (R Z5062 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u108 Z2222 108),(R (R Z5728 u109 109) u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3322,(R Z6747 u55 55),Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z4644 u109 109),Z548,Z548⟩,⟨(R u1 Z1663 1),(R (R Z5163 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R Z5829 u109 109) u120 120),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3550,Z6889,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4823 u76 76) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1842 u44 44),(R Z5303 u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2669,Z6136,Z2669,Z2669⟩,⟨Z3778,Z7158,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R Z7241 u99 99),(R u1 Z17 1)⟩,⟨(R u90 Z910 90),(R Z4866 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1920 u117 117),(R Z5456 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2726,Z6240,Z2726,Z2726⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4132 u20 20) u84 84),Z7610,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4994 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,(R Z5577 u117 117),Z2069,Z2069⟩,⟨(R u57 Z3034 57),Z6596,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4411 u120 120),Z7809,(R u1 Z398 1)⟩,⟨Z1447,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1447,Z1447⟩,⟨Z2306,Z5759,Z2306,Z2306⟩,⟨Z3380,Z6813,Z3380,Z3380⟩⟩,⟨⟨Z652,(R Z4737 u76 76),Z652,Z652⟩,⟨Z1734,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1734,Z1734⟩,⟨(R u121 Z2547 121),Z5874,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z6957,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R Z7272 u99 99),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z4895 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1955,(R Z5482 u109 109),Z1955,Z1955⟩,⟨(R u62 Z2790 62),Z6360,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z294,(R (R Z4163 u20 20) u84 84),Z7665,Z294⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5018 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z5673,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u108 Z3117 108),(R Z6688 u55 55),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z444,Z4528,(R Z7852 u55 55),Z444⟩,⟨(R u62 Z1509 62),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),(R Z5790 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3430,(R Z6842 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R Z5260 u109 109),Z1757,Z1757⟩,⟨Z2605,Z5996,Z2605,Z2605⟩,⟨Z3696,(R Z7017 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3982 u76 76),(R Z7360 u28 28),(R u65 Z66 65)⟩,⟨Z1077,Z4922,Z1077,Z1077⟩,⟨Z1977,Z5523,Z1977,Z1977⟩,⟨(R u57 Z2933 57),Z6452,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4183 u20 20) u84 84),(R Z7736 u28 28),(R u71 Z321 71)⟩,⟨(R u90 Z1316 90),(R Z5038 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2189,(R Z5703 u117 117),Z2189,Z2189⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6731,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z500,Z4598,Z500,Z500⟩,⟨(R Z1605 u127 127),(R (R Z5150 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2417 63),(R Z5812 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3501,(R Z6867 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4804 u76 76),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1818,(R Z5285 u109 109),Z1818,Z1818⟩,⟨Z2648,Z6068,Z2648,Z2648⟩,⟨Z3752,(R Z7128 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4052 u20 20) u84 84),Z7544,Z159⟩,⟨Z1115,(R Z4958 u109 109),Z1115,Z1115⟩,⟨Z2036,(R Z5551 u109 109),Z2036,Z2036⟩,⟨(R u121 Z2962 121),(R Z6532 u55 55),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4322,(R Z7760 u28 28),(R u7 Z340 7)⟩,⟨Z1373,(R (R Z5066 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u108 Z2269 108),(R Z5734 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3333,(R Z6754 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z609,(R Z4663 u120 120),Z609,Z609⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2485 108),(R Z5839 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3589,Z6893,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R Z4840 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1858 108),(R Z5310 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2677,Z6152,Z2677,Z2677⟩,⟨Z3787,(R Z7171 u55 55),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7249 u28 28),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z4871 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z5467,Z1924,Z1924⟩,⟨(R (R Z2741 u55 55) u61 61),Z6252,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨Z247,(R (R Z4144 u20 20) u84 84),Z7625,Z247⟩,⟨(R u71 Z1169 71),Z5002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),Z5654,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3058 121),Z6612,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4476,(R Z7820 u99 99),(R u1 Z405 1)⟩,⟨Z1461,(R (R Z5105 u20 20) u84 84),Z1461,Z1461⟩,⟨(R Z2319 u61 61),(R Z5766 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3386,(R Z6822 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4743 u76 76) u109 109),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1741,Z5224,Z1741,Z1741⟩,⟨Z2576,Z5934,Z2576,Z2576⟩,⟨Z3651,(R Z6982 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7284,(R u1 Z37 1)⟩,⟨Z1044,(R (R Z4907 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1962,(R Z5490 u117 117),Z1962,Z1962⟩,⟨(R u126 Z2818 126),Z6392,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,(R (R Z4167 u20 20) u84 84),(R Z7689 u28 28),Z298⟩,⟨(R (R Z1231 u84 84) u120 120),Z5023,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2157 u44 44),(R (R Z5683 u109 109) u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3191 62),Z6713,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z464 u26 26),Z4554,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1553,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z5794 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,(R (R Z6847 u28 28) u55 55),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R Z5265 u120 120),Z1761,Z1761⟩,⟨(R Z2611 u122 122),Z6008,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3712,(R Z7035 u55 55),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4008 u76 76),Z7372,(R u65 Z70 65)⟩,⟨Z1082,Z4928,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5532,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6468 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4197,(R (R Z7741 u28 28) u99 99),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5044 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2207,Z5711,Z2207,Z2207⟩,⟨(R u126 Z3302 126),(R Z6738 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z518,(R Z4624 u109 109),Z518,Z518⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2449 u109 109),(R (R Z5819 u109 109) u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3517,Z6876,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4814 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1824,(R Z5290 u109 109),Z1824,Z1824⟩,⟨Z2661,Z6089,Z2661,Z2661⟩,⟨Z3758,(R Z7138 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4076,(R Z7568 u28 28),(R Z165 u20 20)⟩,⟨(R Z1124 u94 94),Z4967,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,(R Z5560 u109 109),Z2047,Z2047⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4342,(R (R Z7767 u28 28) u55 55),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1384,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1384,Z1384⟩,⟨(R u108 Z2274 108),(R Z5739 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3341,Z6762,Z3341,Z3341⟩⟩,⟨⟨Z620,(R Z4682 u120 120),Z620,Z620⟩,⟨(R u65 Z1694 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2491 108),(R (R Z5847 u117 117) u120 120),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3595,Z6898,Z3595,Z3595⟩⟩,⟨⟨Z859,(R (R Z4845 u76 76) u117 117),Z859,Z859⟩,⟨(R u108 Z1862 108),(R Z5423 u109 109),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2689 u20 20),Z6184,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3803,Z7179,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R Z7217 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z4852 u76 76),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1879,Z5429,Z1879,Z1879⟩,⟨(R Z2713 u120 120),Z6200,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4116,(R Z7591 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z4974,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,Z5566,Z2053,Z2053⟩,⟨(R u57 Z3021 57),(R Z6564 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4359 u120 120),(R Z7775 u55 55),(R u71 Z367 71)⟩,⟨Z1391,(R (R Z5092 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u108 Z2285 108),(R (R Z5747 u117 117) u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩,⟨⟨Z628,(R (R Z4712 u117 117) u120 120),Z628,Z628⟩,⟨Z1712,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1712,Z1712⟩,⟨Z2507,Z5855,Z2507,Z2507⟩,⟨Z3613,Z6912,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R (R Z7256 u28 28) u55 55),(R u65 Z26 65)⟩,⟨Z958,(R (R (R Z4880 u76 76) u109 109) u120 120),Z958,Z958⟩,⟨Z1936,Z5474,Z1936,Z1936⟩,⟨(R u62 Z2777 62),Z6272,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z287,(R (R Z4152 u20 20) u84 84),(R Z7646 u28 28),Z287⟩,⟨Z1177,(R Z5008 u117 117),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z5661,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6644 u99 99),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4492,(R Z7830 u99 99),(R u65 Z424 65)⟩,⟨(R Z1473 u61 61),(R (R Z5110 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2356 62),(R Z5775 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,Z6833,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1750,Z5230,Z1750,Z1750⟩,⟨Z2587,Z5964,Z2587,Z2587⟩,⟨Z3663,(R Z6996 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨Z1054,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1054,Z1054⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6416,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7705 u99 99),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5030 u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2164 108),(R Z5694 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3197 126),Z6720,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z484,(R Z4576 u117 117),Z484,Z484⟩,⟨(R u63 Z1572 63),(R (R Z5142 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2402,Z5800,Z2402,Z2402⟩,⟨Z3449,Z6857,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4780 u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,Z5275,Z1771,Z1771⟩,⟨Z2633,Z6029,Z2633,Z2633⟩,⟨Z3719,(R Z7088 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4020 u76 76) u109 109),Z7516,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z4934 u120 120),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z5540,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z6492 u55 55),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4220,(R (R Z7747 u28 28) u55 55),(R u71 Z331 71)⟩,⟨Z1341,(R (R Z5058 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u108 Z2216 108),(R Z5721 u117 117),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3319,Z6743,Z3319,Z3319⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4638 u109 109) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R (R Z5160 u20 20) u84 84),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2454,(R (R Z5825 u109 109) u120 120),Z2454,Z2454⟩,⟨Z3545,Z6885,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z825 1),(R Z4820 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R Z5299 u117 117),Z1834,Z1834⟩,⟨Z2666,Z6124,Z2666,Z2666⟩,⟨Z3763,(R Z7153 u99 99),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,Z7225,(R u1 Z14 1)⟩,⟨(R u90 Z907 90),(R Z4857 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1897,(R Z5450 u117 117),Z1897,Z1897⟩,⟨(R (R Z2717 u84 84) u120 120),Z6216,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4124 u20 20) u84 84),(R (R Z7596 u28 28) u55 55),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z4991,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,(R Z5573 u117 117),Z2057,Z2057⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6580,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z387,(R Z4390 u109 109),(R Z7798 u99 99),Z387⟩,⟨(R u90 Z1424 90),(R (R Z5096 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5754,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1724,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R (R Z5863 u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,(R Z6949 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,Z7267,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z4890 u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1951,(R Z5478 u120 120),Z1951,Z1951⟩,⟨(R u62 Z2786 62),(R Z6292 u55 55),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z291,(R (R (R Z4158 u20 20) u84 84) u109 109),(R Z7659 u55 55),Z291⟩,⟨(R (R Z1203 u20 20) u32 32),Z5014,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2112 121),(R Z5669 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3107 108),(R Z6672 u55 55),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z431 65),Z4516,(R Z7841 u55 55),(R u65 Z431 65)⟩,⟨(R Z1497 u94 94),(R (R Z5127 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2364 62),(R (R Z5783 u117 117) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,(R Z6839 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4759 u20 20) u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1754,(R Z5254 u117 117),Z1754,Z1754⟩,⟨Z2598,Z5984,Z2598,Z2598⟩,⟨Z3689,(R Z7009 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3939,(R Z7354 u28 28),(R u65 Z63 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1974,(R Z5504 u117 117),Z1974,Z1974⟩,⟨(R (R Z2899 u55 55) u64 64),Z6432,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z7716 u99 99),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5034 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),(R Z5699 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3207 126),Z6725,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R Z4590 u109 109),Z493,Z493⟩,⟨(R u96 Z1582 96),(R (R Z5146 u20 20) u84 84),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u63 Z2411 63),(R Z5808 u120 120),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3495,(R Z6862 u55 55),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z749 71),(R Z4801 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,(R Z5281 u117 117),Z1789,Z1789⟩,⟨Z2643,Z6052,Z2643,Z2643⟩,⟨Z3737,Z7102,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4038 u76 76) u120 120),(R (R Z7530 u28 28) u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,Z4955,Z1109,Z1109⟩,⟨(R Z2024 u99 99),(R Z5547 u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2959 121),Z6512,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4243 u120 120),(R (R (R Z7753 u28 28) u55 55) u99 99),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R (R Z5063 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2225 108),(R (R Z5729 u109 109) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3324,Z6750,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4654,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1666 1),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z5832 u109 109) u117 117) u120 120),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3572,Z6890,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z4824 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1844 u44 44),(R Z5304 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2671,(R Z6144 u99 99),Z2671,Z2671⟩,⟨Z3780,(R Z7162 u55 55),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,Z7243,(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z4868 u76 76) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5460 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2729,Z6244,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4134 u20 20) u84 84),(R Z7611 u55 55),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z4996,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u120 120),(R (R Z5581 u117 117) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),(R Z6600 u55 55),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4416,Z7810,(R u1 Z401 1)⟩,⟨Z1449,(R (R Z5100 u20 20) u84 84),Z1449,Z1449⟩,⟨Z2310,(R Z5761 u109 109),Z2310,Z2310⟩,⟨Z3382,Z6816,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4739 u76 76),Z657,Z657⟩,⟨Z1735,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z5878,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z6961 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R Z7273 u99 99),(R u65 Z34 65)⟩,⟨Z1027,(R (R (R Z4898 u76 76) u117 117) u120 120),Z1027,Z1027⟩,⟨Z1956,(R (R Z5485 u109 109) u120 120),Z1956,Z1956⟩,⟨(R u62 Z2792 62),Z6368,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z295,(R (R Z4164 u20 20) u84 84),(R Z7668 u99 99),Z295⟩,⟨(R (R Z1208 u20 20) u32 32),Z5019,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2125 121),(R Z5676 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3119 u122 122),(R Z6705 u55 55),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z453,(R Z4540 u117 117),Z453,Z453⟩,⟨(R u62 Z1510 62),(R (R Z5132 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2386 126),(R Z5791 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3434,(R Z6843 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z5261,Z1758,Z1758⟩,⟨(R Z2607 u122 122),Z6000,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3707,(R Z7020 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u76 76),(R (R Z7361 u28 28) u55 55),(R u65 Z67 65)⟩,⟨Z1078,Z4925,Z1078,Z1078⟩,⟨(R u7 Z1981 7),(R Z5524 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2935 57),(R Z6456 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4184 u20 20) u84 84),(R Z7738 u28 28),(R u71 Z322 71)⟩,⟨(R u90 Z1317 90),(R Z5039 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2200,(R Z5705 u120 120),Z2200,Z2200⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6734,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z503,Z4602,Z503,Z503⟩,⟨(R u96 Z1637 96),(R (R Z5151 u20 20) u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2423,(R Z5814 u120 120),Z2423,Z2423⟩,⟨Z3503,Z6869,Z3503,Z3503⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R Z4805 u76 76) u109 109),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1819,(R Z5287 u109 109),Z1819,Z1819⟩,⟨Z2652,(R Z6076 u99 99),Z2652,Z2652⟩,⟨Z3754,(R (R Z7130 u28 28) u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4056,(R Z7547 u99 99),(R Z162 u20 20)⟩,⟨Z1118,Z4960,Z1118,Z1118⟩,⟨Z2041,Z5553,Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z6536 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4328,(R Z7761 u28 28),(R u7 Z341 7)⟩,⟨Z1375,(R (R Z5067 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 Z2270 108),(R Z5735 u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3335,Z6756,Z3335,Z3335⟩⟩,⟨⟨Z612,Z4666,Z612,Z612⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2486 108),(R Z5840 u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3591,(R Z6894 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4841 u76 76) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1859 108),Z5419,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2678,Z6160,Z2678,Z2678⟩,⟨Z3789,(R Z7172 u55 55),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R (R Z7250 u28 28) u99 99),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R Z4872 u76 76) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,(R Z5469 u117 117),Z1925,Z1925⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6256 u28 28),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨Z267,(R (R Z4146 u20 20) u84 84),(R Z7631 u55 55),Z267⟩,⟨(R u71 Z1171 71),Z5003,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u120 120),(R Z5655 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),Z6620,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4478,(R (R Z7822 u55 55) u99 99),(R u65 Z415 65)⟩,⟨Z1464,(R (R Z5106 u20 20) u84 84),Z1464,Z1464⟩,⟨(R Z2320 u61 61),Z5768,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3388,Z6824,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z679 80),(R Z4745 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1743,Z5225,Z1743,Z1743⟩,⟨Z2581,(R Z5950 u55 55),Z2581,Z2581⟩,⟨Z3653,Z6987,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7285,(R u1 Z38 1)⟩,⟨Z1046,(R (R Z4909 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1963,(R Z5491 u120 120),Z1963,Z1963⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6400 u55 55),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4168 u20 20) u84 84),(R (R Z7690 u28 28) u99 99),(R u7 Z304 7)⟩,⟨Z1235,Z5024,Z1235,Z1235⟩,⟨(R Z2159 u44 44),(R Z5685 u109 109),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3192 62),Z6714,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4558 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1564,(R (R Z5136 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u126 Z2393 126),Z5796,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6848,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4769 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1762,Z5266,Z1762,Z1762⟩,⟨(R Z2612 u122 122),Z6012,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3713,Z7037,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u76 76),(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨Z1086,(R Z4929 u109 109),Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z5533,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6472,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4208,(R Z7742 u28 28),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5045,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2208,(R Z5713 u117 117),Z2208,Z2208⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6739,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z519,(R Z4625 u109 109),Z519,Z519⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5155 u20 20) u84 84),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5820 u109 109) u120 120),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3519,(R Z6877 u55 55),Z3519,Z3519⟩⟩,⟨⟨Z811,(R Z4815 u76 76),Z811,Z811⟩,⟨Z1825,Z5292,Z1825,Z1825⟩,⟨(R Z2662 u99 99),Z6092,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3759,(R Z7145 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4092 u109 109),(R Z7578 u28 28),(R Z166 u20 20)⟩,⟨(R Z1126 u94 94),Z4968,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2048,(R Z5561 u109 109),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6549 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R (R Z7768 u28 28) u55 55),(R u71 Z363 71)⟩,⟨Z1387,(R (R Z5071 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u108 Z2276 108),(R Z5740 u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3351,(R Z6769 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z621,(R Z4683 u120 120),Z621,Z621⟩,⟨(R u65 Z1695 65),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z5848 u117 117),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3596,Z6899,Z3596,Z3596⟩⟩,⟨⟨Z864,(R (R Z4846 u76 76) u120 120),Z864,Z864⟩,⟨Z1863,Z5424,Z1863,Z1863⟩,⟨Z2694,Z6188,Z2694,Z2694⟩,⟨Z3805,(R Z7181 u99 99),Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38208 ok38208)
