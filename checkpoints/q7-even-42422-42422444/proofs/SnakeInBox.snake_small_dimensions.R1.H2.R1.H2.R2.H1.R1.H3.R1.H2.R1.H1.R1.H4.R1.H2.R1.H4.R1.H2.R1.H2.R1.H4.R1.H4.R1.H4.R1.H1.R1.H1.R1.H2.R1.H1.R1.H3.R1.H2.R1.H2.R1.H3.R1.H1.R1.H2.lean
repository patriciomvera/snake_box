import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40068 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162431) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 8855491083462813499420) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 9150548947436481200212) (lf 56630687899719) (lf 56630687899719)) (node (lf 65427854647335) (lf 855766398478565398) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 614411) (lf 3441003) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 7822284278442500816950) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939107644646129676) (lf 136355548954736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 925805) (lf 7453277330577507614758) (lf 925805) (lf 925805))) (node (node (lf 1220629) (lf 963872583899070522) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8265105217603160948794) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 828753600028393480) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991349) (lf 108863999901766) (lf 991349) (lf 991349))) (node (node (lf 837756402579759250) (lf 7822239228152575868956) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221944865) (lf 7896161336625625464904) (lf 35738221944865) (lf 35738221944865)) (node (lf 1810589) (lf 7010510422517748121612) (lf 1810589) (lf 1810589)) (lf 3178765))) (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 15302148228) (lf 1026926274868150312) (lf 15302148228) (lf 15302148228)) (node (lf 8486466154191170060422) (lf 9150639019429028773972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941351) (lf 8781370839695903424538) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 3375481) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 9150503894947532996662) (lf 16040583343) (lf 16040583343)) (node (lf 778319) (lf 882790197614903322) (lf 778319) (lf 778319)) (node (lf 110620845065368920025317422) (lf 882796792335859750) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 13422362635) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 8265042170506912530496) (lf 16711688377) (lf 16711688377)) (node (lf 118211661586583) (lf 891813890416492552) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028512710705334) (lf 1044943977952362558) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88521223348365) (lf 7896071240443822080028) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231053472) (lf 8634085142770878251080) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025162959) (lf 1071984264059142156) (lf 123710025162959) (lf 123710025162959)) (lf 3162391))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 13690830888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 9150666042126304673878) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 8781541976481743814682) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 1080969475564880016) (lf 8855446061760190873654) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6510207049) (lf 999895882554654768) (lf 6510207049) (lf 6510207049)) (node (lf 1076488969238724782) (lf 891813893100847152) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118208171532435) (lf 1117010364392734806) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466155454618) (lf 8634031095177303195712) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426882121) (lf 909801897425715208) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007677) (lf 127558247759960) (lf 1007677) (lf 1007677))) (node (node (lf 6375596055) (lf 7822338307344378200092) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 8486457149184428113996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564941984) (lf 1071984264596013076) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211553))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 1053944579064422562) (lf 1053967664244621352) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129206375243971) (lf 8634112179761805312100) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 855771896036704288) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 123154362794024) (lf 11879587985) (lf 11879587985)) (node (lf 12349489300) (lf 9150449853951027707962) (lf 12349489300) (lf 12349489300)) (node (lf 14430150867) (lf 7231754255613330292744) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011597586608) (lf 999895880608448560) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 101165137297544) (lf 16107233392) (lf 101165137297544) (lf 101165137297544)) (node (lf 11732417495893935505438) (lf 125357211287616) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14161633435) (lf 666609716570521612) (lf 14161633435) (lf 14161633435)) (lf 3187075)) (node (node (lf 10625756950164884652048) (lf 116558702215196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840344261) (lf 8634103159368411021388) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442819) (lf 7010555464011580047382) (lf 15772442819) (lf 15772442819)) (lf 3260715)))) (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 136349911810076) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8634085149367948017748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643271) (lf 891795195497594902) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112709673787525) (lf 3260783) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 105565330604086) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849485) (lf 693631316683603980) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177963) (lf 855785095410728998) (lf 16175177963) (lf 16175177963))) (node (node (lf 1243039678521843716) (lf 900825487650652224) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9076653869361651925158) (lf 8855446063959214129210) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112082825364) (lf 828755799051681800) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147495) (lf 111063023157322) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129505521691) (lf 100066027552796) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691389105) (lf 8634031099575349706824) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 855785093665898508) (lf 14832804045) (lf 14832804045)) (lf 3293453))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 954873077803057192) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 136353669906516) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 8191120065332397817882) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688745) (lf 8486457137089800208438) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731147) (lf 101166210834470) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 828759099868315690) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47832447049751) (lf 1080976068271767563) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064422427) (lf 109964048269376) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804116066455) (lf 1071957875511640072) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264583256) (lf 1044943978355015748) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489084556) (lf 8633941003393546321948) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 9150611991234194735176) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 693635712381304852) (lf 1843297) (lf 1843297)) (lf 3293463))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 162730472685576) (lf 1080980466318344232) (lf 162730472685576) (lf 162730472685576)) (node (lf 1044945627757707400) (lf 8634103170363527299168) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 1044926383752790048) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 139277) (lf 954848891969896476) (lf 139277) (lf 139277)) (node (lf 1499315) (lf 126456051843126) (lf 1499315) (lf 1499315)) (node (lf 7584096333) (lf 12348989528) (lf 7584096333) (lf 7584096333)) (node (lf 132507192107241) (lf 127555698294832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659209) (lf 1080987063388209163) (lf 10134659209) (lf 10134659209)) (node (lf 499771) (lf 8265105220901695832128) (lf 499771) (lf 499771)) (node (lf 66526963769417) (lf 8781650052977196253192) (lf 66526963769417) (lf 66526963769417)) (lf 14020074998952721350716)) (node (node (lf 12819112095) (lf 8486421093999130017820) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 116561923440716) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 8191048005539336503318) (lf 1859683) (lf 1859683)) (lf 3326241))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4093992973) (lf 1080992560946429992) (lf 4093992973) (lf 4093992973)) (node (lf 15772246211) (lf 9150639028225121796196) (lf 15772246211) (lf 15772246211)) (node (lf 1071986469458690250) (lf 8781532972581023940640) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1812111379) (lf 327691) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 8265060181606887161914) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761491) (lf 666607517547266056) (lf 1761491) (lf 1761491)) (node (lf 1007715) (lf 882809992917844030) (lf 1007715) (lf 1007715))) (node (node (lf 85231410240267290920763402) (lf 837755296490520604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 9150639008433912496192) (lf 106115691405471) (lf 106115691405471)) (node (lf 120960373571738) (lf 828744804203675660) (lf 120960373571738) (lf 120960373571738)) (lf 3350935)) (node (node (lf 106113677910173) (lf 8855401011470265925660) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571875973) (lf 8634112166567665778764) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603345246266892386) (lf 8191147084731138834454) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3506477)))) (node (node (node (node (lf 286731) (lf 3473729) (lf 286731) (lf 286731)) (node (lf 1859747) (lf 864793387331960872) (lf 1859747) (lf 1859747)) (node (lf 118211393167559) (lf 8634103163766457532500) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777063) (lf 127553415872534) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918820095555379332) (lf 3408241) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702695) (lf 8412616117599299239990) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 882782501033508876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177933) (lf 101166210547750) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537312403) (lf 12885426187) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 125356808634426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775721031) (lf 828759097586614280) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 15570763864) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477261) (lf 8264979100320919928860) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197744801) (lf 8265105225299742343240) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690001951) (lf 127555697999884) (lf 53332690001951) (lf 53332690001951)) (lf 3244303))) (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952419553286) (lf 1117002666804314152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528713) (lf 9150593984532266614870) (lf 4899528713) (lf 4899528713)) (node (lf 9076870067985174806694) (lf 7305703371390492999706) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 7583834161) (lf 116560447045686) (lf 7583834161) (lf 7583834161)) (node (lf 13893198023) (lf 101166881873968) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058031) (lf 1071957877793341482) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044239291965446) (lf 1008922873824018516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 94905178124558541550665754) (lf 8633995066380284166208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108003719927611542) (lf 7305793433487435923464) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315186360) (lf 1044946177512521798) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846491) (lf 7527172387765978988572) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 8855491107652069310536) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 828753600833699860) (lf 53332555800609) (lf 53332555800609)) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1117010363385823272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 8855473106447699329120) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 792721501253402656) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 1080949679992307723) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 7379562422871689527354) (lf 12550856883) (lf 12550856883)) (node (lf 12396644405983100600336) (lf 909834885123358788) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 141303419363505) (lf 1044939578966261808) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416376969) (lf 15301927012) (lf 12416376969) (lf 12416376969)) (node (lf 499741) (lf 8486511185782886891584) (lf 499741) (lf 499741)) (node (lf 12691900407449987481672) (lf 6124985642184786214924) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 17181802716)) (node (node (lf 14966579355) (lf 112160655638556) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 9150548943038434689100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 720658409657204758) (lf 7181492323) (lf 7181492323)) (lf 3260711))) (node (node (node (lf 9740205152083120300038) (lf 3424613) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1351139265060618252) (lf 16643981352) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 5167996941) (lf 136354743648356) (lf 5167996941) (lf 5167996941)) (node (lf 1071985919098699946) (lf 8781650066171335786528) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 9150503897146556252218) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 7305586267904576503816) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 999903583229689918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 954848888546983964) (lf 102815008792731) (lf 102815008792731)) (node (lf 7084410014100092207262) (lf 7822338331533634011208) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321741) (lf 7010456379322219577356) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 10805813393) (lf 8486511165991677591580) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182341) (lf 128656551526476) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132933) (lf 891813891356016662) (lf 130307766132933) (lf 130307766132933)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1116994970222805032) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 8634112170965712289876) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 7010483408616565243930) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 3359091) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 7822338321638029361206) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097415308) (lf 1071933685383413772) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856929871) (lf 7305766428382346068006) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295474325) (lf 1008916274136809483) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 131953878499386) (lf 12953526455) (lf 12953526455)) (node (lf 52232641372183) (lf 792708307113869320) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 130857454469230) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663780156267462668) (lf 102265050841116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197630113) (lf 9150548940839411433544) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913153249393488019486) (lf 8781541968785162420236) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178773))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 1026932871938015272) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 8634112172065223917654) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803303) (lf 127555698114586) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (node (lf 132504104607889) (lf 9150548930943806783542) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714439) (lf 882802292242808880) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317913796782) (lf 1044943976610185258) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429642899) (lf 14228185172) (lf 14429642899) (lf 14429642899)) (node (lf 105015911276699) (lf 7896161332227578953792) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603593) (lf 7453376393276635529224) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007723) (lf 8781650087062056714310) (lf 1007723) (lf 1007723))) (node (node (lf 2080595991) (lf 8633977032190565351452) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 131954818023496) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 855785094202769428) (lf 123710025212065) (lf 123710025212065)) (lf 3440925))) (node (node (node (lf 188423) (lf 3342681) (lf 188423) (lf 188423)) (node (lf 102266259726498) (lf 1053965465221333032) (lf 102266259726498) (lf 102266259726498)) (node (lf 12175328513094792527882) (lf 128657893703776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176133265261609002) (lf 891813892027105312) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10805715085) (lf 109960223064104) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 8412580091001303466042) (lf 12550824083) (lf 12550824083)) (node (lf 12396716473472743178256) (lf 5460866824533992112136) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 9445818464107210014896) (lf 891809489148756016) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416458889) (lf 1080992560946429963) (lf 12416458889) (lf 12416458889)) (node (lf 35738356211759) (lf 123158187999296) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832722075) (lf 7010429357724455305228) (lf 14832722075) (lf 14832722075)) (lf 17248952545)) (node (node (lf 1318945) (lf 8486457122796149047324) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 8855446073854818779212) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 828753600967917590) (lf 15369789603) (lf 15369789603)) (lf 3424553))) (node (node (node (lf 900799099506311300) (lf 3359079) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 8264979114614571089974) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 136354877866086) (lf 5167947789) (lf 5167947789)) (node (lf 7315742797) (lf 1044928583178731558) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161207443) (lf 1080963975187660854) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 8634031091878768312378) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 693629115311538184) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 909834889216999492) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 10469310492) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144030826654) (lf 8486421118188385828936) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241755165) (lf 720652912099065868) (lf 6241755165) (lf 6241755165)) (lf 3227913)) (node (node (lf 123705863938193) (lf 123155772080156) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 8265105231896812109908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062977070778040516) (lf 1071957876451164182) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3244351) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 9150638988642703196188) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 117661971955796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219142) (lf 8191210135125922136086) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 8265006136212335362102) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 666609718516678668) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 8191147093527231856678) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243008891726479364) (lf 1080966172666970123) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505322663) (lf 117660227125306) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330785989) (lf 7231871349203642138632) (lf 121510330785989) (lf 121510330785989)) (node (lf 958565) (lf 999907981276201030) (lf 958565) (lf 958565))) (node (node (lf 1286173) (lf 8264961085922410414108) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702576) (lf 8265096218100487585864) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 1044926382410612748) (lf 15101305045) (lf 15101305045)) (lf 3195149))) (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1116998268757737512) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 128657088397396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 828753601236353050) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 3408249) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 909391) (lf 882793496149786656) (lf 909391) (lf 909391)) (node (lf 13503521126143666798638) (lf 891803991590617126) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14295474325) (lf 954875280248963148) (lf 14295474325) (lf 14295474325)) (node (lf 2039993) (lf 8486403099391829803072) (lf 2039993) (lf 2039993)) (node (lf 135804653068487) (lf 909828288926007304) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 999903577189843006) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 8265006121918684200988) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027619828400288) (lf 9150593976835685220424) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14967038159) (lf 7010438369321756573716) (lf 14967038159) (lf 14967038159)) (lf 3211543))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 963886874261880872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 131955757547606) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 999883785980543002) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140957193) (lf 9060024331) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 9150593966940080570422) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6510190665) (lf 127555160989744) (lf 6510190665) (lf 6510190665)) (node (lf 1974385) (lf 909828291610361904) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155389082) (lf 8855392024062220468288) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287332425) (lf 999873890375893000) (lf 53332287332425) (lf 53332287332425)) (node (lf 893021) (lf 1071978764487606360) (lf 893021) (lf 893021))) (node (node (lf 6375858207) (lf 7896125283639350624284) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 8634031101774372962380) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 5903651740395191353366) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244321))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 4094042155) (lf 1080989262411497512) (lf 4094042155) (lf 4094042155)) (node (lf 15772262603) (lf 8855473108646722584676) (lf 15772262603) (lf 15772262603)) (node (lf 131407411962027) (lf 8191210140623480274976) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 792721505079361672) (lf 125351036780555) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1499191) (lf 105565599039546) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 630578720528236552) (lf 1745107) (lf 1745107)) (node (lf 1007735) (lf 127555160703024) (lf 1007735) (lf 1007735))) (node (node (lf 101165808402568) (lf 16107044875) (lf 101165808402568) (lf 101165808402568)) (node (lf 11732417495893667069982) (lf 8855473088855513284672) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060556353738) (lf 8191020978444014092300) (lf 122060556353738) (lf 122060556353738)) (lf 3195139)) (node (node (lf 87046201075363972919820304) (lf 8265105201110486532124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 8855464088253328293964) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442787) (lf 7231916392896497319958) (lf 15772442787) (lf 15772442787)) (lf 3391789)))) (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 1008906378532012072) (lf 1368227) (lf 1368227)) (node (lf 113812943986883) (lf 8855446078252865290324) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108608643239) (lf 1044943975268007958) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 7822320307239519846454) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 747674512212148236) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726117) (lf 882806693175001126) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312403) (lf 1008911876090232839) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 9150593969139103825978) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 7010528434717234380808) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 127556906319946) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 7084387479601361141788) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 8855392028460266979400) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832803997) (lf 882806691430170636) (lf 14832803997) (lf 14832803997)) (lf 3326221))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1008916274136809512) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 8412724221582542372950) (lf 48933166964805) (lf 48933166964805)) (node (lf 8781695141208057757862) (lf 1044928582373425178) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187975) (lf 3506553) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 8634031089679745056822) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 882796794684669990) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090831) (lf 101166478983210) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10256632915856606773254) (lf 1117004866834595916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 7822338327135587500096) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553951430) (lf 855758701897170952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 206716307144792) (lf 8781541999571487998020) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 990878240020267148) (lf 8855301932278463594524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 125357748158536) (lf 5033746499) (lf 5033746499)) (node (lf 6510338137) (lf 828750302298767380) (lf 6510338137) (lf 6510338137)) (lf 3326231))) (node (node (node (lf 1155205) (lf 3490133) (lf 1155205) (lf 1155205)) (node (lf 162730942472200) (lf 1117009263874179112) (lf 162730942472200) (lf 162730942472200)) (node (lf 1044945627757707400) (lf 9150612004428334268512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 828759099197227040) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731785) (lf 963856091224653852) (lf 2214731785) (lf 2214731785)) (node (lf 1532083) (lf 128655075131446) (lf 1532083) (lf 1532083)) (node (lf 7583932433) (lf 12349038680) (lf 7583932433) (lf 7583932433)) (node (lf 132507192107185) (lf 1071957878195994672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416376981) (lf 1117015861950873696) (lf 12416376981) (lf 12416376981)) (node (lf 4094124061) (lf 8855401031261475225664) (lf 4094124061) (lf 4094124061)) (node (lf 12691792317210438565960) (lf 5534689831825006821388) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2105581)) (node (node (lf 14966595743) (lf 8633995046589074866204) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 8412679180088710447180) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1044919786011836438) (lf 6913040483) (lf 6913040483)) (lf 3162407))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315267597) (lf 1117021358502264872) (lf 7315267597) (lf 7315267597)) (node (lf 1053955576194228418) (lf 128658162139236) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1071986469458690218) (lf 1044943975939096608) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 918834384642424843) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 8412634134196832010298) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134467) (lf 828744803935240200) (lf 14430134467) (lf 14430134467)) (node (lf 1007699) (lf 891817192172601406) (lf 1007699) (lf 1007699))) (node (node (lf 10404098780955983101962) (lf 864776894657396764) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691372719) (lf 128655746220096) (lf 106115691372719) (lf 106115691372719)) (node (lf 122059885199514) (lf 7010438364923710062604) (lf 122059885199514) (lf 122059885199514)) (lf 3449251)) (node (node (lf 123705863954589) (lf 9150548916650155622428) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 126457528238156) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603345246266892356) (lf 1044931880639922198) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3522861)))) (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 918836583665713192) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 8855464092651374805076) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 1071939182068957206) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112159850864772) (lf 3441009) (lf 112159850864772) (lf 112159850864772)) (node (lf 12819243183) (lf 8633977046484216512566) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 891789700288266252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 999900283486847014) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670547) (lf 963880280480464968) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 9150620990736868098106) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 7010555456314998652936) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 130854232637528) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129505521677) (lf 8412553052910864777244) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115288670369) (lf 8412679177889687191624) (lf 106115288670369) (lf 106115288670369)) (node (lf 1576312652513853518) (lf 1071957875780075532) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 13422362664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 123159664394326) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404901) (lf 792718202718519322) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 8265105215404137693238) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972619) (lf 101166881923120) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 855777393594843178) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558541550600218) (lf 8855355995265201438784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108007568553853078) (lf 882780299661443080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477880) (lf 8781560015069509140550) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214846487) (lf 7822320292945868685340) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 9150639012831959007304) (lf 14161584323) (lf 14161584323)) (node (lf 6510321697) (lf 1044928581970771988) (lf 6510321697) (lf 6510321697)) (lf 3277083))) (node (node (node (lf 1613957) (lf 3211609) (lf 1613957) (lf 1613957)) (node (lf 102816082649251) (lf 14362001448) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175202411205714526218) (lf 126458870415456) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 59930564976683) (lf 8191147090228696973344) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 270353) (lf 10469212167) (lf 270353) (lf 270353)) (node (lf 12282388643) (lf 7527136375461634375738) (lf 12282388643) (lf 12282388643)) (node (lf 12396716463577138528272) (lf 107760394633284) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 132507057856689) (lf 882802289893998640) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805747849) (lf 15301640203) (lf 10805747849) (lf 10805747849)) (node (lf 1564735) (lf 8634085138372831739968) (lf 1564735) (lf 1564735)) (node (lf 14967087307) (lf 6272559594774731063308) (lf 14967087307) (lf 14967087307)) (lf 17249018097)) (node (node (lf 12819095703) (lf 7896161312436369653788) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 117661435084876) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 8191075027137100775446) (lf 15504023779) (lf 15504023779)) (lf 3309863))) (node (node (node (lf 9731907717) (lf 3457381) (lf 9731907717) (lf 9731907717)) (node (lf 11068532865974057385996) (lf 7084387493895012302902) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 42336231399437) (lf 8855491124144743727206) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1071984265401319456) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 1008906378532012043) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 112162668904506) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 675614716802023432) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 127556101013566) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 1008892084880736284) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327662) (lf 7896125307828606435400) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510321693) (lf 693631314334793740) (lf 6510321693) (lf 6510321693)) (lf 3383707)) (node (node (lf 12953329821) (lf 8634085118581622439964) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172896167502018) (lf 9150666036628746534988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 101165136805910) (lf 15906709733) (lf 15906709733)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 12482723880) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 8855473099850629562452) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 7305631313796454940698) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 3391859) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 8265060179407863906358) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 792714906532446228) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 7453340380972290916390) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220741) (lf 1117002667811340360) (lf 1220741) (lf 1220741)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215151126) (lf 8781442887394336833544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 882809986475393086) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397525) (lf 7379562406379015110684) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 117661166649416) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321431) (lf 999876089399148556) (lf 15101321431) (lf 15101321431)) (lf 3195157))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 1053954470104891432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286921) (lf 126458199326806) (lf 5973286921) (lf 5973286921)) (node (lf 132506789404873) (lf 8191210137324945391642) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 117659958689846) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040845519) (lf 891809491497566256) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 127554758049834) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282224791) (lf 1008923973335646294) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 8265096213702441074752) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 891787498916200456) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 1071984267951456326) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 8855337961075482624028) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 136352864600136) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490593) (lf 1044939577087213588) (lf 141302345490593) (lf 141302345490593)) (lf 3490077))) (node (node (node (lf 319495) (lf 3162463) (lf 319495) (lf 319495)) (node (lf 128654538793122) (lf 1080987063388209192) (lf 128654538793122) (lf 128654538793122)) (node (lf 13893214411) (lf 9150666047623862812768) (lf 13893214411) (lf 13893214411)) (node (lf 109412288167125515646877738) (lf 101165807894560) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11879456909) (lf 112159246352424) (lf 11879456909) (lf 11879456909)) (node (lf 1515699) (lf 8486367067296275890234) (lf 1515699) (lf 1515699)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 8191246178216592326704) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 828750302433935496) (lf 15704342535) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738356211743) (lf 8634103152771341254720) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967005387) (lf 7231790286609372577804) (lf 14967005387) (lf 14967005387)) (lf 17248952513)) (node (node (lf 35736342749213) (lf 8634031075386093895708) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311491) (lf 9150593979034708475980) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 7010528442413815775254) (lf 15772475619) (lf 15772475619)) (lf 3457321))) (node (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 102266795671606) (lf 3288719403) (lf 3288719403)) (node (lf 6241755149) (lf 9150666053121420951658) (lf 6241755149) (lf 6241755149)) (node (lf 893035) (lf 828759099599880230) (lf 893035) (lf 893035))) (node (node (lf 12013756563) (lf 1080963973643681803) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 8855392020763685584954) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 828750301493461000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 107764488273988) (lf 1859763) (lf 1859763))) (node (node (lf 10671579283) (lf 7084369465202851627036) (lf 10671579283) (lf 10671579283)) (node (lf 860289795624386718) (lf 8633995070778330677320) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843421) (lf 8781370831999322030092) (lf 1843421) (lf 1843421)) (lf 3260681)) (node (node (lf 123708011454621) (lf 8634103132980131954716) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 8412679184486756958292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7231979443291280621590) (lf 1892455) (lf 1892455)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 128653330300956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 8412724220483030745172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 1044939577221431318) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5167620109) (lf 3211631) (lf 5167620109) (lf 5167620109)) (node (lf 4228243499) (lf 8412580088802280210486) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871749) (lf 666609718919331852) (lf 130305886871749) (lf 130305886871749)) (node (lf 893029) (lf 1044931881713664038) (lf 893029) (lf 893029))) (node (node (lf 10182981046450943836164) (lf 12482723851) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322647) (lf 8412724206189379584058) (lf 135802505322647) (lf 135802505322647)) (node (lf 120960574963908) (lf 7305658325498614562824) (lf 120960574963908) (lf 120960574963908)) (node (lf 958549) (lf 127556637884486) (lf 958549) (lf 958549))) (node (node (lf 18143888236565) (lf 8412535038512355262492) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047702560) (lf 8412670170690432434248) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305037) (lf 828759097855049740) (lf 15101305037) (lf 15101305037)) (lf 3244301))) (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 12885426216) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 9150666041026793046100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 828755800259641370) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 3424633) (lf 647199) (lf 647199)) (node (lf 3288719401) (lf 8265096208204882935862) (lf 3288719401) (lf 3288719401)) (node (lf 5302214727) (lf 792724802137096230) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 1044946175365038118) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 1008918475777507404) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 8633977051981774651456) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 101164197281800) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583256) (lf 127556100227134) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 720662262378037388) (lf 8412580074508629049372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 123158724870216) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 828747003763834900) (lf 14967038111) (lf 14967038111)) (lf 3227927))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 1008922871206674472) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325892) (lf 136353804124246) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803273) (lf 127553684307994) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731789) (lf 100064618266635) (lf 2214731789) (lf 2214731789)) (node (lf 131954281685136) (lf 123157516910646) (lf 131954281685136) (lf 131954281685136)) (node (lf 7583932489) (lf 1071953476190060592) (lf 7583932489) (lf 7583932489)) (node (lf 7584210993) (lf 101166881636400) (lf 7584210993) (lf 7584210993))) (node (node (lf 7896026205551422750854) (lf 14362001419) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816283967642) (lf 9150539929242110165056) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769429) (lf 127552476348424) (lf 66526963769429) (lf 66526963769429)) (node (lf 892989) (lf 130857453863000) (lf 892989) (lf 892989))) (node (node (lf 10805829787) (lf 8265060165114212745244) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 8855392030659290234956) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668512) (lf 828747003898052630) (lf 140752589668512) (lf 140752589668512)) (lf 3277089))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 3288686605) (lf 15301640232) (lf 3288686605) (lf 3288686605)) (node (lf 129206509461699) (lf 126459138850916) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 1044939577892519968) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 131950455947304) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 109963645616186) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 1044912088490803208) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 1071953475720118320) (lf 974947) (lf 974947))) (node (node (lf 101165808386184) (lf 16644104312) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115691405495) (lf 126456722931776) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060556353690) (lf 1044916486805815308) (lf 122060556353690) (lf 122060556353690)) (lf 3285391)) (node (node (lf 10625756967207516225552) (lf 8412679153700431380508) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 9150611993433217990732) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7305703369191469744150) (lf 1876069) (lf 1876069)) (lf 3440941)))) (node (node (node (node (lf 548871) (lf 3408193) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 1116992771199516712) (lf 1400995) (lf 1400995)) (node (lf 118210990497987) (lf 9150593983432754987092) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726957799) (lf 1044946174291296278) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112710479093893) (lf 3309935) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 7896107283534492270646) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 792710508485935116) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 891813892429758502) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220755) (lf 1008911876090232843) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 123157785346106) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960574849172) (lf 7231889363602151653384) (lf 120960574849172) (lf 120960574849172)) (node (lf 8121147447) (lf 1071967774337515594) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 7379535384781250838556) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 9150539933640156676168) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832738461) (lf 909828289194442764) (lf 14832738461) (lf 14832738461)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1035937872303685672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 8634085150467459645526) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076843046387410583718) (lf 8781415875692177211418) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (node (lf 4362477609) (lf 8855392018564662329398) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 127554489901094) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 999900283755282474) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777031044682629126) (lf 13691314252) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 32439015923739) (lf 8265060184905422045248) (lf 32439015923739) (lf 32439015923739)) (node (lf 999917328870719638) (lf 8191210127429340741640) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956300009) (lf 127556502880324) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 990879889489035404) (lf 9150449837458353291292) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6644359235) (lf 8634112164368642523208) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018337) (lf 7010483405318030360596) (lf 53332690018337) (lf 53332690018337)) (lf 3162395))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 14227767336) (lf 1400875) (lf 1400875)) (node (lf 127556839325832) (lf 125359358771296) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117024664621465800) (lf 7231916398394055458848) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288473609) (lf 1008892084880637959) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (node (lf 7584096329) (lf 130854232694894) (lf 7584096329) (lf 7584096329)) (node (lf 141303419363561) (lf 855780692129726512) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805764233) (lf 15033491552) (lf 10805764233) (lf 10805764233)) (node (lf 532541) (lf 117660629778496) (lf 532541) (lf 532541)) (node (lf 12691900403601495457864) (lf 5682263784414951669772) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2105565)) (node (node (lf 10671579287) (lf 8855355975473992138780) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 8634040108973627719756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 828750302432985110) (lf 7181475939) (lf 7181475939)) (lf 3211559))) (node (node (node (lf 79791760605864921497911300) (lf 3375461) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351112876781551628) (lf 15704342568) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 1679437) (lf 9150666049822886068324) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 999887084515426336) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10134659219) (lf 954863185621057590) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 8633995063081749282874) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 7010438362724686807048) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 909831590682116158) (lf 811091) (lf 811091))) (node (node (lf 10404224882845061103626) (lf 900805692213231644) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691372703) (lf 131954281152576) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 6272586616372495335436) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 12953329823) (lf 117658213859356) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 8855491109851092566092) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241507) (lf 855785094336987158) (lf 15638241507) (lf 15638241507)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 954865381221548072) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 9150611997831264501844) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 6493974574551758274586) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112160656195725) (lf 3457393) (lf 112160656195725) (lf 112160656195725)) (node (lf 16040468655) (lf 9150485880549023481910) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097464460) (lf 76974069055500) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 127555698212902) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 1008916274136809479) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 126456320278586) (lf 1515703) (lf 1515703)) (node (lf 48934106488855) (lf 7231916385199915925512) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 127558248497246) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280084) (lf 8633913981795782049820) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197695665) (lf 8634040106774604464200) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393488019486) (lf 855760900920426508) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 954875276826345512) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286981) (lf 8634103164865969160278) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 855785094605422618) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 8412679167994082541622) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16040714443) (lf 855780694075883568) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 8191210146121038413866) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546515) (lf 1053958868151468043) (lf 10671546515) (lf 10671546515)) (node (lf 94905178115550791936065562) (lf 9150503900445091135552) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798001593970114710) (lf 8191237149027105013768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708339384) (lf 127556637098054) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 4228128799) (lf 7896107269240841109532) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 128656283091016) (lf 15235326147) (lf 15235326147)) (node (lf 6510288929) (lf 828759098391920660) (lf 6510288929) (lf 6510288929)) (lf 3326235))) (node (node (node (lf 1105927) (lf 3227993) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 1026943867054456872) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 8855491120846208843872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 8781442900588476366880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 401425) (lf 10470088732) (lf 401425) (lf 401425)) (node (lf 12282388627) (lf 7822284280641524072506) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473472877428752) (lf 999906877670932548) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 141303419314353) (lf 8191237171017337569328) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416458901) (lf 15436144742) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244535) (lf 8855446067257749012544) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967087259) (lf 6493920523659648335884) (lf 14967087259) (lf 14967087259)) (lf 17249018081)) (node (node (lf 14966579351) (lf 8265096193911231774748) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 8412724216084984234060) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 1044923084546768918) (lf 15772459235) (lf 15772459235)) (lf 3326247))) (node (node (node (lf 13490004101) (lf 3506533) (lf 13490004101) (lf 13490004101)) (node (lf 1351139265865924620) (lf 7379535399074901999670) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 6241755205) (lf 128658296356966) (lf 6241755205) (lf 6241755205)) (node (lf 7584194667) (lf 6494019617145101828134) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 8265096210403906191418) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995625029) (lf 8191029983444245594120) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 1071961177267748926) (lf 2023635) (lf 2023635))) (node (node (lf 10537361555) (lf 1053928081825529884) (lf 10537361555) (lf 10537361555)) (node (lf 864796144299327646) (lf 8265060189303468556360) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 828750301761896460) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 15100813469) (lf 8855446047466539712540) (lf 15100813469) (lf 15100813469)) (node (lf 7822338331541218279556) (lf 131955086458956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 999900282413105174) (lf 15638241477) (lf 15638241477)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 1876131) (lf 954868679756480552) (lf 1876131) (lf 1876131)) (node (lf 7896134315035445444742) (lf 126458065109076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 127008828350631) (lf 720660608680460314) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 8412634131997808754742) (lf 12819226791) (lf 12819226791)) (node (lf 647243) (lf 792716006044074006) (lf 647243) (lf 647243)) (node (lf 61030076833839) (lf 855775194571587622) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295408773) (lf 13422362631) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 7822320312737077985344) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 855785093397463048) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 891817185730150462) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 7527136358968959959068) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231119024) (lf 8412724213885960978504) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321423) (lf 127552744783884) (lf 15101321423) (lf 15101321423)) (lf 3227925))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1080976068271767592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 8855491115348650704982) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 891797394520850458) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (node (lf 131954281685166) (lf 8412724203990356328502) (lf 131954281685166) (lf 131954281685166)) (node (lf 1071978770998051014) (lf 909823890007081008) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080995317913600174) (lf 855785096081817648) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14429708439) (lf 1008923970718318603) (lf 14429708439) (lf 14429708439)) (node (lf 102816351084699) (lf 8412670166292385923136) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348809) (lf 8191246156226359771144) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007725) (lf 127556905533514) (lf 1007725) (lf 1007725))) (node (node (lf 6375596059) (lf 9150485866255372320796) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 140752589668572) (lf 891794095985967124) (lf 140752589668572) (lf 140752589668572)) (lf 3522845))) (node (node (node (lf 581639) (lf 3244383) (lf 581639) (lf 581639)) (node (lf 128655344124075) (lf 1117015860944044072) (lf 128655344124075) (lf 128655344124075)) (node (lf 129206509478091) (lf 131956428636256) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245323) (lf 127555698163744) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805715081) (lf 116557292929064) (lf 10805715081) (lf 10805715081)) (node (lf 1466517) (lf 8633941019886220738618) (lf 1466517) (lf 1466517)) (node (lf 5839167571) (lf 828739306377019400) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837104) (lf 1044943977012838448) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 87970997764232) (lf 15704342539) (lf 87970997764232) (lf 87970997764232)) (node (lf 34638576148527) (lf 8855464081656258527296) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967005339) (lf 7305577262904345001996) (lf 14967005339) (lf 14967005339)) (lf 17248821441)) (node (node (lf 53330676293661) (lf 8855392004271011168284) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 123158993305676) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 1044928582104989718) (lf 15504007363) (lf 15504007363)) (lf 3522857))) (node (node (node (lf 221195) (lf 3359083) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 7379562420672666271798) (lf 3288719399) (lf 3288719399)) (node (lf 51132458639373) (lf 131957099724906) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 7231916401692590342182) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 12214919222) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 9150539925943575281722) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 7305631303900850290696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1728691) (lf 127556503666756) (lf 1728691) (lf 1728691))) (node (node (lf 12550660251) (lf 7379517370382741323804) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 9150503904843137646664) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 6494001588452941152268) (lf 1810645) (lf 1810645)) (lf 3293449)) (node (node (lf 12953329809) (lf 125354795368476) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172896167501956) (lf 8634040113371674230868) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 56631493189671) (lf 7305766419586253045782) (lf 56631493189671) (lf 56631493189671)) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 131951865233436) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 8486511196778003169364) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777123) (lf 8781505945485701529622) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 8855301946572114755638) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 675616918174089228) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 8781442903887011250214) (lf 893005) (lf 893005))) (node (node (lf 1243039678052057092) (lf 900825483422728199) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 8634085135074296856634) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960574963860) (lf 747672310840082440) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023543) (lf 1071965575314260038) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 9150404801462079504412) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187618913386528) (lf 8486457146985404858440) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304989) (lf 1044931879968833548) (lf 15101304989) (lf 15101304989)) (lf 3260685))) (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 918844280247222312) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 131955623329876) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 7305676349792728727578) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 8412670160794827784246) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989323) (lf 101166210785318) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 127554489614374) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 30238650327059) (lf 1053954470104891403) (lf 30238650327059) (lf 30238650327059)) (node (lf 1531963) (lf 9150485886046581620800) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 127555697967112) (lf 135804653068439) (lf 135804653068439)) (node (lf 206716307161204) (lf 891820484265033796) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489084564) (lf 8486367050803601473564) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 8634103157169387765832) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 7010456383720266088468) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 162730942472230) (lf 1053958868151468072) (lf 162730942472230) (lf 162730942472230)) (node (lf 110514207752328) (lf 8486529217773582450784) (lf 110514207752328) (lf 110514207752328)) (node (lf 1117024664621465828) (lf 828753601639006240) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288473613) (lf 819740903148535836) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (node (lf 5167980561) (lf 107764488560708) (lf 5167980561) (lf 5167980561)) (node (lf 1657386792662171696) (lf 999900284157935664) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805764245) (lf 1035951068658057312) (lf 10805764245) (lf 10805764245)) (node (lf 4362575931) (lf 116561118134336) (lf 4362575931) (lf 4362575931)) (node (lf 66526426865737) (lf 1071931485487562760) (lf 66526426865737) (lf 66526426865737)) (lf 761917)) (node (node (lf 10805829783) (lf 8412634117704157593628) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 9150539935839179931724) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589652128) (lf 7010456384819777716246) (lf 140752589652128) (lf 140752589652128)) (lf 3293473))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 7315267627) (lf 15435874344) (lf 7315267627) (lf 7315267627)) (node (lf 15772278987) (lf 8855491123045232099428) (lf 15772278987) (lf 15772278987)) (node (lf 129207851638955) (lf 1044942876427452448) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 1105960) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 7822338323837052616762) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 7305577260705321746440) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 1071984266475061296) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 16643981323) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 8855491103254022799424) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060556288154) (lf 8781316788803793485836) (lf 122060556288154) (lf 122060556288154)) (lf 3318163)) (node (node (lf 10805829789) (lf 8634040082585348653084) (lf 10805829789) (lf 10805829789)) (node (lf 117111478853765) (lf 125358016593996) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418382426180) (lf 792716003695263766) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457325)))) (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 12214255656) (lf 1466531) (lf 1466531)) (node (lf 127007083520195) (lf 123159530176596) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 999881586957287446) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 85771571798148) (lf 3342703) (lf 85771571798148) (lf 85771571798148)) (node (lf 11879702699) (lf 8265042165009354391606) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464516) (lf 855760903269236748) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177957) (lf 909828290939273254) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408787) (lf 12886007872) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 8634103149472806371386) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 765686709349597192) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 122058139484248) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521685) (lf 7822257242551085383708) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744817) (lf 116561655005256) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 101164465717260) (lf 1826911) (lf 1826911)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1080973869248479272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 8855446079352376918102) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266164902) (lf 828759098794573850) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 7583703081) (lf 9150539923744552026166) (lf 7583703081) (lf 7583703081)) (node (lf 7449862223) (lf 882798993707925546) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 127555698245674) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777044238822162438) (lf 963886877550231636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558541550665770) (lf 8412634137495366893632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108007568553951382) (lf 1044939576281907208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477928) (lf 1071964470836396100) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 126457259802696) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 720657310145576980) (lf 6510338081) (lf 6510338081)) (lf 3195163))) (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (node (lf 7181131819) (lf 1008923970718318632) (lf 7181131819) (lf 7181131819)) (node (lf 127556839309448) (lf 8634112177562782056544) (lf 127556839309448) (lf 127556839309448)) (node (lf 1117024664621449416) (lf 7305703374689027883040) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 139273) (lf 1008892084880637963) (lf 139273) (lf 139273)) (node (lf 1466515) (lf 136351656640566) (lf 1466515) (lf 1466515)) (node (lf 6510157841) (lf 891820486613844036) (lf 6510157841) (lf 6510157841)) (node (lf 132507192074417) (lf 8191210149419573297200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458903) (lf 15301640199) (lf 12416458903) (lf 12416458903)) (node (lf 4362575901) (lf 8412724209487914467392) (lf 4362575901) (lf 4362575901)) (node (lf 12691900407449987498056) (lf 5903624713299868942348) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1941725)) (node (node (lf 12819095707) (lf 9150503880653881835548) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 8855401037858544992332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806307) (lf 7010483406417541988374) (lf 6778806307) (lf 6778806307)) (lf 3227943))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1351139265865973802) (lf 16107044904) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 5167996997) (lf 131956697071716) (lf 5167996997) (lf 5167996997)) (node (lf 1062978719843958954) (lf 127554086961184) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 8855355991966666555450) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 7231799291609604079624) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 104465953390654) (lf 811059) (lf 811059))) (node (node (lf 87421711769747) (lf 918820090991149084) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309487) (lf 136352327729216) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321749) (lf 828747003226963980) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 15100813471) (lf 8412724189696705167388) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311429) (lf 9150639015030982262860) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 882806692101259286) (lf 15369789637) (lf 15369789637)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 1053944574500093992) (lf 15235080355) (lf 15235080355)) (node (lf 118211393151171) (lf 125358553464916) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 828750302701420570) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112160656171140) (lf 3482023) (lf 112160656171140) (lf 112160656171140)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 127552745070604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 1071957877524906022) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1286293) (lf 1008916276754251848) (lf 1286293) (lf 1286293)) (node (lf 16711622839) (lf 128655343566906) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 7305703361494888349704) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 1071978769453793374) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 9150422815860589019164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197695649) (lf 8855401035659521736776) (lf 141300197695649) (lf 141300197695649)) (node (lf 1576312652513787934) (lf 8191210129628363997196) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 1008918473160097832) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899512329) (lf 125358687682646) (lf 4899512329) (lf 4899512329)) (node (lf 128108608659657) (lf 882806692369694746) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 8855401025763917086774) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972615) (lf 855780694478536752) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317913796814) (lf 8781505956480817807402) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159251) (lf 1117009264881107028) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 112163071557696) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 1044942874816839688) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200363192) (lf 1071965570348023878) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 6375612447) (lf 8265042150715703230492) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 9150666034429723279432) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 1044931880505704468) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391773))) (node (node (node (lf 73735) (lf 3277145) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 1035951066443415592) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175328513094859710474) (lf 9150639026026098540640) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 109412288176133265261609034) (lf 855785095008075808) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 9731940489) (lf 10469212171) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 8265006138411358617658) (lf 12550824099) (lf 12550824099)) (node (lf 12396716473472877395984) (lf 1071964471708991556) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1153054011731837160) (lf 1044942877501194288) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12416360585) (lf 15435874315) (lf 12416360585) (lf 12416360585)) (node (lf 35738356244527) (lf 9150593972437638709312) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832787659) (lf 828743704692031500) (lf 14832787659) (lf 14832787659)) (lf 17249018049)) (node (node (lf 14966841503) (lf 8412670146501176623132) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 8634085144969901506636) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 6494001593950499291158) (lf 15369789635) (lf 15369789635)) (lf 3408169))) (node (node (node (lf 13490069641) (lf 3539301) (lf 13490069641) (lf 13490069641)) (node (lf 1351139265865973772) (lf 7822257256844736544822) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 7315497029) (lf 131956831289446) (lf 7315497029) (lf 7315497029)) (node (lf 7315742821) (lf 828755801064947750) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8412670162993851039802) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133264076869) (lf 7305604282303086018568) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 891820490707484740) (lf 2023603) (lf 2023603))) (node (node (lf 12550643867) (lf 1116978477548240924) (lf 12550643867) (lf 12550643867)) (node (lf 864796144299262110) (lf 8412634141893413404744) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241820701) (lf 7010483400919983849484) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 106113677893777) (lf 9150593952646429409308) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 127555698081814) (lf 15906676933) (lf 15906676933)) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 1876101) (lf 1008911876090232872) (lf 1876101) (lf 1876101)) (node (lf 8486430125394151096454) (lf 8855491114249139077204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 8191075029336124031002) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 3252619) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 8855355989767643299894) (lf 16040452263) (lf 16040452263)) (node (lf 647239) (lf 882787998591647766) (lf 647239) (lf 647239)) (node (lf 13503521126143666995246) (lf 1044939578295173158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1745045) (lf 13422878792) (lf 1745045) (lf 1745045)) (node (lf 1581241) (lf 7896107289032050409536) (lf 1581241) (lf 1581241)) (node (lf 122609976631447) (lf 882806691161735176) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 8191246185913173721150) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 7822284264148849655836) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 8486511190180933402696) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321375) (lf 1071933684510818316) (lf 15101321375) (lf 15101321375)) (lf 3326229))) (node (node (node (lf 4630683653) (lf 3260753) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1117004865827602472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 128657222615126) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 8191246166121964421146) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 131953275027600) (lf 8486511180285328752694) (lf 131953275027600) (lf 131953275027600)) (node (lf 7583948877) (lf 96765278355504) (lf 7583948877) (lf 7583948877)) (node (lf 1080995317645164718) (lf 882806693846089776) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14429905047) (lf 1035945571099918422) (lf 14429905047) (lf 14429905047)) (node (lf 104466155454634) (lf 8486457142587358347328) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769431) (lf 1044943974328483848) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007709) (lf 1071984268219891786) (lf 1007709) (lf 1007709))) (node (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 8412670172889455689804) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095008) (lf 127553281654804) (lf 123709958095008) (lf 123709958095008)) (lf 3178785))) (node (node (node (lf 1122439) (lf 3277151) (lf 1122439) (lf 1122439)) (node (lf 128655344099490) (lf 15033172008) (lf 128655344099490) (lf 128655344099490)) (node (lf 13758980291) (lf 136354475212896) (lf 13758980291) (lf 13758980291)) (node (lf 130307900137643) (lf 1071957877122252832) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879456905) (lf 117656804573224) (lf 11879456905) (lf 11879456905)) (node (lf 1515669) (lf 8855301948771138011194) (lf 1515669) (lf 1515669)) (node (lf 5839151123) (lf 7010393326728413020168) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011731804336) (lf 8781541988576371720240) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 101165808402580) (lf 1117024658043895920) (lf 101165808402580) (lf 101165808402580)) (node (lf 96111964126363120197550110) (lf 9150611986836148224064) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14966939803) (lf 7453151215494289850380) (lf 14966939803) (lf 14966939803)) (lf 1157561459784024256)) (node (node (lf 10625612834976808796176) (lf 9150539909450900865052) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747322053) (lf 8486529206778466173004) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 828759098526138390) (lf 15504007331) (lf 15504007331)) (lf 3195179))) (node (node (node (lf 352267) (lf 3391851) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 7527136373262611120182) (lf 4228259887) (lf 4228259887)) (node (lf 59928551661581) (lf 136355146301546) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 7305703377987562766374) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 116560715481146) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 6494001586253917896712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135255098540210) (lf 1071964475802632260) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12550627475) (lf 7527091322972686172188) (lf 12550627475) (lf 12550627475)) (node (lf 35738356162593) (lf 112163608428616) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810637) (lf 828753600296828940) (lf 1810637) (lf 1810637)) (lf 3326217)) (node (node (lf 15100813457) (lf 126454307012636) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 8855401042256591503444) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7453340372176197894166) (lf 61029808136231) (lf 61029808136231)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p40068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc426b50e580c60a4405f50e3886e1342870c07121bf41cc0f250d7837601f486b50c980ae432286ec5a909ad436e1bf899aa1b30b9481850d781d60b9483850d5841a097a868c49d00ae0eac86850d380ae43462188404a197432c05450cf9072134a866c29b04c1432e3c8877900d94326004806a8f2f1e5c05450c780ae04b2862c65508b13dbe2d78f6ea1871de441e50c186562b8a85fc2af05622892812c78d0151226e812822e8fa722dc44d86f08f131e243e950bd8ef21fba85dd02100e142e6065824504fa40c285bc315061542d61bf82b4a16716bc26b505986fa0b0a818c05720b221843e9822d002a001c818505980ae1df43d49058a0a3414411848059116201281cc0a920720792858c7a50f6142be14a86c09037227c40d50ad8d9e3dca414c809105142ae36782c28f1f1e3c0544f6f8152135c7b7878ca1530a5436b50a7806e015c065818500d642963cd8102a147422c1c350a1a0e6077a84fc7790f09405e0319016a13b0a4c1bb509b848e42663ed88a8a12f0d341568386a12b0a4415d47fb916e1fea849c7a50f851f8644587e0a123210c404878a8f1321843c4508f81b60aea835c0db20d5423610085c6a117229440747678ece210a844c213052e0982843c2910475421639390838e92228c45b88b48fb7225c3ed5081873a05541d0507f829641f60a3839e8edf1dbc42550178522405a405c2b307051fe63fc88c11015229645388a48f2b1e54054507b82020b82422c8b7108941e608b82e08ee70e0c3b987f8a0ef073c1bd504f8746413606c904c8f371e6c4588776a083035c82747df815241043ef5075841217fc11947cf913e1f3a839c7c30ef3227c3bc4f6380b609147b1507180b202a48298132a0df23043fc506d81760dea7b1c03700d11e0e458878291331bc43a48f63113141ae025808ea0d322c43ef5051a0a21f3a82ec05b20b9419e0268092a09f010404747cb8082010c0d5476990521d9e05487690f2d1d863e587d30ec21d9c3ba8827209d41963c880a8a09f413c0365063815210143c89061913e208a82fc7d310c2209a82ec209045d416e0758764a0b301a4002812aa0af0a7403182ef202d415682980a88ecb1d9405447a5913e1e92829c7a520a3227c3c847658eca1e4a3f8c7670fe1413e0048404a09b068480f47a1915e1e82825c069204302a481087748f4f222c3d947658eca1e9c095502da05a1f2a824c1b90255411e0a982e0a08b22bc3e547af91621eba40fc8af103d410e05487af208322c43c7503f871a0dda81ec7bf03c140ee0549039a0421efa81bc37b05260e8a81ac0ad057540ce3d3888b0fa140c60958069205f1e84816c8af0ee940ae3e0902991621e6a813c7670fa521fe45b887ea04b1f4c05487670f29408e104822ca04322bc3c6501f8092023a80ec0ad203702bc1bd501980c60a7480bc20b04752256031829d041608f23b6c6c706eb1db444a437386ea02e41b9501581760dda809c71f063204fc169830a8fef0f7c2c485048ee31dc43fb5011842a085c37f500f8c7a1cba3b7c76f1155202e4058384a01b04fc186500b8e121c92804c1f103593f4e7e987f88ed722943b5880f0705401e16482e09ea31c647a850058e321d5c18d87329fa31d4c7e850038e8e0e12800c13f0a613ffe7c780308ee71dcc4054ffd841a012c1104ffb822e3fc27fcc38505d23fde40587f391821fca7fac0bd0b4d3fce0eb83789fe30b2c7f7c32305c13fb61a781dd07093fae0f88fe98232069a7f3c4e11fcb162c08c85069fc713a42be811f0a0d3f7e18f8fde9fc30b2c7efc11f05c13f762bf87509fb71c5c7ecc7571faf0c843994847914e211a7eac04f04413f4e46088a09fa318e43974fcf81c20aea7e6c6450e5d213e460884e9f970d041a182d704b53f2615c82b7017d3f1e36487509f8b163404581f903513f0e10d829b04b53f0614c82589f7f1d2445c876b10e217a27dec29704b53eee3468fb98afe118c2474fb7914a229c4334fb5803e00b41fa4fb3841e08341a24fb186820d147d7c20d1f5b0a6412d4fab8a4a147407f4fa98eaa1cda7d3c7550eb2193a400c8af10013e962178d3e9f47019420f871b0839000600480050002127c2178515080604b47d0c8251f3f222c3d34f9d80ca12c47cdc41f1f33182430986fe9f2f02dc0184f958cfa3e4e38185eb1f231d2443888a711713e3e10782110dfd14b638d852d00ca12c420f4f8d80ca12c420e4f8b80ca1cbc38a871708493e2625d80be9f0f161424a4f858de61be42974f838eae1cda7c0c7150e69216e457885a9eff161424c4f7d815602cc1024f7b817208127bcc64f0c921c5437f4f7780be037c03c4f7580be110c03c4f7381c20e4c1614f71903e3dbe45788389edb0a5435f45338a661bd42964f6b89d613b47b34f698e920e0c45a88b710193d9e10f821d00613d962c687509ec723044594f61853609727afc21304b13d7638087270bd23d6e451886f916e21ba7acc26f1eaf1d243f3889711753d562c287509ea71d547a8c31d0e653d3e37c86f50c5a189c14f823a985f3d3c605853b185d3d3e29f854517fd1ca6380870d0e513d361a689aa9e9713942738030865f1cec1638355068e0cba559cf4b151a15245594f4b8a7e15045474f4985621a041374f478452091a392c7010e49) (ReplayFast.packedGroup 6 0x41de14c833b20ed472602d882720c2409c8328011045d471e06c80be9c7715fc2b44dc99b9206e48e34dc99b92371c0e08e3a9b9306fc0dd81c31b91471e0de81bb1c0547163c18820a387070c0e08de09d9f3b3c0df8de8a3831014879806c86bf09fc1bf835ea37f176c33451bd8b0e06b2216c039085a10148ddd0f300d546e60208090a36f168c2748562a36b073407a81808b8b02c4057912d0bb61af22dfc5c50e9a16fa8d9c0fb059606028d8cf831f5208128d7c0df1ee942861bf81b5214146b60df82e5025546ae2fa83fb0afa141a8d4c4e90af6166c2b151a781de07140cd8180a34b088416682e0a3470ebc292914ca2ab1a2c8aa51a1830203f42b1519f83ae169a88bc5e3222d467630c861f0dfd466e2c58750a3331634049519787760ee437f47df80fe0a1419587dea32b40b41175193a1720fd21cac3950ea1464614980e1071a0aea8c7c2bf0eb60e7a8c6c32706f5462e25b8424a31310f420f5187894221aa8c2c06103a602fa8c1c035086e11e4035909fa13e021a8c0c77f1086135a8bfc6d50ea145f6346866e9fef3fdc1c1503d8f4240f28bdc5d50bf145e60e9829307120bc41b85177852a1b3c15f510b80c2442a8bac28720c945ce1718378a2e30ddc1bc82d1068945be1b480bea2db1a447b2516b83ae3e228b4c4e10fed459e2da84d0a2cb0e9c20151638d5602fa8b0c0ed0289457e2fd841ea2bb078404387830f81456e85c83f8a2b315d43a45157897644b27c4c2a11f1145562ea866ea2a71e743c251518d1219ba8a7c43b0b6a01c483981e0a29b12dc20e514b8bda1bfa8a4c6c30c91451e23c8086a28b16d40f05143887a10728a0c12d206608ca89fc0af015a0dda89ec31306f544ee1d783f4a27300bc1fb5137887601c289acf8f044144ce28c8132a26321ac81e50cf90d6433a897c4f9020944b615086bea16342c40b5512b875e1092894c5211f35449e28785fb084944963bc806ca24712e41d7841ea14f033421d90a6a2430e9c202511f85420dda88ec3af087a0fe287fc83909a143c63468750a1db3e442f350e3854202fa870c5f507f1435e3bc8070a1a70ebc1fc50c78e92204c1c250c58b0a081285cc3b507661bfa85ac04b091a024a859c1bd10d5429e36284a309a541d61508378a0bf1d4c39b430f8882440a183c3070dee0c3a828d05f0809409602b90e09137016c44d4fa580b641427cdc0651f353e7625290f08ec301743b0452d8a5a14ba7a6c3b71f393d2606790e29183128485948bf84fe42d245ec081218922ee04090ec916f0a2486b48b580ba41d2458c0e9214d1e4e02f8792915f019487f48a78366431a44fc1b32171225e24f90d2911f10ec7d2406d80ae01b2034c05700d101be02b806e80d7015c035407180ae01c232dc7390cb5196639c86588caf1ce432b416980fa05a2116c05b045905ae03e816a82db01f40b6440580ba101222ac08108a9100e02e840288130174204440780ba101a119c05b046508be02d822e8463016c118413380b204ca096c059025904be02c812e82630164098412b80b204aa229c08108a5115e0408456810f01ec04345018e0a140227fc70509fd13f638284fc84a301fc128445981021162393c7010e4d0cd639d833486671cec19943318e760cc2395c7010e5513ee38284fa911b0d447a6488b869a3d222f5c7030bd5179e38185e68bd31c0c2f447f5914e1fd23ecc8a70fb121c64538870910722dc45a47e3916e1f8a3dbc8b70f6d215644f88548f3b227c3ce486b915e4092415c8af11052056457882a9027205440947ff902a1ffa3f5c8150fd51f7640a87dc8f7b20543de486990d621a2425c86b109520de43588368f7721ac3dd487b912e21ea41ac897106921ce44b887290fb230443e4879918221e2404c809111d218e404886290b3202442c48439012210a40ec80910392186430888c90bf222c42f48579116215a3e2c88b0f89006e458801a903322c440c4749917e1d2245cc8bd0e9122d645a8748916722cc3a4489d91761d223b1c8b90e911bc644e86f080371d8c00d50a18196015c850502380b6408a88dc0eb209301648244feb8b163faa843c063210d3f363a98fcc9eeb014c7ba423b80c608ea121c063048508fe031823e847b018c11e424180c6090220fc065083d0516030814480f3017c03c442180ca1082211c06508451076032841c9f1b0edc7c64f77808a3dda88cc7c303bd42868508068a1c316d421d90e0a22f178401851158ebe1d423f3c8970fcd3d8e0668f62a2271d747aa51118bea0fda3d9c07d0f651096032842490071e9440147b382da1ecc12847e18b4e13a42b447b38fc21eca403c861100d443e0a482e090632024418510d8f021eb645787aca217071c05f510984160882883c4150a611f7e3ef8250a20b0a6c360510380be011403c47938c7601e2054c793015144060a88310a1ff110403c50fd81be02fa87dc6c509a543e61bf81dea1ef1a5c53750f580fe41c2879c81f0ee943c602b80810ed24342877c81510260e1a849d09303c943b61d590c4a0a3414405450238506408a44cc579113143ae410882d916220b2874c28f017d1e3602b80a90f1a22bc3ba806d000e226a873c04d0121414e02b90e6904702a4829812c8f2302a43c68791115e227c3ba882321cf01ac00484029ee3)) (q (ReplayFast.packedGroup 6 0x24fc69048f991f223c28e0c56f0b6d3f7e00c800723813bde0ec815a928f1a3c2fc49338d0a17aa47cc4cd11f1237649988dc927f10c421b8ef691cb4714043431b8e320c6c97548dba68a236a470c4dd09f5236e46d83231e1d236e032806100be24fc47093450a66237c29b853d11ba236422684470c8a0f7c47284c911b524fe9aa83210eae1ccc38a86f725864d4c7ef9351127e251c29b8932a6ab018402f832302c6058408b8f7ca6a71c6418b933aa6a3018c9a28e92a69f0acc1c3442d874e10b29a6c06500c6017c217843b1a094d2e9a585370a86244a9a5c9170a7224ea9a4c0b7016601940308d2d0b4d24ce499822911d9251e4788229128d4d1e40c83cc927f24fc477822911bd4d1605b80b300ca01842d387171a5b13a42984cf580c2017c67a82e51a593c0e78185ff1e2d4d0e2c0934182ee069a99fc2e51cc94cf62c08750a677018c03082c906194ce62e9862ca66f1dec412843120a50d7e0da835ea66b40bc09847618ec208ba7fcc1b903763fe2886c0c9037a062c8a3910d26394cce2c081aca6630e9c2158402a65f0a2c117532d89a24496892883ca657008c014802f1e961422994c49d08de4c9e22983cd264b206c41753238972107a990c61725614c7e05880af0d814c76074818b02d54c6e808823aa633023c7b28092a62f01640e08794a62b03640ce808ea6270efc37f46df850608ca36dc6db0e961b7a988c0f90a420512987c57f08b646da986c0d700f14c2e37f9309896a19841df846aa60f018c05f5305914621bc2f3530389c24c0638f86fea5ff0c5480352fd8392499297dc463092d4b862e992e0a5f317e4029921ca5ef1c7c29546578d2e174432b52f587ae0fa401852f38d0a0d341568276a5e3013404b52ef9cee3a3c32a8e96a5db08a474a52eb8eae1cc28cad19500d94ba66ef8e7b05ca3af2973c7010a9215cc8eb52e59d5e36441328ec8a5c7195474350f18b0a1d7487852e18c6e17e296fc10109f94b7638a8730a5b71bf417052d984020e8a96bc201073d4b5642584faa5a715d48eb46f190961bc26d5c68f0ea136966d58da5030e355a968d1e50b6d4b3e3868f5ca20f1c6c88352cd8b0647e295ec6a510c21e523dec7490f7a0662842c70121094aee2e685e8a0ff138c2b446078c0e1bfa3b6c76d113936b63a6907e9aef4aec71a4d719ae24af46d6818b1aed4b2e3ae908c9ae335c470c47718ee222b2964cf7707454b1e42588ab0e514b163b784fca5871c5c39952c186ea22728f5d1eb0ec5486e90d84faa57f1c0439288a31b4f21bc44186e90bd135c66d3818d1ae14af60c281871ab135e60c58d78a57736240c38e56a5730a5c109823ca56f40bc095508781c2086c10590870e3a0a4415d838d05920b840a3830a84370a4495842198432086c37f52b58dfe086c1a252b380fe09ec3ca52b1841608f2957d0eb08b14ab61d984e107f618dc1fa5189875e4622955c0e107260aea954c4a9075617fc20452a78bfe101a952c0eb10454a8e235857f24614a8604084a710d54a7e14481c320c94a762d58598a537073c19d8180a533038494bc1c9017d4a560709293839602fa948c4371df54a3e25c8422a51b0a3c945c20d04b14a2633e9242a50f17347ae52858bd64a0e7ad8726a5030d341c2527f89d6148c1dd86fea4df0184937527d8b9a179a93dc47108de356a93cc70121071ca41a69082a4ef0d341588f68a4eb1b1c1ba88a8a4e746ec20152718a9e21643bf526f80ca14ca936c03508e2021a935c7a70f0e021a0b4c1b901d605a2934c293057544be01f912ea4cf19543515265853202fa931c68d0cd516e621c84f90b7201aa930c33906e51e6e07380eb1a9916e63cd8104834716e40d1820490470164411525f80a600c292ec5dd24b71c7437f5259816202bc35e5257817a02c411e802100f1495636282b4a4a7073407a8144a4a312dc21152238962488a82ac1b320aa04c2927c1cf06760a641b8524d86763f02925c353049a0cfa924c377067245c2162c0db01250af616280af0579491e1b282d1067d4916149837aa487172c2f4524189ba14dc27e523f90f221b291ec323073d48ee1919078a4731d5c3a852378b061d4291ac5830a0948ce38c863f0ea61cc2918c4e90ac948be077818090cb1edc432522d89c61fda915c29906f148a62718504a44f1a243a8522589761afa911c3b7083d22064388880a4431a3c37043fd8ea61d421f9c3f300460ff290fc04d090e48761d883f4a437212c45c52198eaa1d4290bc57d09c6141a90ac4632351473633b91cca427211443785e70dda13ea908c3c31f75483e271850aa41b1d0c3a3807b00fe476a905c6410bf148260bb81aaa40f1c7c185520587ca480e2708508a4030f9428651ff8eba16f28fec7590b8d47ee37c85f900a60ecc1fa51f989c2141a8fbc71f027e0c2a8fac5d50cd147ce2bf84630ac547b62c091eca3e30f0c28251ef8e3e04fc29751ed82ee15928f5c84709f947a614c8376a3cf1d6c3a851e590ca219c42288a509fa1b9c39251e38bb2175c01851d18ae647428f0c4e30ac5477e845838483f307e40f580bea3bb229439451db856209ca8ecc7490dc61c928ebd0830e494756165833ea3a7083412d51cd810201fc8e651d180fa01ec8e7c34f032f07740cb51cd8b9a196a8e5c75d0ea1) (q (ReplayFast.packedGroup 6 0x4ec625d93af853602fa9d6c8a50e4d4eae105823aa7533d5c13953a785a20c229d2c68524854e8e1488240820f13e408347918f22000c0099272a7430bac11f539f841608fa9cec6fb0c594e6e37e830ca7331dd403550a1806e42829cbc2cb068145868b081649fbf12d414d86650d751d867ef87608dbf082436f53959e163c6432a8eae9c3b0f2c93e4d798d02307a0aac1551af238729c9c5830a0d1c3e387870b18f14e4607085bea71f1c7c38e8420a6df10c49b7538d975e1a5c5da53898e3a174c313535d81be0b0a447d35d111e35129aec43126b94e1e38f852506193e2602f80d71f114e1621d85b509ad46e606b91b8a70717d49bfc20d04414dde2718564a6d7074491753698dfe42e49afc5df00614d6e2b78545257d4d363ad86dca6970ea42378452a65f0d141bd52a98c1e4c8a7dec2131f7946661789076a18b1a342f084610cd11ae60e983788d6f1adc05e86b8a15b0a4411e4d73809a023a3b4c07d00ba14440de8769266124ee34185e692631c242e593050e4d24be49d89310a7e24ba49dc5450a7624ea67bc6831eb933d62ff932e99e702ac00e9199011d015667b80550862018402f842f19e5339e2c681ac924b162428548f9833a0242478c76b0e552316354862a8be306cc0688822899f0b8c92744c787120de20aac18d030a35ca02accf7086233dc2178ce70202018402f815d084e017c67b84291a6601549b48ce702024e1c9a540558166017c67381012552039c67b85f1093e10a469988f91a56231405a9173255233dc2f8805f085234cc67380e7093e231426380b30156081467a84cf00aa1d940e08155062a23c2267c06300be341c05a827d051634648568d46898f017c26784c7019203544928ce31a324314246937691f3017c05980ab118a081467a80631a0e01541a9828905ca06fc47c8765099e131c06a89251a3243149bb4cf580f601f4671819d19f12316031805f1a0e01541c9838b1a3234ac13e80d505ca06fc3b28319118923e6213806300c21d3c9af8cf50a0e23e437a86fd06214d2e67b805f0ea216ec937935b1a854c560308160a0ab07047b1c519025933de673806119ee017c080816099ef4c5467b806526fe4dac82a8ce719ee01947b1935ca1c3485c1fa4f63a696039c01b8427269a3d8c3bb902921c213cc083534b80ca01849a55055a0aa33da9c0c2b1069a0e1a9bfd3810726109c05a806526fe4dbc05a80ab19ea0b029c0c06527024d74213806500520074888843b086e3c9a9c0c393218a4ddc032935ca18b02cc055858d21894d2e21d8e08a62b4e246734d3d80c2017c0ae4d398afe125267bc06500be339c690938319ee34ea682c18d1a09006e03f820900353416062808699fb1c7c1884cf780be019421380b3015600a400e938509e6150c27c85471a620fd467b938919fa16141028325129533f69af8751072e3df42dd875524de250267bc427270a13cc014801d00ca017c27c8d3107ea4d7c2a3854300c233c4073858d19ee33f408081ac99fb1d4467e858f24de07d49a54cfd80ca017c69e85bb270133de2138029003a0fd42c6935f00c6019402f8d0500c233c490f8d390102223c24e93771a2e09f406a8823036606e467e931519ed4e160809384a71706740ae538980be0184080815ca70b01940309217125e14cc2c7859b11b624c42a48936a707339c02f806500c233c40808427270634ec28984351a7a34c49c2936902021d449c3d21726bd4e16030805f0b7605729b4c029003a160c9b4510d807e44328a9c03b018a454a9c1c05f00ca01846788d3b0a2614f42a0938191b6252a69fcd3f085234da9bfc6d31ee54df62148d1ea6f70194031871b0c594de6454872aa6ef0e548bf93608ecf1d9c26a5371a6e21e5a9bac24f065d4dce3d5937190c616629b3c70b0e49339e95482df19cd4d6e28c89429b7b0334122827d10d6208c3ba800500d1237e28c824511bd339e0328ce7086210ec6de4ce780ca017c9ad8ce6a55301949b3843125514dbe79484391e6939166ce81871c894db6104889aa0bb0a0c82e536b88763b629b4c58507e94d9e032805f1a4210bc69253658f9e08ba9b1c1b303c94d8605a80ab05854d7e014801d07f21a4c1fa534d80ca018c9a68ea2a6bb10ec79a535b885e33a29acc82520c23e7c832800f02594d5e2e686770bd13f1e37c86f30a6118be3668fc68c5718bc379862aa6ab16248fc52a988763c028a9c18d22a5415621b843b00ca3c9a6a4c4630cd11306172828920a9055626084c311b6019402f8d490a92150c2da853d1256250449b8cfd0b1205548fc4d498982017c0328d3a898313344b084c10be133d6014801d0d221a3c1fb45f18862017c2178d44898310c421780b70166017c26085a71a85130626184c1085e10c42f8875b0d9a4d5467a806300be341a67ac4e90a1e017c67a855f1a8e4aa46a04cf5816a02cc032806100be352429a85ff0e3e1c6c1bc8cf511ed4aa61d592a921d6114a9aac4cf098210bc21885f10eb6017c6a180b3016e169c28780b500c6018402f8cf31a0e4d2467c871f116e0de469545f1885210c4217805f0be234ca9a8c3ab08a517c621385f121c14a960dc92a4a1c300a400e90e08be3109c2f893458afa1d422f8c029003a1a442f883f6a2a7021c8a98104a5d71a44344846aa38b) (ReplayFast.packedGroup 6 0x546e416934aaa331a441fe46598b9a196295ad2b51f5949f639c8f9124f9545e13a95158fd621daa89c2b1275154462e887110d2e18161148604aa1f053c0d3507f8b1605dc83f4bbd8cf62ef2a86d1970849504e3819412aa170a7c98d55098162169aa83c17705963ec2a82c35323a9540e15687491ed21faca80c35329f209baa7fc2ad1e8d53f62758f66a9f70d4ca7cc24d23a953de4069096a9eb0d3444154f3859653c618f9078a9df0abc36354ed89d61bfaa75c167272d53a61a99396a9cf40a441054e585621db2a71c317200d53861a68b28864b0c947c154dfa5ea17e2915c34524560d02a6ec2b30d8d536e15886c6a9b31a5c62954d7841618b2a6ac6b71d95534e39c8c7ea9a312cc23554cf8e72220aa66c5d32835524e0b39492a4171a3c90554cb853e08eaa51c20d2945532618c91f6a8371054a0d54c789f620d442454c58d0e19ec5e154c3834e06ac06c809299fb04fc67e54c1804200bc1fa54bf8dce486a92dc5d324b552f633d868717ad35e633d8d78a977303c2a48b8ea9730abc1374ac39586150c54a4c0198022ceaa5bc2ad070530062a48b1c97f32a942a38a8e973312cc2d34b8197f22e645c08c00a7d715bc9f54f419cde16bc7a054b5a9520cfa5fccbf9296e52d25fccbf9181a15045c154b78a76151c5c854b5974614e46184c01980214f45c654b38e1a1c245644feb8b1604647f59067035552c63a585f8a95f07240d354ada9520d02a55c5ab0b6a398a730ce610b5e3c8aa54c2d705b200c2a53c1f1035a035c0ae54a5817a02c415f51d9915a4762a51c28f04b53f0e19f8fc30dfd176616b85d90dfd528633d868717e1523e33d948e97db19ec5f6505b80b2416aa48c67b2921527e33d868717dd527631a8734a937162c08c850ca74f0d9418c93a6a93318b43149497897210727e5c0b903ae3f2a9fdc69327f5525644587e710220e0aa49c1d9034d52463408c7aa91f1a0463e548d8dfa3ec25f6c6810d0e2fb2a45c5730ae2272a633c68118cd52263868aca98cf1a14633548790ee17a2a42c68513f5520e38e85df0dfd51fe37c86f528fd3eb61a28fad068152061689302a8ff08dc31851d78e02475aa3ec3c30a1551ee1e1945e9eb73d6c39254798afa138c2829217076201441fb4197810a065aa3bcb570ae626b2a3ac68f0ba618cc2fc54738e361bfaa38c2d106de0cfaa36d46d0ae215cc4e3546fa8de2cb42bc89a2a8df15c42b9899ca8db2f542bc89eea8d751ac5ee857913f151ae2b8857313a151a62be84e300a6519e027850aa8cb0ab47b454638cf219dc5df546185a21c6437f476b8ed61c9aa2fc677250649f2a2ec68511054b5693e92d510e9516e11d8630a8b321c440754578796484aa26c753289951562a28abca8a71c5c37f5451896a1b5aa27c5850b79513632287368a03140443a544b8ade260a43cc879114151262e587091eb942a685486e0a15f42bc370544785a2511638e830ca5ef13a497b521b8e0a486aa21c0db0db5510631c8730a87f1c6c20a852aa87b18ec36b543b8e121c9aa1cc04b012d50de10085c0a76b16049da5313877a4c4aa1ac6330c561b6c9c49016a86714ec2a28c2aa8630a8c3704be185a20d941a04bbd8d0a1a1c5f049c59eae09d241bc085117220dc24049c1938a2ef44e0857113a92ef62b98579177927162ba856f0aee2712a17c04b012150b64ef8579178d50ae5958579133d50a60ee90c6a84f19e433b8be48a03212c28054258e162d32a11c63b0c5550860ee90a2a83f12d436e541d89e205fc2b2541b8e36189aa0cc3370dfd505e1db84b108d5505629d89e2a8271ce42e686771f7d50460a38532a81f1c54318540d81760de27dbc5b71f6e1c92a05c35527b9502602a891e9237015448d490980aa24229e5c70b2795501e0e78376a80b13ac01850a3a1461c92a01c1e7017d500627f93ff909621d29fec3bf076217e29fdc3e125c14fe644188a30e554fde38b852aa7eb392c2d78ec6970314fc2a48b80a7e700c416c93f189da1bfa9f7d21311454fb606a90cea117422c3935291a52234929f5c5450a014fa68b08162a7cf19dc94353e58d2e30729f1c05309314f862a1853717290f8e1f18498a7bf07749eed1df0e514f6e0e280bea7b30c6418353d78cfa1d229eac5430a8a2ea29e9c8a30e494f4614d86da97fb14f45fe4b998a86151429b8b98a79f071410253cd85361af29e5c53f23ad4cb6067932ca357014c8d5514f819e453a3efc1bb0fbd40960679024820f00fc0835385819e4e123b4c4ab0ed14cde0679336a6530ea499453c989d247ba92ac0d524a94a7e02d929ea78f032c0f0529d89424a727cec0cf1f39387633b8e1c8037016c00d52fb837a05b2953c57f25f54a6625692a6a28f03248a341a38396068a8e1c29325313b3e8e18ecea76f1a4437051838192460a460c0d3118122fe06888be917b12a445e48bb894a22ea45ac28711694e862c093b6842b08549d0538380a64e0a9a5c49d26954f1606d8d729a0b00ec68253c38cee49f232bc6750cad4f060eb9074a48315bc92053bf81be22ba8fac68b23e94ef63aa92c2a777045c97f530d80824c327e1c6631f853d7e14b8f5ea7674ecc04980210046096c05e846aa77317fc3b053b782ee159a9dac1770aca1bf41a253b3815e02c412d802f08d5)))) (q (q (ReplayFast.packedGroup 6 0x2e481a54f3a27e49a28a3c0b1057544f601e9146a1071d6c347933c99e70b2c1704bf9876200c2484c12d001e21aa1d0c0e7025900a6484802903e6012c3ad868f0ea21d6c2c68cf3012602bc05680b101b6553c89e83a0921353cc01448d9845228ca014c02911b2162c091850b09ca139ca048f6691b31a3c01490832aae242480688d895172fe42a48a8aa6334c64ae549098d1e17e42ea950691b3420c0bb908305964e5c46c81c9277648aa46cc68f2106541c9cb821f11b2246c4845319ab5653f246cc68f2106541c9cb8353043e1cac456881311b2242648486cd2bba4c62484c21d043e242404995dda776559a484c58d218a56940d348d991b22424aedc34d296d57566928ec5048a3a42841c68f2aae420aae9c11702c1481e09f8b57240e543e14e823c97332e642b45083a01a5754841802928ea160402595d31ece568c088817509e2543c17055d985421b02850c2452141575e25b841eabab00a434785d50bf2012cad48463012602bc2ea85810d1e08743a882590d9a19aa44fce6f1a8a3b8c708889f1d4d574e02a95beaa1f543c07f55d18a324a92ae7cb1b06aa2b3aae6c53317014fe638093f8ab53175434795a923e9420e01494750d1e175c2fc85810ea21b34ab895c1201a420aae5c2c92601420e84195c7966e2d642618b28ab83117c247508381064eec8418c5f2b3f567c5fb5083869a52cc841873b29421cac8eb88a32b321f8c62c824f04e955c623491f4a7171634230848ea6f74c8c36d53038b0213c40ba930326d353442b453038b0256242b2846b02ea3e5a0b7c5ff085900a60b783dd07d600a43479557009a541c83385d5015602b405894a90b1605dc271856524564c0c2d350a98d5247d20b7d21f00521a3ca8385d523ea1aac356866f059617d4854874d20f2541c12b804d05be4da41fa808b281205ba9b4d21f07670eccab54a8b95162a3c2a28a94a12b1a1c52040298d1e4e2c31995c1009a571ca04804d271600a41fa858d26d2174c10e808b0c663d9cad1811126f61bd4a4c9571212a1b6aab8c58d0d621abc0b7537b82220b8492d9571033a053c07f53698ba618cc9bd871b1ece568c9f84029a43e4e2c026930d005200b41d783db076650d483386af015a03649b485a72b114da69b482db05ba0592ae4c349069a2b8aae3c3eb07ba419c0558113843a044aadecf672b4656f2ae2c71d1d3e1bfaae1d5a30dfd4e2e34785f5271657063ac90a98dc242a484755bd82220b829c5c04d0bea17bc10e95bd243e569c8aa930d2b82036c15d8093016a02f41ed95a30062107c088888f2b7e2e042768139271603faae0c04d0bea17bc10e95bd243e569c8aa930d0db64c7c04983db2646223c80695bf971e53845da8baf174a2eec2b787390cf61c248eb55bd809a162c1f583dd0246419ca6180ab02ea00c2addc355162d56e63438276ab6f06cc41155b5875e568a841c70129422c5c53d8b0d0e72566484155b3941e286c1aa8a24ab4f1a3c12f95a723e956c618680f90dfd56be74f8308ab5b31fc1278b1aab571c7c9f855a98cde0834ad3c66f0d5a0962ad2c1110061568e16682cf00613a7e1698e9e9da307540b14e9f85aa00c2697ced11a5e091474f48d980aa2362ad0c29f047936f602d8dbcab3f130c5dd41e78b6a395a0b7c031017e079c0b781a6ab3b19e4596559b868e475aaccc56f0ae22f22acbc355068e4f72acac9390a6e250aac9cd271d9256161228e94a9771c7c27682d50dfd044e2c58f4b0062044c283500dab2a564ca5d4c01ab0a2c325abc71f20192d1609f830695871bf41844aaf95862aba590cb21164e2d142a18b56964330042a38545164156565dd8c290a86317aac9c5470a8a2e92ac8ceef1d8a0dfc72d479180ba1e42ac7cab115fe0cbc5a3558d81e203cc37f54038396169a0f8c1f12805562e0e48376ab1316042b15587863a0c22ac2cae509862bca3efc2090fbd560e2788564ab0319fc8eb557f8e161c2461d557d852a0b0a969c7010a764b4a8b7c36722dd55ee2c391caaab71d642c3955aaaf30074014805f00ca0fec223557783b2171a9a0c58703ea045c9a05575963a150459c55738e3618a2ab8c117034e01e4ab7d25302b955b63868accaad705dc2b455698d8a1d9aab3c0af015a0de2ab2c3af0841558e0fa85beaac352cc392553d8c7654f2aafc71d0c51557639c8c22aaa70f2caa9555b83ea171a7e5c1711f955566a8a8276aaaf1d642c38750aaab20b441d500f8e2a403a96ac3c925a9403e3aa900eaaa70f245be55518a8a305a5fdc53f17f54f2e38093caa497492c1c1554f8eb63f241d1554d8e361bfc9afc5dd26bd552e29d8c32aa93520c018554782ee0d02aa2c3d90a15550e0178220a6d31c6c9b4554190861f22a9fc6771eb94de69bc85e8aa5f19dca9752cf8cee4b3aa9ec415088954ee3488498aa731f8c406553789d61774a39553589d64972a99c75b22d954c684884d08ed70ac43b5537990e64de2967c5cd259d54b6a96872aaa5f1c94a96c8a3257721bc95d50c7869a431aa95c3c916fd3d1e1e583c916e91f7643b87dd1e8d54a618b95278c7a3e02673c121011a339aa92c87125115366a6c8c5caa470b647d655198b1a5462a90c3c9179151063a98719062e51027e6c7171f99547e027910898cf19ec633551d8f1e) (q (ReplayFast.packedGroup 6 0x8647e056978e46193ab4ac27f20715a4e30586fe9b8f06d46e356918f8a0792b47c3ab094a1012b46c03500d55a2e07c814486630b1c198568983a206026b6c07f00fa35b2849c1b3212604aa40ec81d0f1552ae3aa85c6a28b034c8a24e61a95639824b9c98312e608a44f8568784260a5c11d568589620edc2125683a2125a061648313009e0b82b3fd1c9080a59f60098019113511ee23d8276a2cf10bc8b3567b87625342b1ac68b2c6959e625786a6acef118c71d5675853e0902b39d16f23aa43a41ce5671827e058a871c6ab21c51dbe3b79366acdf1274269566d8e2e1cd2b33d5a32cce00c2b35c5832cd31d642de5667821a0b82089c3150592044c90352bf8cfa1c0c95f86e50dc63efab32c11f0a110efe37c85650ad20efca6856638b020ff2b30c6fd0dee14bab2fc5db0c51507ea0f86ab0cd159761a982230611596e2348562acb313b429856578626401ab2ac34b1105594e0298bf8a40f0c5490356518bfe3c12b27cc690d062fbab26c2552a0d592e0e28180a1f7035487d503f839240fa865c0572195592630b9188ac8f070428983a0ac8b12ac9985643893e14549985641894a0eac201563f81d206c40b5563d8b5a06dc9e345b9806e16e2b1dc3910ea144ce0e09132ac730e9c215963789f20f329e6c665279958d62ea866aa6ef15f49bb56339d220b947775631819a01b21abc357070558be3bd806aac5b409c119562b82ee58a637e834089bf039c26f851aac4f1c7c4a156259dea17fc77556238cca11aa9ecc06300c24f62173c2c705cd588606581df20e601aab0fc3e524153e467c8893aac3b15bc2a28fb6ac3715dc8eb56198ce6490a962d2c50e49585e28c9272ac2b0b1c1aa82e692970f9497049378a1e24bc49b85371295572e31195a0a66f127c99b525585024952606c689181955ae2c0956a8cb319dc32c4f8983ae3e22953c68d254d068e06c81a2ab0715ecae553598b02560a914c57d24513d4e38c8f528983016c260476580b21d927fcc1b11ff1124e02c93588923124c3a78490a0a317fc8288cf4ac2706cc1d05611886e00e403547d18fa21dec0348007045d49ce99b84311f3e229c00b800524e54a9603e92a4ac1f01147ff545d8e065172b06d5a32475369e3818da69fd3059c7f4560b90de17aab04c8090d4d581e1598f68ac0b01441fa5603828a0b3c17051dfa3be1c9ab00c295252957fe0ee85730b6d42be85786d6abfb57f463d867f17dd57f633a867917e556ae74f95aaabf70d541c155f98dea1bdc07f55f781ae024aafac5d707ba17e2af9cc45177614e461455f18e3e14c2af7c6fb0de60c2aaf5c6210dfd57a634785d525f256a2af2c1d706ed573eac5815a955f1c743164a8b95162abaaded5cf16dd53b601881732959246e38f94ec922f087cade4913a72e0724915411384162d5a02ac2c924b900a601485810d1e579409191f92aae044c48d8055122e14fc48955e5aab640340145575849e09ba58fd5750a76151c58f55cb8b3648c2adfc07902b9567e08c9216ab371004622402980521a3caab4029a812044c01453f18e761ce458b41138b02048c9f8917f07e2044a9f8d17f0a16139c7b3517f87ba139428550838d0e19ec5764c0d8d5219aa1d9c6870cf62cc2014d0830b0200a41d9891b16de30a462f8a710e0a15bc9f8917f28ea1aa4606821f043a47d4af58bf8a2ff420c5b78a711776317c2c0802922fe567a9f8c2ad069a541ca698c7f163619ec7b4835527762b3a8bfc68f09320ab41ed85f51dc6451c7bb841f111d3aae38d93f0981b175434786330d5256a43358f5f2ae52f6e5ed8c0d0ae22f1a5edc56f0aea2f6a600ceab1d8a09946c743b3805245fc1d98c012a0e5792ac4d31f0db530061d9950721061604014868f0c661cacacd85f5092e528460082dd2b7e06b2600d083281200a408b868f0bea125c2f681ab180203f42ae8f6709de5622ae3c1170359566e841872b0c660ecc2c080290d1e087c2fa85ed043a566c16e81ad093256feae381d92b9656faacdc4992a0e5284af483bd18035664ae386ff18021c1c39d959aab335664607857517b957a623595e91f2d0ece2ea858100521a3ca0483b32bde17e410f821d2b5257a45fc55efa8121604347875100521b34af743b3a812160434785d5005257ac10f95f10bf208745fc83b3006157c610f80290b0257aca04868f0ea21754366866b23ea095c2348030a013045c80455efabd255c47b355ed83ae0d02af5c173022206aaaf2cee31b3a099486a8ebaabc715bc5264a159d3e4c02509ca130aea2852ae5c8ad1026425c52f84c3148145fe2c0908300521a3caf191472bd645fc3a886d5092a572c3689475286a3ed41d78f66ab9740d424a91fb228e57942eb95890b1e169cae594b30e4a22ac45688691026045c0d681d92bda2d6484b8a5eabdb56642db55e5abd6087c10e93031ecd45fe347917f2bca57b42eb83db0bf157b6af48f66abd702ac05a82baabd304440ba81aaabcb11ac2eb92f8a2ff1a3c8bf55738c5655cc7c6558382ea560a12ec28f04b94c062749300a28f02f48a355e38b02420c014868f0baa578caf38fcf057602ac24a8461035257940d655e7851e0a5433555e581de3d9aaf1c5d50d1e1d4436a86d12bc34be48fa55df851e0962aeec0530bf153f6156824aa06b) (ReplayFast.packedGroup 6 0x5e040d997551a955e06b4d805d01021274069886b10720eac83084050bf6034c24e8d6122ce5cfc93d86c30d8a110cb8b8d672eff02bc05886bead3709e413d827d0502354c6a8969b1acd5df6b20977b8a223582bbcc3891aad5dde0a28d4aaeeb128c6b34f739ee6355abb9c3931aad221e2178d6084c720d46a8820b01aa20ac41c888720c22184256805d0862135c13185fb25724ac46a9829d256635640df8d4b047e20ce17a8d5684c710c4256889721a2101c1318d5f0b2220cc6b15771851e0aeabb7c2ef1aad5db688d8d4caed70eac1d48d5d1ab65da621f9716a6db01fc9b6576785c65d966a99763a49e3532bb0c1591aad20d62ff84ad01aa1b14baf8cd91aae05646b08d4f2e7e10bc41e9061080a101c1d582630a22357c41a8d62803317fc25690610f9e101400c8cf4aebf0354145824508624ee2baec55f1abd3eb613e805b11361e54103820910c2354c350924d1f82194419b8facaeb7353c07181b522d635628cac00300224652b63c60f1ac9436686c8d4a906b06c42af8d4c906712cc03181af0abe35340dd81b1037235646a78d4b053a0c0405f81fd0d71196e2e28d5684c7004c14086c501aa127c02e8797219e210c40484d704c61a8a1d6d2b91aa5098e2b883ab074e0eb46418c850cf21204419883510fa2274131865aa3770dfc6ac519990c21a92829cd5720a3054466c84331ac11716bab81af036206dc0da8d4d1ac6356492981510a1e149466c8d611aba10cc2e290610ef2414a2e2d2530a3e149c3f785c52d8e35422e2d2530a4a46646a98d5d02a233646b084330a1e147c293806120a2359c150916b27820dec1be83890672355437f8245056a1b0c2e25051a0a24a6400491baa0a312b42ff820900fe0a2c030805b20a21014122882720c220a46aa90270efe22d4171975920ca053c216806b1a9e356c01981b1036e06d46a68d631ab203d492985270a3e0e247c79261217200c2bacc0cb2eaf053c6a74889851a128c20e841f0a1e14942fd8d631ac2070c352929d10be2222baac1511aad181e3068606aea710f49544da5885210c46994d6f9ade3692ba8cb65162a0d54564574f958e2d841aa8b10ae9b14742919010ae9716ac6e957498e522b1a0efc0cb03bd5d1e29486feae8b1284411574388f211bc6af5125819e4494b3755cb8972572c311802f08495d060d9851502615cfe24f85b5085e135ab9ec023083d5cee2519734ae73014c1fd573788de59bc32a883b105a1152b37c46f2cdd5cd6067843b09ae430c0354135826a03fab99d09109a5499e1439266ae6305f49cb565f8d52597ab97c82309265cb600b8402ad4f391c7498dd91d1a340425096169b0f0d140e7833e99cb361cb538ce4a67f375499f8e48ae571bec331932eae531bfc19b866eae4f03ec0c0572595622bfc1aa8b46ae472c0c55d835516995c8634495e70d5a1b62397c7530d121d442bd87530d121d4439787170de61bdc36b86ab0dc2169c2a995ed251a19ba4c6cb29069e0d1c4c6571f8e762b92b8ec19325e55c6e27d884910e624eab8cc0df2e2f011c03c52d38e164b4a91bc4dd0a7613f27e9c7291fa60cba6d4c759246d05560aa8da8ad670f94b595355823e4d52b8ac3232cd95c4e2bd8750ae231bdc37d8626a4ef1a0493b539d8dee4e72b87c3230e6d5c362d3970b8af615a2b84c18703c15c1e8308404ae0b20a4b55570389d215aab80c6930bf12646b8089910ade263ab80c5730aee2bd2b7fc02d09de38ecb7ed6890ac55bee59d8573133d3d6e7ad93c2adf315cc2b789d6adef00c40bf94acadeb0cf437f476d8e021db2b79ccf3009e5b42b78c3510ae6220ab77c74f0dad5bb633e86c6aa2b1a1413b95150bcd5bae150866aadd3166c2de56e787164f02b72c0e7025d4a1633e9284adc705dc5f050f3a1e65902b70c7831a095b7e3ba8068adbb207c40b48e58192590423888e4adb706fc1d053d58b9643b293ec0cf2c21477e33b927c92831c348ef492f925e2502625cc1527aa312ab6bc5472dad5b665ce93d517095b5e2a48c04adab4c340ae5639807e58e2188c71d06215b4e2ed866aada3095c11046058e221812b3ad67527461b62b67d3fd08d548ce18b9232ad9b0cf42ae8fc2ad974eb43fe56c98e760d1c7b456c7853a4c6ab62ce3b26d6158aabac3492ae9484e90993d2a273008489c56c38092025ab60c4371da55afe2c483eb0a0956aead58030ac0312ecb0056bd88c64e82af6c1d12bd90b9e11482e699e3015c6784e87850e0a0c13d8e8699e3016402e8cf0ad7716bc0f156b989c659da800c71f20014c961d48455264a0f3aafbc0412bed5abe966858300a21412b51c70d0e4d385e25d96a2981b176c6064d6fad5e385c6b750c78d9e3f7a23bc009019e01b43bf88430efa1fc400984a30d8a495487d90cb270a0d6c23b8475218d5ade07780f30ac95ad62c5850aad67138428256b18d5246fab57c18d1add2b0e37a8ac29c5701fc03e8e2aa77312b49dc56ad818601b2b55c1b501a61e5ab54c7110452585279fc32f06aa1dca798c5890a193a963828577110536be7528f310bfe3cfa6d4cd611b52061c6d74d6f9aea06146b74e178316385ab53c2451b055a9616f83a2ad470a8435e56a181d604b2b4fc0eb02d55a7610c8258a343073c19d91a0ad37084c308823cad33))) (q (ReplayFast.packedGroup 6 0x16d48dd8d63094206dc46086c51aca359c30797c32d0946ee6ad85b51aca11048dd8cd91ace00e4362973aa37716d40ec84c10972019415184410c1e462466c80e31ab658443bd87c52eb645ac8dd81e4afa713046af9743093a1342be8c4b901420a5487e57cb8a26016c04081b7094216d4260827d26e15f0e2878594af7f028426350c9819601aa7b8c431095a43240e181c1036e35646a58d4f05265de4bdf85fb1ee15efe1498431095a5efc7b8c0e109820b0c3618d610a2216ac7b88406af7f17fc6a8830127454326256828700fe5efc864976d8bfe5db2864c07f050e12b402e84c10f2e20a4435877508624322bdfc05d09821e5c414886b0eea10c42fd90c9a192225abb6c21b1aa1124e249840289b313646b2951b80464efc6aa97611a9e03441db8d5f075e356cba1849d1ac216d421a91ad89a2406ea8d883a89b3575c26c879b9aa21db630b8d6489b312dc20e85251a96147428795d70bf6017c05084d909823594304860f1f36359c14592a52f4235346ac8045067201e4ae2901a89b3128c6b392a91ac9028626c8cd90142109c0568d612e2e10d46ad44d98142071621d8d60827b58446ad40a19ac25efc6a880a10942358c0eb8d5903aa352c17281cb1a9e07443cd876d1aba12746af83b70946359c26085b5235a424c3d597c310861b0c26c846d282e1aa42d297b6814306bc0508d5903a6073c0eb8d4b0f36358c6b08513025a1eac431929c8143130409e80a1038a353cbdf8d5100b606bc14480a90f8a5db46a581d51ac616bc7b786c303ca5f0e05680b906fa0dfc1618d54aedb5efc6a8805b098202840d7828920ca1f3c1728233002a1d92050c4c12f7e354403e80a11a9a07340e781d11a9635646b197a122cb144c6b048b7a0ca1de4b0841c589825efc6a881af038e07140e488b71a95130606780d32f9504f62fd876d1aba459466c97a92ec2353c3b68d5d2f7e354405d841f0846488c1dc850f1abe020409e8d4b098235640e781d70ad545968b297bf1aa20a2411582271ab240bcbb651658bf61db46ae80bb22ca356cbc1d1891ac94596bdf8d5100b606bc01c96112fa61dd411487a110d601f40078d4d025607346a54f6380d60024202476d9ec61db25c8c42922c91db63b68d4b038e353c0ea8d630b5e35842df842f0a2204f45c84f63893e1db46a581cd1a9a01f40d797bf1aa2016c0e38d4f01a6074c6ac828920ca41840ea8d63017602e42138f6f0d8635842888407253217ecbc148b79ab235343cd828905ca5f0a3b6cd61093e5efc6a885150eda353cbb081c5039233646a68d59019e22da3b6c515085e127cbdf8d5100b606bc64280d30b6a3d8c3d587a51052210c42c87c308064a64268973f0a96153c8a281e5002619fc2ba834f20ca09f43b64f63af7e3544ba08f632fa15f56baa8cd8a05f40bc0384f3f868e3cfabe9d7bf1aa2016c0d7904b00fa35340e681cf2fa5086610c8260afa743646ac57d185ca3562be7c2612f9b0c9c0b657cb9a9e5d8466c4f63835e074c0e781d71a961e6c7b18d62aedb074c0e7976d1a955f2630b823caf8f1eac4148406af8b1444b22859910be2092be1c07d0ec95f060098d53081217ec95c57bf81725ef697f93aaaf770b8c11d57b991365b7e43580072dbd5ede25c8424af6b074c0a257b3837e5df2bd8d1970c3a00c427886feaf5f038488557ad893a5eae1d48454af5311046b257a78756101295ec5fb25795e961bf81e4a57b0a5c6a9807f0522355414f8d6700b209e406a84a30d8a4af2bd1c32b02d922266b386c5094603542fd8279017a143c20a88891a9601640df97a11aa20a5c6a9919925655e860df805905ca450483290710f9e00541195141801e00448a0579f853a5e7641a8d509113106444453ed8d8a4fb2bcdcf9b1ac9437686e85a6af330df4ab3579787124f02bcac50f1a9e35840ae85b50a4a358c25081b70b315e4e03b80e2af2314946b14f6f89423dbabc7c1d70cca5c32bc6d0571aad5e2e3288260921320f441c87a512115e26220861724ae107abc3c5fb0d7e1b3c6b250fd80be43f2bc2cd4f00ea015c03380c11ac2059417a831905e235446ac8289036a21ac00197350d860af294fcd632ef6358c829881f00ea030420180130012355c03582f505e21de46a8929f1ab15e060da827f10d55df603f828520c901d603a97812b5f053c6ab407582a204fc030849f093a128c6ae8d5f1ace0edcb428f8d2efa1c7431180752b5d5e0609f849b02ca0be41768d65093e128c6ae8d670c1e5432816c22d205a01c2bbec49b093e12842518d5d1ac6359c1db841d00ee45aa92fcd5705ea354292cd0b924bd1a7644380d30756017424e808100be1a746aa969b2f0220bc41e9065036a06dc6ac8d6324b25cfc6b05259893a1b0c3628d6722d64964855c65108b11a7606983ab093a017c06f91af24f65df46b1869d036a06cc0d88d591a9635346b0916b22ce359c41e90612c82101428785ff24a60c046a8469daefa358c8d7927b1ab6034c1d5805d093a020434e840510424184416883d20ca1154b3782790ca21b0c34d8d6709761af234ed1af24f6037c6b080d30756017424e80810b6a459c41d8839107e20b443587c508aa09e40f2869d06fa42ac6b3577da35e49ec069849d0b5e134441e90612ef95e0e35f8d66af03) (q (ReplayFast.packedGroup 6 0x114c194832d0a2f145c3298898afb3082424d80f51a9a026c67a85ff0faa4db441481bd080a358c1d584b31abd029e24d87df1ab2026c0538d572f170bc42e240a7893602c43ef8d592126354402d80f51a9a01f404d80a90f2a1e5c3d388611062029c6b3978b096235742ff88351aaa5f6432886a10d865de416157d98056096a202c49b08095e2e07a8d4d00fa026c24d90931aa2016c05487a70f2e20c40538d6720ca4184072802b1abe5e2c130832725f6358c25b8d5d0bfe0eac202d05308095e2e6af849b00fa026c02d8797106219448fa849b005a007c22c845707560ea42368d5d1ab60fdc21e8d64814f126c072802b097212ec25a8d5d1ac6357c97d83ab014d1f7e8498d5100b603d46a6807d01ee026c072802b06a606ecbec84c12fbe1e9c3ef849b097212ec25a87971aba358c6af883125f60eac19597db08b11f7ebec80f901ee1f7c855c6071ac91f7ebef87a72fb2130407a8d4d03760d4c8498d5101f203dc072802d00565d1c8558d5f0fbe5e2cbd18d52a15700b4bec97e72fc2357426080f51a9a01f404d81bb2126354402d80f701f25d1c3cb8831075642ac36057e7afb2130407a8d4d00fa026c0dd90931aa2016c01680f701f25d1c3cb88312fbe1e9c1a980e50056358cbf38d5f25f60cac6a9978b0cc6194437f84590756357429497b6afcf35343ef97e588d615fc2b247df80b6194433287df1aa55d1ebf28d630956129c6ae8d5f25475edc9519746afcb5f84bf1c49f1ab95f8629297b6afbf5f6426080f51a9a06ec8498d5100b601f407c80f7013602a42508d63093e12746ae8d5f0a4a4674b4257d989825f62bedc6512f16354abeccd672fb604e407a8d4d00fa026c0dd90931aa2016cbee879710621e54430802d2fbe358cbec85ff1aba3594b4284211abe10f49a58d5aafb3026cb3c86512fb15f7ebee802d231635746ab90931aa217fc02d80f51a9a01f404d81bb20ca1de4830815120a23d8c66c57dd81ee03d425784ad0952358c6ae8d5f1f565a12bedcd672126354402d80f52fb2128c32885fb1ace35340dd807d01361e5443086a6afb303d46a681bb06a6424c6a8805b00fa03dc04d80e500565e2c6a9832b094602a43d3816caf170d0413050939066424aaf5c61d0c4a1bfa053c459064e5e2a04dc2790056026c11d95eb1ace026c16a97d909e2029abecc09b04f200ac11e55eb813609e4015823b051a3564bb7809aa12700ac11d40a78c3657aa04dc279005635441418d5304b635441418d5305123564849833b005a009400f94a901360a2c6b3802b0cc6029c6b197d709da4fcc29380feafaf13c4bc740a79aa20a0c6a9828b1ace19946af865105123564849833b1a9a0c9c13e8d55014209e404d90fd19b200948e18d4f014e028c072802d0b5e4bec3d887b50ef220c443184590b2a00241d5850f1aba525c21390c8a12735441448d590506354c0158fc0813735441418d5304fa35541448d590516359c04d827901ca00ac05084bb1ac65f5c1bd903f06ee098417182d51a9e0df41c486630b5e56c418290931a955f5e1458d67096a357c25c8d5d075612ec6b180250506354c1448d59014e0394016801f064e52a419d8d4d25f61ed441884590ca23ec28c6d18d25f54a8e25a866125455db605181c30b8a0bc46ac55cb8b561284431879b0b2922de9118cd90b5612842608d65087a356cb08879b0eea216c2ca479b838206dc6a595af1a9d0a1e02b84a1098222da10bc79b2e9a358c10b8d611ace084c6a9828700fe128c260802f0042572c20f96490882356c66c805709d240442948d4b038222daae5cd671aa602c425884111abe19c432a95cb00f23362ae5c43b17691e6e01784252d0a5edc2108d5f1ace12dc6b1849b0f363592988c1b71edd1e6e220843d1ac233646ad927b0b560ea47a4883b105a115410686551aa5140e34a8207005e00842fd85df0f360b8c16994830e3a08dc29086291aa24efc145823319b241143ba84c12c22356c2fa843d22720fe420e8f8d0a0602f405884950da60afa3cdc02b01421e6c6a5814526221c6c7c7479b8bf61e6cae5976d00fe08346a9576d8516016425184c1040e028483287cf04660b946ab8d590526131aae5c027038206cc0df8d631a9e356425b91c2a8ff0b4ca3f9482875b06fc02c84c12eda5f5c3ba8779103e1e84098812b0a1e003c00b975b1ace572c6ae849f112e5df42fd83acafaf1304be2c1c500d55db60df80590982000c004800502561eac3d2821b105217ec44b8d5d0c46359cbadc4a3051a4192babc05b1aa601fc3ba886b1aae5cee6ac81bf1a9606d4bab5707895a17fc2025631848a58c2b4ac5af036e357424f97c51ac13dce6ad8d5d074e127c02e8427098202842598f731ace5a546a7973b00be037c87e90e521d20a4c6a88d531ab217fc0da97072ef95cee7b98d671aba356c66c973b0bf65db2b9dc49f098210b2b4acd5d093e356c26080a12ec2038466c90e502de35427b9c4b31aba356c050829521fa112436796951ee6353ab4ac6cf014212cc14a90fd19b2127c26096950bf610b2b4ac49f00ba13047ef91571aa6356403f81b5050a22da8ddc8631052356c21385b5098246ec6ae805d093e5cfc1d393310d861b1420285111ace17ec6b18fdf22ae354c6ac807f036a0dfcb4a51bb884e) (ReplayFast.packedGroup 6 0x17ec20e84ed0a1e00646a5809b01ca0704250907100fa45046a68d5101f657aa04ec32b1f3e1dec3298cd9013a35440538d55027b0354b088d5b2c923592053c02b014e0a44178409d8ca633641958f9f0ef61ea48138427013617f409e8d55013a029a329c32b0f56210c2139761087e353c6ad8d610b6a5f4c8dd8d55014e5f44bba413d9aca10f409e45fd848a58c4003822c8657109c00c8d4b0bfa35643298099014a07040d981b9014e358c6a78d4d1aaa5d8407d80fd19b20cac6a882450d8204be00c8d4b01ca143c09746c1814e355404d802d014210942fd919d0462359c3ea86c510864372195c29d0655194e00c8d4b01ca04aa2fec0191a9603940df812a814f00646a580590136039401685fd05220a4c1478d511ab2354c0df807f014e13048324601a0661b7a2fec0191a96026c072802d004a028405f90fd0182038466c8d4f036604ac3b28f9f00fa000c3bd8d4d00d603ec07e8405884e5e6a195c0191a9600ac0e081b91ac635342ae80fb2bd608f2178c4a31ace188c11e4133852200acbdd40a78f4a1f3c09991270dbd016e171823e8033026c072802d01ea03dc07c8d4d00fa029c17880191ace0a54150829b053e35546ac8d531aa20354195805b080a17f46ae97e11ac64a8c6af92fb094e410a2fec0a70032359c14a8d55053e35442fe80f51a9a0a846ac829b1aa60cac06a82f10136355c0a88cd920a2053c0388d4f0eea0dfc40083608bfb0914bea44058032359c07c80f72155006617880a701ea353403e80f901ee026c00c8d55052210142fe8d650c023e646ae46019aa2016c25684c10f1d17f620280a7003235541488d5100b603d46a682f100fa026cbee878f2eaa355cbac8cd8880b03d46a680a7003235541498d59051e354c19582f101ca0ca63d7816c803300646a8802b01ee03e46b28d5705ea08fc30a96928033029c057801f0032091441a8cd91aba22bc6b2401981aa029c00c8d63095e0ca42028cd88a2f5ea420f4405906a357405797a922050ca6178805b01ea353403e809b0f2a409c1948d5d2dbe33d2194c2f100b603d46a6807d013641943bc80a7017a00b409c8071084e107200cc4a300b6035417880a701ea353403e80f901ee026c01687950fe2409c1948d5900323364bb08d4f0d8a22fa00cc2f100b603d46a6807d0136419405380bd005a10146ae9053003110162928425083a17ec213878c865302f414c8d53041233d41948d5c85e3029c05e80af01ea353407c80f7005a00940de81b10376358c6a78d5922d65d848e1829d1ace33646aa8d5106525d7c6ae40a781ea353407c80f7005a029c28b8d5d05e206f46b183298a4a10947cc8d6485e3009405080a7017e17f46a783291ace5ebc6aa86c509460bc406087df1ab2424c6a880f51a9a01f42028fac8bfb0ca46b384a301ea35340d884050652359c17880250142029c05f80c12126354402d807d0136039401580a90f2a1e9c430936d0d4e354c32897ce880b145c6ae84051abe029c07a8d4d00fa03dc04d802d0bf65a1420f8d651f5646242208d631ab60a1c66c45178652359c17880250142029c05f80c12126354407a8d4d013617fc25685171a9e06c42fe451781825d8444393b919b110161948d670952009405080a7017e03043ef8d592126354402d80f51a9a01f407b809b01ca10146ae851702863eac1bd8d63064e06f482192fa8a2f10146ae83291ace12a422882f1004a028405380bf01821f7c6ac90931aa203d46a680f90136039401684250bf6145cb868d62880b0ca46b390931aa217fc300432985e202843ef8d592126354407a80f901ee00b432986c11abe1ecc19497470dfe198cb958d5305c6050c81187cd105a1012194c0a70f661afc36180a101ea03dc3ef8d590ca60bc401280bf0182353404d80e5060a0ca41bd8379064e0df47e48d55056a1fb43d792fb1ac6149cbeb47b3814203d407b80f90fbe356432986c11abe17ec8ce86011ab91b06330866506521bfa329c0a70fbe356407c80f721565762300c2f1004a028405380bf0182424c6a880f51a9a026c25285fd0362353cbb088870ec233622fed0532cfd145e02d807d037a3e9405482e30f4e4632202c6510bb61164bdb83ab1ab90bc601280a1014e02fc3ef8d592126354407c80f7005a35942028d5d1f36110466c824505e1101601280a1014e02fc3ef8d59212635442028d67106a0bc66aa8d5705e20e24ab34405a12635440538d6501f203dc30384051aa61afc36086cf0cca35546af824519b25d8434e8d4e880b03d407b87df1ab20934050932f065b0bc46ab4329860a4cba053c7df1ab2424c6a8805b01ea353403e80f7013603946418c85093613040538d530ca635743d98d67097612d46b18d5f037a221c1d580a920ca1e5c3d3906110624bec0b584052c8211642298329065a17f430085168f6720d46aa8d57068a45e2329c6532126354426080a71aa6082424d80b10fbe356402d80f51a9a01f404d80e5096e12c425c8d631abe359c0de86550f2e1ecc4188327117a5dac66c82451aae45e46aa465381ea03e43298d5d096e12c42b54653a126354426080a71aa6082424d805b01ea353403e809b01ca320c64297d91ace12ec25a8d631abe06f444383ab015241943cb889b0f4e418441885fd0c024bec0b5964108b2))))) (q (q (q (ReplayFast.packedGroup 6 0x45cc0984127837217f46a6401b80721dd482287770876091413e80d500ae320c64282990542354c6b3807f2046128c4358477024e006a148cd4b037e4362099cd610866415c9cf8d5905ea352c28a81bf2e5d029e0da97a4813b0ebcba9405baee6353a012c1b72541006604e8d5d093e009400c8d4e804b0094260809d1aba5d844438cd900b6026e414877f00e1016e04e8d5d110e029c6b1830300b63534b20975c804b0d7c6b382911aa2029c6b180250032353cbb0960119b209146aa401986560d7c6b3813309820c0c00c8d4b01360394adb435f814e358c19584c1060602746ae80191a96026c07280a106be35542028d4f036649cc66c90fd0966357c0408822880b0cac0538d63004a0d7c6aa83030032352c1488d510982026c04e8d5d0bfe5e846ac9295071a451a1afc09d1aba0a44bce432b86060a446a8809d1aba00646a5809b09820cac6b385ff2f423564149979f1aa90cae18182911aa200646a5809b01ca0a8414d8d591aa606fc17290f4860702746ae80190656352a148c303014e358c14b8d53053e359c03f809b0522355406a80191a96016414e8d59037e1e5c418805b1a9a02746ae855f1176357a181c05b1a9a03f4016801f004a00ac11d823d2b8a182c6b240a78056029c6a8835f053a5eec0538d5106be0a7400c8d4b038202746ae851900b6353407e80fb0136039401591330f5620a4260907100fe02040098d531abe102419d85fb2112090c33383030dfd0d7e6ac809d1aba039400c8d4b06be44cc3d588290f4a029c6a881c10a32016404d84c120e25df4be0435f814e354417180191a960704015823f257a08ea053c0191a960d7c17280a71ab10d7e04e8d5d06be359c2ff80191a96070428c809b01ca13048a09070814f029c6aa809d1aba0d7c6b385ff080a028417184c71aad101604e8d5d0032352c072828f0526354c6ac82e50c0244ca1afc0a71aaa00646a581c1013a357428c809b01ca0a5426088230267016c6a6802b00fe02046a984051abd029e00c8d4b038202746ae85190136039406a80a719b25d846a7835f1ace208c015807f0102354c6af81330f1b1994866435f813a20d46ae413380b6353404e8d5d0032352c072832706763564172913310060d7a053c0d50032352c0e0809d1aba146402d8d4d013600ac12280a70bfe359c099807f0102354c6af829b080b19940bf8260826700646a5809b038202746ae851901ca208a053d1c92cfa102202dc09d1aba127c02d8d59014e355420280a101aa00646a581b900fa016404d80e50f1e1ebc09982e32f9a0dea099c07d0032352c0dc80a71aaa0354099432b8a2a358202dc0a71aaa016c6a880191a960b9419540a7814e359c02d8d510032352c0dc807d013a357404d80e50982127c6ab95d10eca358c17182e52f2e3562195c0d506560274bf1440581aa029c6b3805b1aa200646a5809d1aba0a846ac82e5093e0caa053c05b1aa202746ae878d014e016c6a880191a960a4c6ac82e509821012053c4c1013a357402d8d51014e1e3641a8d54814f00646a5805b1aa210146ab82e51ab2029cbdf4405813a10146ae40a7813a357425680191a9606e403e809b01ca0b8c260876480b700ac053805b01aa42b46aa405b82ce029c3c6802b00b60caa3c6c09d1aba006401584ad1ace0a7c12182d50edb13c407f40a78056029c14e976f0475029e2608d591aca1844053809d1aba359c202c4ad065700646a5807d037204ce072809b0ec9029e04e8d5d1ace12b400c8d4b037201f402c809b01ca0b8c0998d5501aa5a1c3c78d530f5e5e8a04ec79519b2029c2fd809d05c600646a5809b005a00943b68d5105ca35646ab832b013207040d981b91ac6353c6a684b7071603ec07e924f2386354c6aa8209048a08bc8228775080a01c2195c0191a9602743b68d511aae0b946ac879519b20cac05385fb05c6026c05087a90f1a131c6aa478d8032352c3ca8cd90656029c2fd809b01ca00b406a82450f6612e43e88f9f025a143c20e8427232a1e323d9c09b01aa0cac05385fb0f2a3364122936d1aa600646a5809d05ca35641718d670fbe3eb43d9807d06fa5d8a3efc6c51acd1ece06a8fad056a00449b287ee8f530a4c14c8d551aa60354122936c8edb1db40534795af520064016801f09b201e4058841d1f4613b429746c18942358a28bd0e51aa10cae05384a305e35b1c6b340a7805a029c20f84270032352c01284c10656358c28b8cd905e202940d981bf0372353c6ac8d4d238635546b2843d1ab658443bf88430ca6134c2af97428ca71b0c36291571acd17f601c91252eb90bc601680a7084a006428b8cd90982143c6a580e5025a0bc47cf84a30ef6359cb088d5b2ea6359228bc02d014e145a195c4c1005a029c20f80191a96070425082f12f523362178c02d014e107c21384250a1e00646a5809b01ca04b44118f9f000658ba097c33b1aa5029e00c8d4b0136039424d84b70962358c6af81c10102130441180191a9612dc8b28d62813b027425b8d630032352c24d81c10982039404d84b11abe02043b2409d805a027420f85fb083a026c26082f11ac6358426c8cd9065604bc21d8d550f523e7c05390270ef63544035800704650cae016809d083a358404d812f0f523e7c813843b0ef604f42fe8d5085e31304016809d083e) (q (ReplayFast.packedGroup 6 0x85466c843100b604cc6a8827d048a035481681bf1a96016c0998d5104fa0354171865a8267016c10a8cd904ba09e414f8d6709461b1409e8d5d04c604cc2fd86a48267085466c805b01aa097413c829f1ace0a5c6a9813d1aba128c03f81331aad04f609e825d052e354c14f8d67017a016c06a821519b23594b2486171ab6488c1b08d5e827b097413c82971aa6082c03f8063003235946ab813d1aba145c2608615072504f610a8cd90c2e0a1c09e8d628a2f08541ff844689a720ac35144c180c600646ab820b273e0bdc1c9c2db24b10cae28b8d5684bb359402d821519b209746ae849f256217ec3088d6705021b1413186a484bb185c19580a109724c1a02dc21519b235546b2825d00b6354430b82f480b7355412e80650142134c02d84a31ace0a5405f405b9aaa016c1c98d530506130410a8cd900ae1a7403f90650f9e1b7c171879710c6134c12e80650032028405f82931ab20b946a581450a1e149436acd61253a358a34ec4d31aae355412e806501425cec14980be89a70e4c6a98283042a33646ab84c11aaa097402d8057017a126c25b84b10972358c6af8d6709a6145ebb681c11a95134e32a807f0f2e202435086c3057d0e4e10a8cd91aae13046aa825d00ca359402b80a121d21eccbb89383096e12c425c86c307260e246ad8d631abe359c6a78d59086e020414581b51edd09763cd8d5d00b6359410a8cd901421304218849f0d3a357c8689061107a145c6a990e921ca354412e87ef0d86134c9c1927a84bb01846a5821519b209747ce82890f5109760d981bf04b9145e6ae805b042a336434e8d5f21a2209c813849f0982145c36a8d5105061b7c3f68f9d05c6196c6a546d58f36028487245178d3a357c6ae879b0142145c02d821519b20a0c7ce8d5724d25cea34ecd5d093e085466c843109821e6c02d8d6500ae006405090e51aa21b543e887ef1aa60b0c34e8d570526359c6ac973b2efa41843e78407116a143c17182e52eed1fbe050936121d11f463cd80a121ca35446ae805b0fa2359c14a80bf00c2352c3f693cd1aa51fb624f821519b2130402b8d5707123564b9d82e50fbf5df43e786de8fa3127c10a8cd90862130402d80570516355c1c983891a9e35640da87b31aa65d5cbbe90611ec51ece14782be8dab1e6c05090e51aa2357402d8d650d9e355c36a8fc90712009c00e80611ab208846a582e5286a0c4c47b46d59aca1b3c6b386d30daa1d4410a8cd92ee2354c7b885531ac51e6e3cd8d5c8f535de46ac479b80b602f46b29177057e359c36191470f3618046a8479b842a3364218849b0516355c1c983891a9e35640da8f9d1abe12cc6b188c123322102300c21b202e18ccb4144c7886e5d0c89283a900de1a5c3ba881508a909762638d5880b7016cbb8825c857710ec2d5918100dd09762608d6500b61a746b386011aa217fc6ae85fb04ba488c6af821519b2354c1b08d5b231202f415d43618caa12a401c84372e860ea499297370bca452212ec4270c0235446b2805b0d3a359c145843d1ab60d8412e469d8d9e55f212ec0a100ca43a410a8cd9007213043008d51094602fc149975700d5016e3008d510bf63594050805b0d861b3c15b8d67051617fc6ae806504ba02fc1b0c4b70962358c6af8081050d097626080a109460df410a8cd900ae1a7491184b71abe358c04097791ab2070c0548797100a20241b086a324ce0c9c328825d1aa5016e3008d510bf6359410a8cd922ee0afc6b380bd04f20a4c14785ff1aa635748c48d5b0072016c324841f244645541d28d5f0952085466c84c1086e4e34b9b405b842a336421384c109465d5c864805a850f10f46ad821519b21e6c1434795a1ee29b234ec065017d18062fd821505ea336226cd0110479131e1c68d4e88ef0a7c9584409af22352a10ac2151ac9101603c92572e790eb61409064842b08546b383ad1aba1104a8d92a8875b10246aa969b2eaa352cbb08d4f0982358410bc49f036610bc28a821700265cba10ac4091aaa5a6c26097611a9e5d546a581b300b2128c36282151aba3584b9f85151211085e21783ac842b128c34a84091aaa5a6c26097611a9e5d546a581b30882355c10a8d51042e01fc040807d1aa6357c6a68f8d2446143c2fd91412f4235641719076842f110420284c109465d546a5805908123554b4d97611a9e06cc3cb88630d2a355c10a8d51088216bc10b8d5f2f863e3210bc4091aaa5d546a597611a9e5f2c6b042158882185cbc49257042a085c1dd8423123608fa204c0df220646bc6ad97611a9e11046ae96950d3a358c7b98d5e880b13646b143ad83661454249435f893e10a4890409b9aba354413e805d0982126c41a8d67096a12ec6af8d6301020eac443809b20ca4184bbd8402813706dc6a797612ef6336404d96408657085cbe4413d85ea12dc6aa832b084a143c292974d1a9604f43ba87a1047e08f4171829d026206fc6ac432b9ac210ec260802f074a0ebc1db8d5b1abe127495c95a11aa6359c362973685eb4e8c177cd5705c60bd41778d4b075a3562181c24501aa435a093c3af01aa135c6b286c52ea6359a00dcd5b007210ec12280670ca644946af801b089e488a00dc77f0efa1fc43ba87a10876091413e80d5014212c4b4291890a1e356cae58d630a4a352c1488d590ca60ad41be801b024e) (ReplayFast.packedGroup 6 0x304058821519b2015c4359065209636f43ba87cf000e143c038822f084e10042fd84231ab9027e00d8d4b0022030410a8cd900fe01f404f8d531a9a133c818406f8066005400d8d4b0022030410a8cd901c2353c0d990311aae0b8c1c4806f00fe01f4bb2406f8036352c00880e11a9e06cc060821519b2015c43582628067005400d8d4b00220304058821519b2015c1228d551aca355c07083891a9e06cc019886b20ca1dd4830961100de356c00480050eca208c114850f112e35741d791428067006c6a5801101c2353c0d9807f00fa5d9c019406f8022030410a97c519b1005600d8d4b00220304058821519b2015c6ac81bf00de3544172801480df01bc105801100eb02bc11d406f9ab201bc6a880750252356c00c807f1aa6084c0408d5f002202acb29412980ea003c00182e30036352c0df80110182085466c8437256e01aa03ac01b1a9606fc00880c1015e085466c805720ca418403a8d5b1aca4c849588d5d0bf60d7a03ac011015600646ab82eb05ee082c92c406f85c6006c6a58d59037e004406080b1042a336402b80159aca00cc43590650eca1dd43e78005002a584403582331ab610c42fd91891ab900ce008801b1a96030410a8cd900fe003c6a9812b27063e7c6ad877b2c21006e00d813f0065016e2d78598806700cc02d8d508067004403780e11a9e006c03a8d5d0a4a358c0db84a11ac216d410a8cd908764e4401980c100ae04a409e841514562a3c48c8132827b295c55f8957026708944354129802201bc0708d4f003601d46ae8d610b6a14949c88d630066143c060821519b2015c2fd88b71abe0094113822b141501d6019881f002201bc070801b0a1e030410a8cd90862127c94c9641080e359c6af85fb1aca431c6a982830f2217140b2405ba02e01ba019c01b0022085466c806f0066354417a871b0eea030405580192c22356c80b820b05fe4962019c8510eea004403780e11a9e006c28780c1042a33646b28d571ac210ec2da90c92c22152c0198d5b09e64e0c2fa8d53223a0a0c6ae849f0f225e2cb9d401b803202840a2925f00b6355400d8d5d003202840a28011018202c410a8cd9048a038c21881ff00e21dd42d3929e80b70064050814500b60cb46ac405b8022006c6ae80190142051403a82e3016202bc02d8d51025217fcbc38d6682530044060821519b203846a781b500ae10b46ad8d6527061f7c6a9405b803202844198144803700640508145002202c410a805b1ace006c6aa80e102ca0be417696c72a19026e29f85451671016e02d806f8036355202dc21519b2358421d80190142051400880c1016202ac0708d4f02ca16d417c82ed2f0a54348cb87750a0600c4019806a8037085400882a32b5e038a008c05b01aa026c6ae813d0022006c25b832b1ac5006e04d8d5d042a336402d81331aa20914008822d1a9606fc6ac80a100ca07046b1916b1ace49946a981b3003601bc3ba877d208a1fc4811905d24aa04a46ab85fb069a5a1489589411abe124493d832317a108b600d813d01363574032805b0266354413e821519b2091400c80a1028a0b8c0378775208a408c11682311aa6001c2fd9685225602fc6af8d5b0536131c6b3406f8036026c6ae821519b2016c0998d51048a035403780711ab6109c12ec3af0839006e04d8d5d00ca085466c805b0266354412280d5014209746ac92651aa6006c2fd905d208a098e3ba8127a26e358200dc25d1ab2004404d8d5d042a336402d81331aa2091406a81271a9607046b18d61087601c46b291890035049e287813d013635740998d5100b6035410a8cd90a4a35846b1843b0b5622dc1818d5f107a1344093927a84bb004404d8d5d037e070c2044011827a026c6ae806500b604cc6a8827d042a336412280d501420a1c6a9825d1ab600e421b806f219646543ba8081002217ec822885b1abe5a1411684b124ca35641728d571a96053cbca425d850e354c09e809b1aba019402d81331aa209f410a8cd9048a035402b80a1075e097483280811abe12c493280bf1ab20a6c13185fb111246542138f8c84c7026c6ae80811abe12c4bc1425d850e354c04d8d5d00ca016c050826304ba107c93280bf083a356414d888884bb098c04d8d5d0962357c0408297084217ec12e42978a1e016c0998d5104fa035410a8cd900ae04f404d8d5d0962357c040879710c612dc36a4287827a026c6ae805b0266354413e821519b2091406a805700fe4db495990650bf621843bc806f1ab60ebc13192232646357c6b386550d8a1a8a131c21519b2016c0998d51084e0c0a037c039086e01ba12ec13d00b604cc6a8827d042a336412280d500ae5ee209ec4a11ac6016c0998d5104fa035410a8cd9048a04f41488d590136357403284a322d6359a09ec09b1aba00640508075028a1494360409b87fe016c0998d5104fa085466c824501aa0284baf809b0862127c6b387610bf6359409e8d53053602fc0308d4b04c6230c12e4263837e0a1c6ac413d8266354410a8cd900b6091413e849f01aa10c43b08d650bf65d7c6b383ff013604f46ac82a104c60a1c8c28d4a850f06e40e08d4d1ac6455c36686c90aaa1d42131c1331aa201fc24f821519b210c402d827d048a035412ec057217504f60998d51041201fc24f821519b210c402d827d048a035402b90bb093e))) (q (ReplayFast.packedGroup 6 0x45ee0d98130a2f3034cb9f517388be5bfa8b2c67b2ae943ee25190faa2c71a24a0f50cd805643328a4c573239d450e2529350a28311bcbd64f638eae3d8a28bc31d0a2d20d602f88349723127c5c843ad8e360eb289bc5892a8944ce061968ca24f00d4b56503f852640fa892c5112c8944860c2963ea23315f48f047bd83421ef2882c68b22f543de34496b09adb01ec6b650f589c25aba872c7092b01437602f960ea1b30b54ad850d78cee4b52868c70123b1065e1a68196a19b007c98150cb8afe5702863c5850b8d42ee1699482a15719a433784b9275d424e06c90e691f3036447c4fff809e3ffa844c0c52e11421e0dc96a0847f08fc11e82e304f21d92839c1ed073541c6253846f0b5e4d2caaa8f48a0df073c932438f871e1d42793c29b1b4b19948e94d318dea4e6a17bc2f7085e369217bc2f7086a10ec69842f785ee3c9a829c58520a31a4c1f0848ea0971d64a275045a3624fa228dc5cb0a76146a821c571079615149095033823e47e2818d3ef0e5540b69ff84ce916722cc8378330a0571c441734d658eb60ae434786410dc1213e14f93aa8a37359447044df89ba1c2c2a2856f0e4a587445188a1108a213c91b88e10a36137c01f81b30206034c3ce9118a04f4ae419f5023a74a516484b50118052192a7ebc70523d53eb67a981449f571d742c385c69f4b0f542824f73a4ea1c9a7b8c57528ad3d8e38a8fd69eaf0d4434087629b270d3cb034d67869e1d8a6b2d3ff0bcd358e1e194749ac3138ca3491349abf1a04a5c4d5d87e60fe40268f869ab73ac46c982651d95356663c8c810d2e31fa6abc3152cce355608d90069aa7493c3384d5186a202142bc8f5704ed2e1638187051709353e27486fe9a9b17540148d4b87c2482a6a4c66f0cd20a6c35f4d3b89c64b342cd91a9076214b40a385be83cf079c7774cf58ba651ca378c4dd0de2490226cc30b061a0a7426c4cd98ea64b0a642c29d0485320eb4391d5068a0a740e7837897a30d9416891f69673045c0b247d38e760b1c3e9481d807a0f3440e808694af071437c9676941714dc11849c597762e9429f8b9a9317445c8a8494189fe0f2ca9549198eb6489a47bc5812b8d230e25d91570ec2576245fc49f24e522f60d981e08d971b4436587509177138c23196c50a1504f62ea81c5254e0834025813c916f1d5c91e48b5869a0d244c548af80ca56d244dd1970839226606c80949113118c36a8fbb1a721bec026915a910f1cecb2a4837863e33ca41ac0dd25f920ce1aa8b28821313e40844805887258f483990c890074514815912e900306a402481a68357013c02581aa8fdf1d8c37485e68fdb367479691831a8903ce07994048b4316842df47dfa20a576419f47d185920154aa447bd81b21ea602480908f37465c2104791869a09dc15882ad14dd1df627884ef1ecd1d863ac92268dab1a346a446c9805e096412f829b21891b062a291d68d4b178c0e2469d9a2210dc75f465ba4d605aa329c02b003e08822fed5590bd1171639d834b23ad166634887591ea9145e38c873484931c9c84c82488a071ab48b144cf879624ea263c6e91eb913063a6849888bb0b2418a91f688130b2498c438b827e0e2411b838b09d61064298438b862a0e4c1c543ad8bba10643134393809e01140b0438b8062043497f438985920c545ab4361882a4ce21afc2c90ba64c62196c2c906260e741cf908706110cae259929286071bd437e830a85ff568433542f79b4a10dc69d42f589c25afa178c3510d0e20da177c3510d0e02142bc89c485db0f7c79842eb8d2a58d214bc79d02090a46345825725ea45ea143cea705ca3842131c53b046313741e5857509f508be34884632d6108b637a81232d6a08ae1e185ea844f0d34a2e4111803e0444a614225a54e0f6410ac03103bf178c12b81c588c645f209ec08f015e3eec12d41338e9a1d2c247412f8942070c435412985424a5a093c0d10759028625080c908e205ac3da87a710621e1c2298009010d027e069918680df15fc24c40338d6e1afc25a866e8037032cb0b401988ba005634691be8023121c8334007800e00446a8827d05160a246aa8d671ab235946ab83890d9e0af2008c007042a3364bc68d5904fe35541779016800f006c00880c1042a336400380190066027c25084a3002a358c6b38d510522355cb738d58806700cc6aa821519b209140378d50813f085401980e3002101be00a80068067001c24f8d5d002202c42518d671aca183c3678f6c8033001c24f8d5d014a006c6a58011018202c410a8cd905c6128c24e8d671abe0edc6b2860f2ea610946ad850f266a584200ac20b002202bc11e84a31ace127c3118d5c800f0054003978d1aa1001e01980150036352c00880c1042a336402b8c83190a01bc6aa800706fa027c3ba877b0efa00643e287f11a9e0ad40d981df03ca1a04435857306a201f43de409f8066049a00cc38b1aad001e0378d550066005400d8d4b002202bc10a8cd90142027c00381b9038235346b181270eea411400c8d5d2ebe359c9e082e306ee408c09740198022006c6a581c11ac606e46a68033002a02c4055821519b200642ae81290266356c2fe86c505e2194a099c053075e00c41038f8f045e148c2fd912a825308540e28cd8824f00440608215024e3362003c06f1aaa00cc00d8d4b0022) (q (ReplayFast.packedGroup 6 0x14542898eda875b011481783ac900f201c28a8c2f0a263b6c3628f38900f01646e585191c863d0c4038ee09b9738f479b8ed9100f01f441a461d8c3a14642898f1c8c3b3c7c28a8f22875b082c022805f05c20b2411d829f1bc50d8e105804500be0d8c30e814902a2201c17080f7059208ecb3380b9053e0eb40a2461d86c6082c30e90ad273e4ae411e950f1dba02e46f5815302ae4eec917839b1c0a37746e58dd5218137ae30e8de7a5fe4e7a6eacdd51c0a0dfc6f5424984921a5c5364de3ae22103cad1461d880e0d8c30e84449bb7017425690628c3b082c02f80450c4a187420795a326d9374e10590ad2b421b6a49ec71d1ba10d8e105903b273e08f405c80bd06c616a449e8ddb0dee1c7c2d38e6b2706374c2da8e0e9bb724f4105903b2a1e4e7c6e8c2c9216d0c7618e82c9061524f681d8807a73e1f1e0a492fe86c740ec9cf92ff041640ec11e8279273e0b8cad0950f257242b42028407084e054c0a4815724be24f46f88dcd06c637b41bf8dde86c7034c24f805d06c637847038dfb1bb6380c3628db3074e01fc41c973710d637fc2af8dc286c7034c0da81e50f8e201c1b1493d884e163c2df8dd11be20e6c288893d149e2d246e681b70956144402e80d320ca4c4483082b32662378a6e8c39b1ba2384c70495911c02379c06981b500ba24343628f6ea79b14446f853838b1e4e0c2d6974aa7730d3ca0953af85924db202ac0551aad4eae10580450c2a0b24305939b80be4db29c8c2dd26d94e0e2d78dd0a6db1bfc823c4f1208d4d960fa8587034d411e2778030a0770114817c63722113cf62af81a69e673c4c3628ec480ab0ef402a4f2181de0b8276fc03b031a2392203c443080d3b76105950f2572475275dc53b0a8a293a75cc71d0416189c2ee8d569ce70c7c1cd4e6b82b2411a706c49f094612747994e0b842e3b7a6ddcf810a2e4e7a6dbc4ad2f8e04c2203cedd1b763b7497f8e0b084e10fc76e84071b6e4e7c706843f2e220b82732cec91e323c443628c2e9c1b4e7c2fd820b047609e480c849f00ba05640a88dd51c1a381404097052f4d382e76e820b008a36ec8179687047602f488483b107c258d42354dbb853e5ef26dbce0b02a23c126d9c4a30d8a135a203cedd087e109c739902f2d0e405c80c939f080e39ac0ac8f04880f17ec02c849f1d763c8428a840720c239946d98db71d7236ea732d6db1cca05647794f219cde05647884ebb893e1eac3d288291d7614542034ebb80b23b8c75d8f251d730354bd94e73884e10fc81780d3036601641059687202e08ec80c939f015e09e414f85fb1ce63ae479a8ebb1e4a3d1424f807f2eb641841328f3d0022367275cc0d3036601642da82171d723c8479d807f06fe128c81d9362a05f4bfc76ec10d1db93cf620397a70a2a3cf276ec04500be082c97a91089ce73b7410b8ee29c6703841c682c09c3339cc73585ff1c91316e2ea91bf1a9107fe0ff80e298831cec58d4c2f985e316c62085371849373e10b8e329b8f40bc0964dc39b8606e40d981bf1c31370e6e181b10376373a6e1cdc71b854d86321966ca6a3536462a5335896a588a87fc17f0ed9101622097890c2e00bc20280af047942ce03e90b2804b1274069802521fd4c960e783392e4d2f065bc8bc107922f7a8f5d1eb13313d062d58f4080eb01d403c531982f6169491853078af215d44d9518f808e0fea3e5c4e90a5d084e0b387cb04260a64150963502a6463a981d3032859463e0ac918ea60715dc2ba89cea5ab17842348670a31f01148d24213829a054c0ac80dd0392017c8c78205260602fc233837b25aa15a42b5874f097619b433486fb0de6178407f821306194b56233805f0df213c42778d3104264b543a7866e8427084c983530380be2f8405f93030dfa13c4277932f04ae4c1e0228f96a607119c2b4856b0e9e12ec33486fb0de6178407f90dca31f03740e4805f017e119c8c7483589464fb23e5c167106a160452b87caa5f70dcca54922aa5ab119c2b3856922d61be433848358b02037402f883508ce159c2b4916b0df21b543e5c7cb02a6530a8c7c57b0b3a159a81ac0b9015a074c0e3918f20694af6679900706e54ade1e990caa5673e8484352a380fe09ec83250eba28643acb2044958eb21614370849501b6123a950c34d0d0a0ab42fe45018aea0f2c28084ce9bfb14442898dfca53f1bdc37d8628891f12546b9848ea53b1a143438be4a5331a1433d8c68802b118c00a5297913618c2443c7030cfa221a7fbc3551fee5aa28efc70323bd1fe61aa87f924254a4e1f09104a4f703748815275983e19e45e2527393f215144f046058ba21812935c9a30a8a267a92fc71f24bd49a6b518a88a37f1ad48df526784722d1292fc53106070c0c14e8d30a23b014c2fa911ca3d747ac4d7525789c248d292ac573285148f66408a7105662dba909c355066147de4f08573181d47ae1aa8988a35f13a48d751e1adf615dc2b789a295d3309c2b78c5c95cf2b9c2a28ae8a3b32f0c33a8bc485ab1bec16a94dea35f46bc2b151cf8b36412a8e4c67b18f946ee14482851ced46be2749231236a14b28ccc6f70a61086637b86fd0431465607b97b4a31b4dacb2585bea30f5bf42b4411d8e1a2aea087c10f023a00c2844c1b12111460634094da9ee31a0c7b848058072201210bc0d3042d) (ReplayFast.packedGroup 6 0x258670988e7121e0acc4b04e1f9c0a2592709c8fd1c3e13cc05980ab00ca018402f8dcb088e0f0c7098e2502b9384e0808e130b32253270fce051c3e231c030805f1256388405980ab1c4b16641024e2185be057270fc46d09e6372a709c545258e4faa706c6832085372e032805f089a1904abc476f8a761dbc2bb8dca9c0b0c8c4634de38d06172c7c8490180ca0184af848df868e484a463c8c71272232e08f8764918f378c4b288cb129a243c031806100be1d940b18101022e07644808e0d0a764d9c46f8df31d22228c17288451c0a231a706c06100ca383429989429c1b166c4a1490180be01840b181d90eca04044878063060e4cec1a9962711bf14ec9b388a3115a21144099003246d232e70f88df0a8a16a471093bb26761c1cb0e80651efa39640308dcd0a32232a46fc5450b52243c7068e1f1c4224f44778e130e4a22b440988cb022e33cc480834706aa0e12465c90f00ca018c030805f1efa232c6e68e591c8e33ec1a788df214538862a2856f00ca018429987650b1e04049684e1f83b2386e030805f02c5385608b815a9c1b15142b7806100be4d9c26e88a3108a13f40808ef709ba15bc2a293671146211427e88e1007e040428785a9016602ac030805f1c26383493e87772052056c10281832306040c07380e91ad206746e24e13927a5872707c1b703c13836032806100be33ac28c8d209c1758cc6f94e098596551a703c12325b65ad2702c577246d378e9a98de3281137fe38a87329bc702d46f1864501560b0c48780b300c601841bc896111fa239c15992e89bc759b405980ab00c2017cae990449ba719dc95d4dcf8daa1be48f94dcb8a7623826e1c61d1c01367e2c191fc9b331bf48238d7b84ae0d1269fd1b5274e494a621c6ff067a5a7249ec70b0e1a23ba414c5f50c9d201e7bb903f02b518b637d86f70dfa18b4a8597108ee3193c316476580be4c5230dc11f242d185602991a48bb319a4337829b2d39086614c821889274dbc69f440787c25c02202c58b0a190eb62ec93f285cf0d5417387712875006e78a8f0509563c1472e8df70036349a1b1c04300f10c7632a8ec28607032406a8d8484932e04788421b8fd64592095c4e91f1901d6022820b025601e403a80af2562086c38e805f0592465c6ab423fa20a5b4211ecf2d08523cd210dc12b008a01e410d80af2562186c10580750e3a017c9d7421b80be0114105812b00f202bc95880751d72182c38e93ae8257017c02283ad1b7604ac13c8829256104ae1d6820b008a36ec09582492a1d04ae1b18125025624f495c412b9b760eb4022820b00be18546dd840506c604ac0e083ad02a6101c213820b215a4e7c11e95a105c602e418184a104361464009813101aa034c3d58e511c0a393210dc21b01aa0c7210dc4a1038201643b28e411886386c71386c500fe3dba095cdbb080a0eb41b18407041604ac236821b100e42b49cf92b9047a543c11f4303822e35ea009d72f0026124a11fc157024a497c18180bd01721a540a980451b3202640d981bf1b8608fc2af8e629b33055c0a98d9901aa034c7254d9982ae054c092925f017a02e4213811709460b8c3b28059237235ec6b68c4310d61b1441c84d70b52169c70f8e4322f238fa6bdd1d5245d201e02283ad049236ea3b2c07d20b5086e095846d1b7610141d6815306c6101c10d8611022e46e43b28807042e3cbc23c8d9e900f3cac23c8d988ecb39a423c8d7a843736ec20283ad02ae054c1b18125080e011410590ad0eca4e7a095c12b1b760eb4022820b00be18549cf412b8256086c6dd8405075a055c0a98363024a101c022820b00be20a43b2d2b9047a543cad080b9017a0c0c92f88071e2603541718157047e1d942af8e71042e3ce23b2c0d5024a370c6e58765093e3c1a3b2c0590eca419407587a51c825d047104dcb80fe01f4716423f82ae0494af782e300be0f04706803101ca03bc6e1970b0eca169c11f48298416185630a860b2721201e6e58ee4843736ec10d93ab202d0c760698e4e82570eb40228dbb0256092616e860b0c2a017c105936c825736ec022812b0c82442211fc07f00fa38a2095c20b06c604949cf950f02561c6418e412b875a055c9cf8363024a36ec202820b047a497c18180bd01720b8ca8792b9215a054c2038427008a088c323812b049216fc2af950f024a370c95c80590946201c621807d01d6446c11f87ab01a620a47288e4f2c863932621ce311b9e3852403c83500fe01f471242498d2a58d46ac957f00b2019c2d382491cc206fc403883500fe3ab2403cedb1dc2085c729412b82ae0494af7815305c61a54213805f0782043c01880e501de370cb85812b0b4e1eac403882918861b146f18ee0849335649a894d90492313a012c5af004936ee1b183ad02ae36ec6ff820b215a568411e8407273e049408f811705ba481c08680b91dba06046e984452d0a0c0cb858e649ba737fc6e94e05905244926ffc045075a082c203810d00be00c420784449bf729bc6f5c2ad16d9379e38f85311f8e1bf46ee43ad875a379a6f1ced52c863b6a6edc7030e0a305208ec70b023924f649e96868a173d2c2854dd598862d341598a528c4b0e9c6ed43ad80be011410584071baa0eb416d84450c4a5ec26eec91b2b5537561d6820b008a0b6c30586152735372e7058e54985f)))) (q (q (ReplayFast.packedGroup 6 0x248c2e1859b17362e3c29d8b7f0e722ed4131868b0af65c7c8e58b290b3a14a449789bf010a23bc5dc82b10e722ed42ea868b2e3e1cf43a091551a9215a4126833d24b609cc54b91dd0fc924be00e857b02ee55ac99e84690b762004a5642638b86166c5cd857b171e2ee439c8bb51756098c3469219177614ec48f42639756170c2cd8b9b171e14a439c8bb52e3e2dfc1f983cb04c61d544978177267a551c1a1865f0dfa55aa497cb7f125726fc04294391921098e3748bbb205a098a2e1c5c30af6248c39c8bb52e3e50742b1877d88d2183600e8f668b871ce45da8bab0b86118c34691f309de35747dd45c3971e170c5bf86e30dd22eec94184ce8a531ce45da971f0c1a14a4271877d125d240623391f48efb1df419d96768a5318340eb85290e722ed4b8f89010baa24bc2bf84630efa24ac36a493789761f82497c5290a59240630681d70a521ce45da971f0a5a15fc231868d0efa0cec2b487e10dea12ec444477d8d1a118c0e2866d0bb6455a306c5292e3e1ce45da852d23e65af437c89008a5b2e943be8bb88a5314b439c8bb52e3e15ec306852909c6485c2828051125e08541d8907f0ad24c9419d90b925aa1c548ab492f8d164862294c60d03ae14b43aa8bb90e722ed4b8f8b8f1ea61d945bf852927820de412a963517560fcc1e5892e8a5315ec3aa85a90a5124be0eb93c106f2335c14986c5197123265d58b8f16fe0fcc1e58cd28c1b15ec29687550b79170e5c7971f0eaa1ce45da88c9137e15ec90c87650d162dfc5d583f30796021464888990b8514b6306852d0c364032296c52d0c1a2eec2cd8b9b0a7624b630d8b8e8a5b1834296900d1fc62712296c01d0e722ed4b8f857b283a14b45c784e3223247cc2348f6728f114b62bd860d17761ce45da971f09e614ec5cd84e9242a560c8d491ef16fe05f419d84690b7a14b43ae90752c6a16fc5d583f3029e0f2c66348cb8e7e1cf43a08fed10264342306c60d1772232c0eb971f174a2eec39c8bb5123e2eac26485d516fe15fc23186d5038a24ae25d833b0fc1232eb8f8739176a19843068ba517762ee448f8bab0baa24043bec4c916fd19862c081208cbb021464b460d803a5c7c30681d70af62eec5dc8739176a247c5d5868b23961974b1a957104ae09546ab83788cbb007416593c122ae1df492d460d8af62ee4306971f0e722ed45dd891f175658d419d89230ac9183600e971f0af6507439c8bb5054218345c784e326ee4464a34817d0676119c32e866111b602fc01991cb2176559a306d71f0e722ed409082cb17762ee427988cb0e96247c5d585d51202248c2b186ff08ce4be4306912c924700743be491f8e7e1d0495f48cb8e7e1ce45da87410ea21a2c95f8baa824300740bb88cb23da04846cc49018afe118c0e291a10acd23be2af939691db1ce41d5968f094a4aba473cb8d2aa62ea246ec25711b70074823965b0061232e0bb96bd0356530a464d3a1267a197c9da4215803a0fdcb3b817f0429231e39e86e9260a402a433c01d222d0bae12682ea8ecb1a347ee45b78d121b72294d08d17491406294871d0849019600e81212b49017e11b955e803b231c00e8321003a38944a688c70b6e1d5c7c18f630eca186c080805f10ce24e44aa89512482172c2808849125a21ccb0c8fdc80bf0074032805f0c8617d417b891e90cf231c00e8fdb128516de00e8e31129a236c2c7926f0c3656521ccc6e30dd64b121cbc4dd1fad02de18f875d25ad02d63499112803b007447340ab8eb64882031cf011d2217fc78940618dfa4662013c57b1b550076a0489651c62231c18f88cb016a24bc480806500c214cc013894d0a8a231c18f8e15119202ac031801d26921c6c2bf88dd0122248c0428d7e816b231c18f805f00c2058c465802700ca018c05a93d9071a564c2bf84470bea55e205ac8c7063e232c0138e31129a02d42bf8dcb125613244af40b5918e0c7c3b2810100be01840b181d91196009c2b68e31129a019405a85330b1e16dc43388a50e52479447640b5927a0764463806500c6018402f95d51e023a446f9838d1dde3edc172851911dd009e71688cb004d02ce3ad8daa804f017c03188c70166009c1cb83991c3638c449795d4804f231c18f806300be00740138751016a564c2f98220816b02d40558e1f057d02ce463831f126e386c71480b31c6202dc2d3894d1c8209149fa88c70eb602d405582be9c53231c05a80ab003a009c7144e4180c6391c065806500c2017cb534e29874638a415f49379c62386c497805f118e0c7c692492f926e24ba70dc06500c2386c2994901918e018c03083191a62240270dce310b1e2534463831f2692386c38381d912ca587449c4e3fa44e541a71ec69123cd38c67128e2d863e231a714cdab04413856463806100be07cc70a4e27810a09da712c8c700c2017c10081629c4321c43dc4e1f8d22372a709c57b0ec138162be920e9c07204caed4d3d82ce237a4b0c697230123f624f840291ab1c2447e48c7918e0c5446a48fd8cea1a5c7b948d591aa502230ec61d1c05235646382df242e24e470288fd11aa2594032806100be1c344b081d903ea25342b785452c3a1c942c788a30a66211422383c311c2250a4b0c1171a79243e274910691ab23f470f896111aa243c386834f1c26422c1c34e13918e018402f81d91c41) (q (ReplayFast.packedGroup 6 0x245a204c01d081124be00e916e92570074ad14921803a3a7a48fc01d2a9d247600e94a891df0074a5648dd803a4bd246cc01d25f9232e00e90e89193007494a48c7803a4992461c01d2385221600e91c683f300740fc4865803a45aa418c01d1f9120be00e8f6a817f007405f4031803a00c23dcc01d1e951df600e8f4e8dcf1734a8a46a3869a0d444cd45918cf24b4a28dc5770aea26c227ac5770ade26da256c24f1abd12062e68f5b09ea1f4a22cd21b0dce475a1fec6911fb90ca6164889a84c715d41e58e0d0dca1b9cb8d42259ee24f4a0cbc19726ad086e127888a83331c348424197843621da090c01d0e725c7c5da81990242098c0cb84e30afa0894194817f08b211a4a54803104ae0cfc00e8739176a0664090971f065205fc13181970afa175434484e3044a1164234803104ae58d435694a902ee26fc0be91e716520d4c1bc8da907fa4c045d289c511962eea22cc01d02fe15f434484e3044a45548fa825700624d1436695f486530074b8f819902421ce45da8263032e15f427182250ad211a4a548345003a1ce45da971f0332048413181970afa138c2b4846708d2175411294a90dfe3e8c5bf86c30e76095c332845929da00c44df943901ca02146448c99191e324c256828d0d4606ec194888484c700742ea846322fa1b5412b8263208e1d941f786cd2209098e00e84630baa45f412b82631f760fbc1ed96f6832f048449181970b0226fc5bf8739176a04842ea81992e3e146c2ac91552152095419d943918860214647848128c21c5c1208a9724a61642240c57b0901164664382e51915146e0cb857b171e1ce45da81210baa0664344971f0e7e1b8c28d92f90c7e28cc5dd900d07321c9408088ad272e33cc4098353063e14a6aed8b288a37065c2c089bf0af62dfc39c8bb5024217540cc86892e3e45548fa856b0d560214a1c93972e525e3c38b8481a01a32520cbc12112465c7c0908739176a2dfc240817f0efa5c7c0bb89bf02ce066439c8bb50d12479c5948b8f0e7e158c2c783fd0ec22e9480681dd032e21948e04481ae3e06640908739176a1a248f38b290baa1b8c2b492f90c7e28cc5dd8727115a204ca7495da82431ce45da971f0242138c2408fbb07b208561f6821489035c7c24081770e722ed40908199137e059c5bf857d0d12479c59484e317561cfc3748da9174a065c3dc887123e224ea240d71f272e1ce45da81210afa4ddcb8f81990d12479c22c83450df60b449e0866a88b34ddc0eb857d09c615a4233868923ce095419b866708b24c041bc44598ec2467a090c739176a0664090846321ee2ebc2bf8bab0d123eec1e1845907fa2eec80688c688b31ce45da819902423eec1e1846321ee2ebc2bf8b8f17561a2439f873d242a2e6c28d893884c70074b3b817f23e6118c344833b131619b48b581a3811234e2090cbab07e604845c78b7f079623744954121971e2eac1f981a309d22e6c090857b174a14dc4644121ae3e1ce45da819908b213a437c86890242156c87b86690d56230c8cf4121971e2dfc1e5812104c626fa22cc6f90ac20cec8a8426399aa13a45cd8b7f0e7e1bac39e856708a204ac66780850a22531c2404121ae3e1ce40908bb483472e3c5d58b7f07960fcc39f86eb0dd2098c4df84590a5215ec2aa8ba50b223284267887510962504505818b030a2e6c6488ca31fb6068a294c739176a0664344876107fa164222cc26307e62e3c5d58b7f07961ce45da971f0a5215ec5d284590ab21644417802110621bec33383449063066439c8bb52e3e51844188c0d0e2a5062418ca97175e321446c8caa905f26fc5bf80970b8702146484591a01a232222cc01d19aa1ce45da81990d12248448e971f21ee15ac668817f02fa0cec253898b0cda32bc01190e32646030466783ab08b220bc41890612c82143c28c8591193e1e5cbda8301050632aa294c739176a0664344971f0aca0cec3b083fd181a2eec80688c7175d098e5c78bab16fe1ce45da81990d121b8cb319557177638345d24199803a5c7c39c8bb50a52098c271857d033208942e188ef08d2157ca5648ef803a138c2be85d5044a45548fa856904ae0954b6684bb02fe00c435f861f07ba0f0232fc257067d08961f894668333098c2718739176a5c7c5d5865f08c659dc83f816702fe26fc11280830331089600e822507da4a9a32fcbb916fe197c2648ba491bb3824b8f465f96fe5c7c39c8bb50a52098c2e1865f137e02145d594eb0333098c2be84e30e7e1cf43748741242e141408083c3033238842f3465f89c605dc83f892f0cbe0d0a2e1c2630afa14a439c8bb52e3e50748ea946911b9098e00e85290e722ed4b8f85c30baa098c231917d11de095c09e83ef07b6411c018817f2ced098e131852c91db0b64444c13921fd170e13185292e3e14b42e188890aba4e5a444d71f0e722ed4131852d17722eac2e188ed0a52247c37996770d1a4754b668888923f59dc231917d0daa095462184bb0e2a1afa477d62b2ad523b65dd900d123d170e39c8bb50d1a118c2bf971f283a47cc37c917d04ae236c7dd804d1a71098e00e8bb90e722ed42bd85c30b3e16742cd82630d1617548e58b2911de118c8be86d51a924ec42fd8f871f760ac404593c507b632f420e88ed197523be39c8bb504c61a2c2bd88ef127348645dd48ef84c6) (ReplayFast.packedGroup 6 0x160c81950ad843a1ee2273c4e70c1942ae75c921696f719ec3438b7aa15304845d296f1137d2e9e342867b174d0eb62e9871b09c243d492b83dd07594236077922aa0ff043c8fc413582f204d256fc34d06922b7a837d50718aa2d545608fd316111166831845897631a0433d8bb0939b15dc2ba89cca0c71bac27d505d8aee15bc4fc505b863e250a823c577289541165b08c6b16223f4e1278fd2a087321c314491f863e0da449781fd123d40fe3ad839d073e07b4418503b87b65c02817cdbb267140b611b8308a04f476433f9274a017012c02781ac9d771a0475d50038e761ce456e4fff87d65c027f6c36507353fa664f85629c7f46a4a0b8e3e9fbb1ce463a4fd78e7231f2736c7b91cd93f260168c889f6f0d4caed4fab8e9e1d2c8464a35946a15e44b8496f8aea25ba7c8c0b9015a0afa7bec73914d9292652d856f14913aee33d8c7294873aec5214f7b8ba61c74164821d043e32827b8d0b91e6939b608793929c871754a5d4d9b9b36390c0c38e6c85ff4ae417f4f6f84b60a3c9e84f6b92f20d3c5124f6787ca526a358c71d0d6208e43144f65981e14fc601409b81362d2429d8b3a9e9f56340b04f4ba97a1514a624f43a82a275279cc08f20d6562279bc10d0c193cd610e8c8895b30d2456c4adb86922b6a795ce71091d3c7e64f856a9df30b448138cfc916b0d4445a4ef7805e008c1104ee58af22efa770c20123f93b761a48b149c131cec7044edba6ee12cc75c4ed9873e5a0c76ac147060d3ae6271857d230e03bc2b44ead85721b8274fc9fd010a2f9a738c0ad2a1139ae34486a90dad39a627186fe9b7736ec2244bfba2020c22522cbfb1809290e521853f14893996184830d06de4612731d51f05c1125634884949cab0ebca4b4e538b4e07442b44e518afe34e42b18089193d393e3a7874d0db10fde87a83f724ad32ee65d80be997b1cec65e4e4d8bb64c02720c143194538fe2cd92f69aa31a1c6a84e3782024bfa718c57b0b8d38b611b8aae9c5305d43b64e25993e1f4270fc73918d5382639c8b0e95cb0db405f49efadf215dc4f7498d869e3a922d0c4eb190913d627a85a11365146e28d930716e124b649789548e5324b44df8bab177219f454b870d0e5204844c690850ada15cc2bc8ba516fe472c34692cf176926364968351137d24b611882cb29e21ca63948a9702422eac5dc89bf165219f41a781990aee24b2394c231059605dc704922b03ae1984a83423184622eea2e2c57b2395168627a8573170512061a8945c84632a5c240898d0e522b9470a861b137e2eac386875b171e15dc118900d0b8a19cc3418fdd16fd08c65c78bab046214ec5cd820115a20fcc5bf83cb1c3e080405b831f0b42247c0e78e36846308c41a980b684632e3c386823127a538362cd87ca84631fec42283311c3e2e6c118859916fd263630d898c8f9f1f3c82e4ad18eb2431a4c6ca971c1a1ca44c68ad115c9387e0b395829c1b1ca44c6883309022a5c70689bf16524f7c5d24e0d952e20cc3ac870d131a2b945d58b8f137e2ca42bb93dd0b8a076434190c716fd1ca630d8729152e1c340908ae517562e3c8068ba50ade1c944518cbd86925172394ce0d0e51271623486688e5320cc2408a971c3e2b945948cbd0e523f9c4e24729868e162c394940b114607643fd8fe90661387e54b848102422b945d58b8f16520d1c70f900d174a1ca42b78e21a8ba228a70fc5870eb20d1c0909227176a19dc0cc857522da2dfa65ec7591979386e3af8f6499af5a1cab944818c3612025c2c75d25b112065dd84811c36335c5728b8f201a14ec2bd8b851c3e2e6a66bc12117562a5c5dc8b8f137e1c3433e961a8903160424081f3022e0c7c0d6930d02c912062408ae51c362e1654b8ad1971e2ca4806853b15a22e6c45195830ff6335a240cae51c362e147108bab177219f40908a97171e1c34112872523ae2dfc451856f174a1d743b284811769388670d883317722a5c5948729115a204c15883829c3f1d742cd94369c370d245724e1595ca0d2c4df4e0d83f63eaa568c7270e1a2a5a4dac9b5136529f635986b5017d20ce6f38a7d1bce20cc5684de795ca0d5454b47dd8fba4e925bccb790452289a6eec573210921f62c58e3e90db0c546e5465990da21f432c4dcb823e401a6cccd990af215cc5ba4d99936e15c44d84d8d815e3dea6aecd5d08e211bc6c54d5d9df211e46c64d57824633ca66bc167242533561278f3e99a70d241a68ad08c2b0b6c30a4cd1857a3b22667c6f90dfa4a5a663c1cf295d32f62c58fe5023207d42e0855d034d26d64de853b136932ee10185c699731c2c842401d803a3662285c01d0a1532be00e93b0995700749ed4ca3803a379a650c01d26d9327e00e9046993300746ee4055803a01521d6c01d0759324e00e8ffe821f00740874c91803a4bea647c01d21550b5600e82d4991700748374c89803a355a4c5c01d13150a4600e8290871700741c5435f803a0d7a195c01d065503ce00e80f2990f00749af4c85803a55325fcc01d2b851f4600e87d08a0700742814b8d803a496250ac01d2ca504a600e812894170074ae2499b803a5bda4b2c01d23c5257e00e93f292ab0074a5a4951803a58324a6c01d2ce5250e00e966692830074b00493d803a53b20f8c01d03e124ee00e8bf89273007450a4917803a))) (q (ReplayFast.packedGroup 6 0x26ae39c8c7292d725ac4d59511134d16462c8858703ea174408b81a7166648060ba8b490bea48025a4cddb0c192cce38685910ba2045c2c381f5034e494c837872300524e9c5a4873916662cdc2ba9084a0df045c2c381f5034e41bc0d653a78b2207d408b93432b914806349817521961832837c15d2bee414c2af85be96932d1c58ec58703ea046490081a7080a494c1f894a72b7d174638687271146374c5b0459196b216449f7870d2b3e1ce458e93a70ba12c762c893ef0e1a567c04d872300521f4ea83906f099a334a2e8c723163a00a42668b428b234fbc386959f01361c94451870127e62cec5a484dd0b222cb49fd8b510ba21f4ca838ad68b23501439c8590a80b541c8f653f38e1a567c39c93f3274e2d1a9f9d5072b914fbeacf809b27d943368bf90cca6d3138c9b49376a7db4fac5b050ad87d642b29f5c70d2a5d4f7e8ef8ac695eb541c57a4115ad7e0fac08a8f30a7bb29a4add95da94d329a450b82b12bf54f6eaed835515f12526530867d14d10f6e34983db219523464a491d111a14e4e1c180d30d361a641adc35b226108ee31b823a9423287c50e8a1106921b02837cb4325ae41ba703ce0707ba245a4ebc9d727254f663238f10a7a719ec4c653b587ba24aa9d8c6410051331e0b98cc719214ebe80c968723a94eae1228ebc97872f0c2b88c08a427541c909506f8e7241bc9d3c67b0d814e6e33d9084966719d433c8b3295ab093c56a49a5a4ca2d6c75289a4a7274b548424ad386922b4a22cc6870aea0f1422c4a9f8cf22a7a904c571033131ce33d96f085b30ac4639413585b204d2394c7230e51098e2a282629b6703546d942e78e120b9a263c6e3098d016e250805aa2cf034c8b3520781a6481a45fc0cb117d465631b94cc86c318dc1b0405f8bbe017a8b9c581241138ce1498e32a07715fc8b94ddb8bae40ea19bc7011bb5086619b8218a26f0bf48ca44e589ca44da9c8c33b2d990e2e38d838a8fdf1c0c3f75383893a5cda2fec6850bf90bc62bc82f08d8315bc360490980b2242215dc0cf057520d61408834821300fc08444c78e7a131a45dc57f11754dbe0689780813f06dc04f405b836e016a8b3c49f22cd481e0db96ba9e870b24903453f9e86151429f89d2931f0d441a4898ea6db0d441a48994a6cf3cbc1a48ad492f70d444bd49a386a2268a4d0c3511341279e4ed923713cd2b761a6834915b94d7e1a8899e933b0d341a8899ca6a70d341a889aea6a30d341a889a8a6730d1c5794f2f868e2bfa667c6f5199d3b6e38d86fb267224aa769ced30d8a3cba75cceb908d602ec9178edaa693475c0cc8ab2a46b0f9c91a4ac1954615e44c44aad958215bc556533b96862ab460f8fd315f54c169828b9b0a762e3a99cc4190c614cc62748c84a62b30242b989daa60f305c2bb89fca60b15042a38c02a5fb0b7ca3e85eaa5f731642b78c22a5ef305c2b78c4ca5eb2a9c2b78abca1ff308c7528a049cdb522c87f857917ad0f9e1f383d51cd94ba63dc9392a5b704748424ab58e021d8c84288710dca1c2c38685e715691416282850d09ca043a4b4c34906a225a296cc3511401264e1a4835113254b5ea838adea5ab541c56c52d393ca15e45e552d186c2532ca6652c798462bfc9ba8b46822b0454272860ca15b048cb5a821f21594b161a992bfa9f209ca95dc163252a5ed214fd37515f508eea668361053e087411d52af97ea15e450352a789d2166ca1f50c78eba301e10090c693e3301c2b7857713e1301e603857313b12f165e289db0aea272a5e2c5770af22f0a4e6c9cd1789302e100816493eb27d44ee8573181527d62b7857713e94a5e385870d156930f65e7867918794a560b280ed02c52f165e2857913b93e963dc8fa4a5070f9c027850c9f4b141c7d2810ea4eb47546c3837881433bb47788e35014236227b2cf650a8a552a937c17d24de159c37e95eca4df05f42b441ef83de16fa0bcd5ed2455050616c84ed028205e407f4b4f83fa0ae4bc94a3b947625d256dc34d15b528ee0428a3a95ef2bdc2ba8aea95b30d3456c49d7969e15bc59e49c7938e275a522d43314892fa633d8be89dcb1bec16682cf1c532374905415192ca042c83c844f02a238a24ebcee513ad49961a683511349497e39c955d0a8a316292ccc1d0a8a314a918c9ff1d4a307255fc351069a269a554cabf0a8a2aa290dc17f2a45484e9ba8b0ca41f41145634f3980963ce28fcc4e92462158c8da94170a6547c699281cf23df48bc17051ed86922b5a866d0cd0c19479655185751561478eb92857515462cdc1aa8af2954b2f9c2ba8c1695332a6454d857515492a662b8856f153147765ac856f168d476681a839f03ae14d28e5cac50a8a2ac28e3c06512560b828e1c1d703a614ca539c34d069229ca880d1010ae615e454d51c1a34227842ba89d0a34315dc2bc8bc8a33350ac2bb85751339411e8238aa50ae626024e3c5770aea271a8b7c75b07f945b610e894296b71a1433d8b5aa2d7013c01851658cf631aa88bc67b29091df6a6b877ca20f1bb42f3510192fe15c44c150ffa91627ca87ac3cb166d43a6342867b1821301639c8a04946b28d454c8579130128d62bb857512fd25be51a857712dd0d8638d8360965f2cbc2bc89a493df5be44f78c04a1c7077484b50d18cf62a4a860c11f0b064e4c8bf84e6a16f) (q (ReplayFast.packedGroup 6 0x228c3fd87390cf64dd44c8819894271384273872302a127be27384e10e1a12b40c987392a0e473c4f7905d265527bea8391cf05ea1c3439c834d181e4e6c2b989e093af4c3468044e7895a13840c987390e1a139c4eb91cf116a4d549cd870d0e4e228c3fd93751321275e33d819309c22cfc25684e70e1a1c9c45187fb0e72275c96792d50d824dd458249d7832613847f384ad1f6e139ea8391cf0cf64d5439c92cf069a27bc0cc44ad89c2064c9aa84ad09ce19ec45a87390e1a42144d2cb470aee26ba273c4ad09c226940c9935513ae0b2c3868727114622a443d84e714231c6c2e98eab0dfe13ac30649d7895a064c270870d26aa16648f093a68fa705fc5a4860d0bea432a256c19313461c8c27089a502a219ec0c9950726aa1ce43868a110e4e228c3f189d70fa61b0456b84ad16a91f4e0c984e126aa1c8c4d2950702a21ce4386867b14221c9c454887b15be2b6c50995110fa64fec5b249d796864d9c56a8d5e934b064c27089d726aa1ce4386872711464b3c4d28b3c93af064c4d1819309c24d5439c870d259e2d6c4eb49c3a36647ba469d1691a76495a2d8c63725a113860c984e11346234c2d88bed0e721c3463949a38b36558a469c4e103261d64aad85c18af6166c8fc857b2352166ca0b85c10a6650440a78cf28b6342dc8e044e5a6ae305a270c1930e72234c27284e10b623d2c4e081988b6316c42a494bd033215b481945b1823e40cc2b68199177a48145bd44e18e1a0d344d185490a8a1a8c9af84e1023e599490283c328be4992272c8d303261c34a838fe715b6139439388a30ff616c457a89c315cd2bd69ba8af48b631c3439388a30ff616c4573d37515cd1396a8388d303263f9c56d870d09c92b6e9b3854514270d348f645b18e7219e490444e58e721c9c27288a30a8a56742d848d383261ce438688d326a63f8c4e094a123ad234e46981930e723f9c1a6917e93871ce433c85750331234e39c870d0cf6234ca37935323ad234e33d81930e721c347f387251146234c8eb85b1165615c459d48d38e1a541c39c81931fce19ec9f68a110e4a22a443d872315a6234c96b951115b608ec2628cd291a700a411d864115b608a49cf8ea68b631c0444186c10aea2cb2272c73916762cac33c85712109064e27288d31386064c2c285b1022a2794599930493cb07d408b91bd034e494c83796d48b631394469870d0e4e228c39c85b1069a284c29d8ad127a62792568c7390cee517c27b90849427186c60b870d0c3643a494345b189ca234c4e181930e1a1c9c45187e303ea045c8de8ad10106319c3c845918b32319a0c9c70d0e4e22b440988a30ff61f8c39c8591022a0d3433d937514860664aed82ad212e0d4c2d88a130a7e26440c992be9427541c57a853b16011646386859127ce29122c8c70d023e0bb4798947b0b21270e33d84e51fa628744e190c1069a2e4a4e1c8d30e1a139439388a30e722ef4509861b143a270c57b92cf138d270e4378739131a270a50ec1f50b0e045c69191bc94272ef450949c38a7628744e14d63982e14ec61b4a1d9c3a2792509c70d250e186c52248d389ca483c5098d63143a41142bb87470b521c3439388ad102622a41ba88a30fc6281c158920d270246044699392a08b284c50e8d630c361c342728727115a204c45187e31e5f278461387430e8e4e04158819304ed28766b18a1d241e1d647974fb78e1a1c9c45187fb258d3cbe2b68daa9ac7139439c867b24f12bdea628d62943b284c38684e51e5e319c7db8af70c3628727dbc7390e1a358a797d20f0b32284c30d8f2f0e1a54bc4e34f2fa41e1c3427285990e723eda57bc5772a5e27f250ec70d2a5e305a509d20f03ea161c08b81a71426480490781f526924fac8224a1389ca1c3439388a30ff6483c0fa81170b0e069c0b388df24a6186c45688130e721c8c57b906f00522fb479792790e8e284c50e82b323c60e0a797d20f15ee07d408b91bd043e024c05791d32ace475257bc4e50e1a1c9c45187fb241e07d408b8587034e059c46f861b26823cbca978af69e5f1394386872711461fec90781f5022e161c0d3816711be4d049f9861b0e723cbc9f79084a7e719dc33c8aeaa7df2b6411293389e5f1c3439c94631e5e42129a0d341241d4d2608b9342a41f186c907934920ba1c3439388a30e0227844d58c0ea6934fbc907cfd30e46483c3498e1b02a300a41f08d4b1dca190410f8150a41f541c9f5920ea67752848424fd38c361ce47e9917f8cf656640cc4fd3869a1392663c93d198e00c27dbcbbd1ac70d348424d23834e57dcab74c2b86aa202a4e9cfb723a926d639189d30a8226d25c9c739238206625c5cbff0a822e2a59fc1f515a12cce34993fb07c2414c7bf96852082111a1adc0d306b52bbe6918d290caa342250eca1d0aea4d0c7e98aee943b4d0c99d496b8aea2fd2492c0cf00d517466b188e08b2316446158549172516462a08baa89cb1c342c884e50ba2430439c8727114619ec4d78925168d139e4b5867b0e72139c492c3511d49139e5a18b3f2a222872272cb330b221ce438685d109ca478499544e5823e139433d873922fe4d22272d46f07d613942738924a2ff22d41658fb10afa05fc8bf860c9667164459991e127df1c349d3c739265719ec639d35321092cce2e88509823e0f94284932b09cd) (ReplayFast.packedGroup 6 0x454823950702a22ab410d87e5114a1cac08c872684370ba42b78a83043629e2174ca81043629da116c027012e08ac11691cb26aa047c1768ab2845b186c3a1952d25e90466545870927f62aa204bc027012e08ac2b68a9922020464866422b8c3608ac01391ca8457064c39c867b27f1064e0138193053d025e01380971532567c88040978e72009c04b822b27f2472c013822b0e72025c08f92db24060f0c9ef422b8456009c30d822c853f0d344bd422d845a0d3c4c1897f130a098c4c0422d950629fc5428263150108ae0c98027022e025c39c93f923963f9c20283c31569064e013950714e50626a2a8aa6812f19dc33c8a9c804f064c0c480270456025c38687271146045439f87430e8e43fa04bc70d004e0a7c39388ad102606241158747012e064c39181f5022e05449a193dc8457009c04b818903261c34115872711461fec116861b178908b62b681f5022e08b469e81a6845b07d4116934315da15d457c422b966215e42ba89a92b3e2d02013c1930e1a0a7c39388ad1026009c115935127ba0af4a47870d0e4e22b440988a906ea229438087631fae3df44ad895d2702460415895db09460d4c1ac96ab23aa20247de86a704e708a46524027804e166404b40278e1a0a7c39388ad1026228c3f188a503261c041749351004e2fb43b1873b17e22c5c5028c7d010a0ac413994fb0705009e04b8759004e0622174c09713462872116d2cd1639025e0c48193045a025c736811504cf4c542b7857713e5025e0c9822d26a206243868097053e1c9c45188ad0ff6204c08a82e9095a06641d98267160d0ece3868727115a204c1d98545140a077484b9597142d0ba616582e91f610ece4ed90e3148d0ba634987d2812f064c11693510e1a025c39388a3115a1fec40983b305d212b63868727115a204c39d8995160e077484b8a1687671c340c980970e4e22b440988a30f6e08b416584ad297a3ec40b386870766272a256c70d0326025c39388ad1026228c3f1822d26a212b44f98a5917ae576c1568085258912b6165870d0e4e22b440988a30f6e3ec45028167076707748a490971475025e116819313522cc404283b316a64d440c4870d0e4e42144518845095a2d042a2845909922c945b3821f0c82025c64b44ad823e51a42718e05012e0f748d58c96845b064c39181890e1a045ca838add045608b439388ad102612b40a88a692bb60d5458385b3212d12b62b690cd0fdd08b65a9856f0ae22d048568b308457064ca838add03121c8c386822b0e4e22b4409822d02a24f72116c70d0e4e22b440988a30ff6541c11682e98332420c133c35504ce0cba116d50727e108ae0c9950715ba0624391870d200642141d9868102a22d9a0c4c193031208b49a8822b13f612b4174426784ce0e0a256c5770c363042174c2e91c3e0662115c193045a0624386829f0e4e228c43784ad0d0a14342b6822b132215dc273450d832608b446644ada6a21c3439388ad1026228c3f1886f05d21a642b6822b095a576c1569500895b25d42bb8a468457047c115850c85d316445de422d83121c3414f8727115a204c45187fb032607d42c38117237a069c0b388df045a2c3c5308ffd13a508b614f870d0e4e228c3fd8117031207d42c381a702ce237c8de80830fc6064ca8388ce83131c3414f8727115a204c0c9822d031227ec62481dd212e29820c4d3510e1a1c9c456881311421fcc45187fb095a1a1446689ef058e0d5446f832f2c2a0e141748ff9031203ac0b595db0f6251243e749ef932a15cc58348cda6a21a663868698895b4d443868727114621bc3428da70e7e15b42569315131a15bc4f944ad9fc2138c97e422d8e1a0a7c39388ad1026228c3fd8193022e541c1a6822d161e38241aa88df065e4a041c1816704ce0764842856d034d08b60c9829f2a0e045c3868727115a204c45187fb095a163411688cd132215bc583835511be524c94049918e1a1c9c456881327b6291a466c29f069a1c3434c873d119908b63868727114621bc26388cd0e8608b46b048cfa5e6285a466c70d0e4e089c45144adaa0e0d343868727114621bc5de959f095a42143f7cbc30aea15bc5eb44ad8dd21cec2568aec8d371c9c45188a510de1fba34cc4c72109139e0c98a0489c305fc1a244ad95f2133c587435bac16228a14fcb6b03271c340c984ad0e4e22b4409835b053e4e040ec82f58b3616fa14fc193095a139c4f784e105ea0a7c34c870d0e4e228c39c8a07291e263234cc70d0e4e22b440988a30fc61ce41a68d791e5e06621adc29f032613844f782f509ce12b41ad88b513210d6e17a870d0e4e22b440988a30e720b2c4f889f50cea26341588f730d321a6c1a686c1070e0e0c46688cf06b527d638687390cf627d24f8c70d0e4e22a41ba8739069a35e44fa819912c228444f8429f8326268c270819313de0bd4273870d095a1c9c45187fb0e72284c14f867515a9284ea838fb6853f541c33d829e93df12b42738c6715ae1c34393834d13de228c5098ad12a5d27d64fa888d21092b5e0c989a3032612b438687271146139ca838fe718ce1fec39c8fb715ab0d343609212853f1c3439388a30ff61ce496b829f0d824dd45844a138e7226344fe49ef89c2064c3868727114621bc9aa84e489cf12b4270819309ce0bd44f78a13116a473c4c8c70d0e4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e418f875b0d860e647a88fd913221bdc7f7804f00260e8c1ce81fd028e08844e5937f209a00bc21082f7146605bc4328129093612d41338289048a34241328cdc85130c0c7548ebf1d82377c7618ec72cde0a0c28a81c11211099e24882671cfa39fc6eb8e8108de14545b9416f8c7e18e4144831d269a1a44975849b02de09146908d291a3e126466e416f8c4a033c75f8ec102de3b2a312cd151a2e346c66d849988f217fc5e0431d863a0914577431d9d520c74765428999e21b0c144934d0d224baca68849b04ce39f467f8d7d1bae39d474180cf0b5611e403d8e8703821d9a144c65504cf35fc0c8c2651ced004e7ec86f71fde013c18f875b1ea2264431f863905461b3c3d9906b071a08844e5937f028e40fc8ea802f234e10846b682f704ce004c0c884990966372414482e51bde35a46fa8dc51be21da40618cea893312446ae8b7880270bdc24d8e891afe37646808e8d2376030c28a81bf00250e6605a863f0c720c7c3ad8f511fb2264437b8fef009e260c11089cb26fe051c017842107321264aea8a3289330c7c948439985460e3417b91d51c16099a034c0cd048a0ad485e806885133bd46c48eeb1a3a3ba406185ff0c49099e548819714e90646141828b05123ada05ac191063e02d47bb8b84816b064405a82bb04ce25d47bb910312f602bc0588c7b0d7a12b2133c19112ea193c32685d3261a02d415d8267063e01147bb807524f6440c33c821d0be617d43f780af01621f4c3a6871309321af467987cf020218c463e87071da626e438087251146229442289e71eae0e64aae49b998420f145f74975863e1df20c8c8b903212336a4491d68e2704844dc8b9517622a4c5d983510e2642120c8c0b503220aec466419183220c7c3278975130607b44f289efac0605824f2c1910c9e19342fa821f043a02d43e789d385ee2ed20c8c0b506fa1c8c0c849cbaa860fe24d1c31f09cd2656bda88068f9f0b7408687ce9323405c80c839c930b3cb421b8d4492f70c7c39187f39eee09265c28248816b02d43f9831f0e463ddc8818b85261a02bc8e98b811801228618f92bb1ce51fce05a88a111720c7c3f948a192f602d4391898504022e040f688a10c9a17d410f821d063e1c044a1811d005a1c940a288a302c20b743e782f7176242a24c2c31f12f6260e95d87b3073525ee45080b50e4625d67bd864c92b7124c2d9c5b31e31252638e8ca0927f080412448cf84022e04466c31f1e21228645088b98af64b2a450c31f016a5a5c3f9c72304911fbeb2b82c90e3a052418647d3815e02b406f837b1ce51f3e30987b7a32e3e5c44d47b382c640d49f447b1942a0ec410e83f88efb1d5c33cd27b2591056e170913702b519de3ab838d1ea24aea003c037006a001a32ace7525c63a022e0cd0f1a8e19546a045b3a71a2ee22c8c0cb03c9143637c86f50ef9139e69384371df912b67a286c51dc50ba628c8f06853f349c2188f048437043c17040b584360ba45dd82e9016a164461440b5863e08045c280b705d212b427382a3016a4c0c6148a09188a0a7c080850c89cf30a427385918a723112286c4dd09fa21243f3867517ee0d4471344e7985228242bb84e721ae31c2273c4dd188912b664082e9863e2e147a98f7705d1086e10d8bbb18be1334640421b863e1d5c7ec8f630dee1adc170821b095a53647898d29174a10e42198eff2aca3c1a256c31f0eae3f6437b82e11ec61adc2568675099a4e3466684e705461b1c854889089cf42041d1904d1f5e356a256c31f0eae3f6437b82e104363d8c7c18bb9063e12b494885f50c9112b62a1853d17fd10161dc856a8767471449f937c845b02f4836419196d6064411642ed852a1aea0c8c19118fe0bb418f8fd90dee40147ed8201170a02dc174829300ee1ecca5585bf0aaa075c99742ed98b2186c7ed8c230a6e30fa0c8cc7f063e1d5c7ed83252a4e3d443218191170a02dc174829300ee0afa0c8c31f0eae1ccc37b82e11ea24e7c7488fdb0c360bb40c88a0485db0c7c3ab87330dee0b847a8839f1dde051c6f982e515950646133939f1d220bb408086b718fa064427e84dd187d064679988490fb6212c6648ccb05460e348358e5b2576363c03381910496252445c42ed9556291c1148c18845b2dac1168c7f0c360c7c3ab8fdb1fb2401437b82e104360ba415dc2bb172a2e2429b8ba085d30c7c10092bb016d0aee15d93e10a7230b215dcbfd181108b61168c7e853f33cc8f8906b1add08b618f8f830eae0c7c7b18fd90dee0b8432485f504364a445da421b82a64b220fcc5ed043a32820a8c71f027e383208cc1f9100104562719369076215a204bd25d190e282a013c097004e2b2a04bc0270c36045404b8150822b009c30d8739012e045414f867b0575045608c8115012e009c39c93fb29660a7c9cd41198436009c1168119012e186c39c829f0575086e013822d0232025c10d81150e721c0414f90852ada52cc54491950d2a539204bc0971346086a15dd3f91562151c54b422d812e086caad8759239e1702115c4a10575086e10d861b004e054410d8739004e0a7c33d92da8437045404b81938b0e279208cc675153d045601380970232186c08a89a302a32ac42bb8988822b009c56381190b9a1d0c08a4119804e064ca098ac6822b04747ae4097845a08ac04b80270e46) (q (ReplayFast.packedGroup 6 0x1b0c1be82b505ee25f40b0852500360a240038068851324fc6718d431a6633e48868ce88037006c14442b58eb61b74347823103fa0254344874f0d860df40a382f7282e1f8411882f7282e25f46b685c1019e4a444c182b48b8324fcaea85c114d926563ad83a3073a004c48f8cf3021a051c4ca841b0972105c36d860d0c9526562d18532930b1c7c186820b194603cc99091972bd64dea4c1c97d0036091421a8d1e8fe311c487542b5803609f415a87f1087610d46778d3509424c5a4bec97d087610d468a497dad8234622fec0850bf925ee0908729175226f45be87031aa125d61a880852b7125b621b8f1a929b014c4e54949911e44ec3f9493f886a343468a826519c124265188a2d144e28bc4b490e4919f176c45b48cb843a174c45bceab0b4200c244fd223264647d2397c64b09261ca439747f3930a10d421d8d368fdf1fbc26184cd14791fbe52d84c5146d1f3e3948a308027004c08b831f0f9e004cb2b82e11eee0b3c0f9839b2f6a057a3e7c0130f670c7c0f98b388e5f2edc5be84c917451b4e01483f28027186c00946798e9e1d6c36b46018d5243dc66b8c0c850f3c94143889e890315e424044998e522eea241d37f18190c967c6928f23e9097e1928d0084b7096c12f80af017202f44a64429a0d6413a1ccccf3053e08c210dc92b04350c6e2738230803710ec21a8d028027006c3128012857f0c7c33c40138036004c4ba831f0fe5004e00d89750c9e004c00d831f0cf20114881821d0e9a1d744a18e71005a236a0f6cf0108523bea0adc231220a57a424195a8816b3034b1a864a803702d40ad8601021a046c0098689003607f40f68503057d006e05a815b0c02043408d831f0eb6004c34483a3073e0ae400d82bf0d561aa4211839906361ec4281891f220a124c1b682308733247c946431ba2a245542f18220857f1da49bf88671692578200dc0b50eb60c7c0ad860105ba043400992270e5e0c6c1cc8499057e006a24cc6890dad056e00980b50da60c7c3ad868902b607f40f68499009e0434232839d0f66192c2f685030cd6458c46347b38d121aa49a64465863e1a243678769041a4dfc46584651285056e18f875b0d12056c1d1839f009e04343678769041a4a349bf8943123e119623291f48da718fc18f875b0d121b4c0fe81ed0e661bcc281866b2de64a349a646d38c7e1d6c34486d302b61b3c027810d0cef4dfc3b4432588623a3205ac677064a02d2181c3af0c190afe181928e816b02d43f78013063e33cc027810d10ce19dc3d9821d220a1ec48aa82550f9e0afa450c12112da28a451387051aa11fbe18f8fed11411ece05a8013063e5bcc8ea9247257500ce019866a857f1a2c88282bf0f6202c46a44677863e19da389cf8d0c1e47d233bc6770c9a1c4c2f985ed043e087405a82cb0026250c3d982550fde07f40f680bf0d66119433447ef816a1c4c10e821f0bda19dc32687cf93060b2c4a44677802602d438985ed0be618d43e782550eae17d410f821d128619dc0fe81ed0e6602fc37a8465191e0f0233bc8b70cee1b4a3e7d1d52c6a0d9c01947138c9e3d8c324429b8eae37fa124c29b04b102d612480b5064b0c944674249863e02d4192824902c646d494a80b5064a004c835928d0e2617543458b490f9d1c4e9468165009e4a544c191091396088401785e30e261fbcaf380330ed11fbe7d58b810fda391473747cfa5f245523b4c8670cd51c4e38e94988cab124c11840b5863e19543b4864f0bea087c10e80130c9a1c4c0f68201128612645c082dd0f9e1ecc7af95d501691ece8aa9635077b0ef430347698caa1c4c00983210eae0e740e490050e661bd437b86f30e2a08b41bd8f79225a0a642f9866a8e27004c070928d0e26193c0708f630c921c4e8bb96348da70c843ab83a28cab004c18f8655074639cc3ab864f0c9a228410e836b00aa09648aa4655863e004c94686550c9e19348aa821d00aa260a32ac31f0cee22da05ac2f71465004e05a80130c4b0c7c3ad8678802702d40098601863e1d6c0ad81ed0931056e18f815b073d004e18f80130c0207f40f691b1127d180616e810d009e004c18f80b50eb65a941cf905f02c6260c3008f1117021894aec84bb0b7d189682f8b810eb65bbc9654601860a0c0415b82b90c021abc8c246018c56017c3db4303a92e187c8cb4013863e02d43ad867900250a261818d0680270c7c05a875b05120e8c0f680130933401c4f7401380260c7c1448b85170202d43ad839d009e1264aea816f252228ca24cc20b2a1e18cc1104289863e02d43ad8289200e33cc17082cf132a0e7c0f689ee85130a2405a804f02de0adc8e986cf00260c7c3ad8499028e0e7c4c183050c023e3419484b70b7e2e045da85c11e1e3bec78490711cb5180605a8499063e051c4c1875b073e0c14086801305ba180436784f50df218c4491864a89eb013c7c786ff1926175c1104499816a0a243008013063e12640908201071a2e0427a83071c162a544be8a8f151a43441a893ca8c2b030c0658d74851302d4027816f0da6004c14491e689330c7c0b14399af6a36b2181c4371d410a2618f857b04cf2e04948416f8bea272a094c0c52071004e00980b50c7e18e418f81291fde469430a802308420ecc5da4129816a004c31f8639009e08844e5802f0842274a009c0b50c7e) (ReplayFast.packedGroup 6 0x2b8c1638a88936f0f2ca0084ce82f305dc0bc86609363161c66349a39c421c9a4cad1d324e926162bc80852751260e91191230cd125f676893e887e30fc49da497b8bb646fc945866e92db327c2b240a19b9237b471a80eb0141256e1e9868d271525261a4834d15c124fe0bb858109df13bc2348568921302f4a0648cb89d6514a301c5cb0c0648fc2f448af8f9e15bca6c92fa91431bd437983c08d93178420bc6c9082d201e5868b5906aa2b123f7d33915a51f4eb6c96d718951f3e61393e5184508f611e8435085e3ca23bec6850ef91ece342868716ed1b0623483c088170edc2058d488cf319e43608c148efb1a1c5df47718b3646ba397c199158d1b9e4cc808515e51b3e346917d049219a2360c3c507922f9233cc3c707922f1a32ac74d0e6518961a6935e8b8315942b5874f28a25f922d9c351069a26b22d0c73b163114d63dc92348a5b25b469544bd859624ac36484bc89eb1c0c7df44bd8df6105c495449986a249ca232d03b0061118612c803288973b541cd441b86922c5a20bc46122f90e66206844a871b1c0c3828c12865b1a5c632431d9732159218dc35113b10bb639d8b10859b1a04342868717c50afe1b49396857319cc0198c6685131a043428c6c803752cc39340138036004c3ae82be80270c7c00d801305120ade03a838885130a24312801a8513006c00982890efa186c022927b220608743e98943059600b42d0864d201a3c42144c01b002601143be82211dee01e4327861b059a02c44e582890932107c806823c80371ecc00d42b588be024a034d123111d006e00d831f170a006c034838d0eba38c2034c0b70037004c7ed80130036044c00d8069002502561a48351132d006e00d916f012908b618e92ee812b025430d801b063e0ad491182b719e60b841168491009640ec49542b7863e013c91182b7075e45b486942b7863e12440998428856b025418f801308320adc67982e1059e08b415a42b78026025415b861b063e013c16e88cb21a6013c32791092b261fcc3e742b7812a006c18f82b719e60b8483582cf045a12441db82b58c1a193c15a42b78036025415b922320d612441d794a5083d0ade00982dd01e7013c38d80f30513194c9984095803645bc04a415b8bea192a079c2dd105e043427a4095812a0c7c32680f300a6013c10f8cf30ca903ce04a864d063e03cc00d82e1059e2d24326831f073103ce04a864d003603cc0868b4881e7186c04a864d1dee0fe42498498812b006c8b780130e360c7c07982e1009e025410e821104161dc2079c01b059e0b2c316864f2076183204ac2dd01e60434642401b8036004c0898013003601a616496812cae54d41c4810d041600c200dc0131fb601a4151801b063e186c0ad864d2746025467982e1251a0b3c1449223045a0adc8aa94a505da0c6c32684e6856f0c7c67982e1045a193415a4289a51a4e8c32682a3056e087ca5282b90f6245541768289063722849ca8bad25da2a4a15cd4a50c9a44142498f6d0b650256034815b0036193430d831f009e0ae491194a5012a3db44a491f50b650ae6027864d021a0adca528f6d05721ec48fa82890b650ae615b864d220a256a15bc3f30e5d056e034801b063e004c38d815b05c2405c37d82b70c5218b414a84b902c25ebc0b242b7863e0b84009906b202e193c2fa821f1db6183c8bb80ad03fa46cc1d98d6f136226dc26489ba82b7004c0ad85d3009e0b7410e88b682b7186c03482a30036193c4bd83f313450256a52815a80d3186c00d831f012a33cc034864d273e564c3f789c1024228a45188a2b0a8a2422144c64d053d01a6009831f012a0b8400d861b19e60a2410f892b083201a40b783b30a590a2632783f30635025600d861b012a0c7c08d864d273e564c4a48a32812b186c00d831f0026043408d82dd190e321445b882f0416193cac989490f9d01a620c862c8037004c7ed875b063e004c00d80690e3e0cb41c6967080d30c7c009861b00d20254144841b082e0adc67982e1059e08b4306864b06350ade08d810d2c0a3e5c10e820d0c96475415ac7f304610a26034875b063e02541cf80130b46504417086fd0dee14aa04ac0690176006c009831f248a33cc04a841b096212e420b810d0c1a192c33c91b6812b004c03485a3063e006c034861b012a40641c682a3097a1b3c357888f11420a247a08f1485132e7c9768a8e812b0c7c00d801300d202ec9228cf3056e013c1659019071a186c151875b096612d408687b1012a0a24997855908ce36ac32584931e2a3d044db8ba117062e745ba8351010a3d1c373428985723ebc232823e812b1c6c643863080d3006c15c82b7063e02fc81a8069207e33cc4034069863e40fc034801b056e0ae405f8013125e075c0e780952e05056e77b841e812b13a41db80951f465a62034c01b056e0ae405f861b063e004c81f81d7039e5c0c18f80130eb60adc15c80bf09d201a402787070de624bc08687b102b64fc41d98b7b1c2a2eec5d286c1171d056e9468689244e19ac367849302b508b602988ae812b505c606922280d340d48ec88c90a69006e3ad831f00260e7400d96572d020b2409f836b1309006e3ad831f0746186c1ce81c9132a0dec15086dd0d1e0fcc18f89950eb60e8c1ce81fd002608b40e4837b05421b7434782310532025414e827923e2))) (q (ReplayFast.packedGroup 6 0x5cc08581a6873f40dc1cf440b881e102a24cd0c524c6095c018449588c655aa23ac58d08c61b54b5e817724de24da143c4991279066634284f4811311d424a81990b0a1624391802705960af42ed868d0afe118c36a81c50eca46fc93786b320ea5a1c12b875f24563e1c05f921524a6410444280890c36266c64f92b70c0e4c1414345898bce24b42c445e788ea009c2c285db092a066436a81c5242a1a54126811d0e4e228c45487fb06ea1a6439e832f1436179c58c473d8ff622d45b689af15c626e44438335134a059cb5c4699959a2a2450785e78cfa53722c4c475092a1c9c454837511461fec4378199004e16142ed81c5049a1b5434a88b50e7a1624ac785e711760cbc4cc85770d3122ee5b689ad1449179e56691811511161624a8723033211d401385850ebe1d922c2c475092a52cc0cc80270b0a1c9c451886f0d1a2b449a9873d0b9248442f3449588ea009c0cc846321ee125445d819908ea009c7dd83c3245a52cc39388a310de17949a98a9520ba1a1434d449588ea009c0cc846321ee52cc39388a310de12549d28abe892b118c2f2872321ee192c24a8727115a204c451886f0d0a263c4d189ff14ce438c62949a3a42224c24c7c685274a131c59189a725ce2d4210ac2151f75126612b895488eb11d449693e7093124b637286e30e1a2b144c48b550d0a15cc27a44998c3624b44c7819908ea24b43a38b670e8a12649089030925b11d439e84c7210a41744f08ddd181d1cf639e8743134522ee2c287608b13162427184631176461c1e1802b13e6179a23ad0c70333179423a8199139224b44ce8685146927262f28bbd28d62d044fa492d8c3617944968475098e2b044e44a999532004a560c013059a2a663ad8a98925b11d4496861b158124b63a2944912592b06a59847503322f74342935b179128d6a3589f488eb066423a868328d612069a989f488eb066423a861b0d0612043728727114621bc2f583cb184e1324607498f86a22812240c68319ee4de438691ca88eb11d44c784c71ac21c1c67b87270b9a228c2408a04931f0664a358b3128264b3c5aa44838d5e104ca1144758eb61a249a289190ada1a0c0cc944913ea11d424c8b1c88eb263c18d8c0d04070c7cb794199898e11d40cc82cd0c3627220ccc20308ea267426380270d0a2a8c4e88199234251245f594690905080e30d8203059a11d426389c9954627448e0870d06a24212496c3511391080e77b8ac1002611d47098b4113ea15b451a966b1b3e4a0c101937f12592d061a889d0946b28d49678bc4958319cc2e2447591722d04341935313ea4abc560870d08e92d0645c80270d1236a445c91c126a62d025b9c2a3164924b6577859d12592d9e1a889e096b70d444ed4b5586a226225a9c3cb2c1519be228824d0cdd2b4e1e584fe901f1c04406880f15a6220a5a1c08525e511d623a928496831a0c4fa45798af227d234dc7010d361b9437190ec878f0f1c5c34b398d162ce2584c7591611279631d89e4967f18dc8174b3d81a64c4259dc3a927052ce605e8c5a85ab03bc8c642d385a60b52598cc5904c6308a596c6830cfa2fd2595d5ed0b4d2c9618f8b8493eb131c4fa4b1d84c608943868ac496270f2c1e38b8e961f0a04ab441ff80ee07fa584c57b2dd12c1e2718a0a878b15d42a383c515f5136649d8fe88287050c26c4af595ea14ec8134b058b3a119c88c41158afa05fc08a4b018e7230fa57dc7011596228c39286e3297d2b2e4228aca95eb2bd433a867f17992be605e901495ef1d342b14af5a04e14ec61e4aefa156485c91483b11d7125ae4b58c26862334fc1884235846a00ca576c3e907ae24f2575c22918392b9e39d8a1a95c312ec8fa4adfae4620cc200975095bb1c6c4af4ad782721c8256ac16502c2071c0a24ad38dc64eb2568c4630daa5dfc2474acba0c6220a0d6c751035a07d43af4ab584a624b2559c7592e252ab68a386dc95531a1c4e84aa786920d444cc46998d321cec4fac9f521091a6634c8a7a953f1a1c57549c18ada4b2c4e04a998c7639aa54acc1d274a305a549c96519412a463048fc6877f1d341df4a8f82a6113227dc57709f52a3685c973895170d3c92a4a85821a45aa138c2af04e126b634089ac8cb319649ab4a8384aa02fa540c58102ea04421d1c11703e60c7c1d1933314f3012c16247f9868e1fe252dca5b162527be4f793f894ef509cb2749ef93de421253ac2ad284129a616d95d48e2718dc3894879ad4621e4a884a618df219a252dc3cb1bc5294610e8a02947b1a043438a3c9487290c52e8a510a6e292a501c9651c5127de1f2966493d727dc4ef853713d519de3298676935b0abc7b94997940615cc62b434b932e26b41a58ae094b34ffc9204a3bab362eea473d5250ec519e633c88e6946f1c0c8764a318d8200c2517cbc7010a277a4cbc34f068e265a516c3dd021d28ae281866a8d83327c36049d38d0a274a20bc867082e00c2514d4072bca1592513c03108d2262a4e2c867138a00c250bcc3f0a76308a509cb8b0a76151c5cb49a18c4a0d3429d89a093f72d3429d8b4693eb1b9427a49f38b921b3a4f8c4bb1a91276682e91f6865f237c4ec832e93df1c243868aa893cf2c242b78afa93cb1aa42ed941a93b309340b38a5693a71a1c5f349cb8e064f524ddd2232232575c93f92509373) (q (ReplayFast.packedGroup 6 0x355a2abc7150c9114fe1918dca8a5b1c5453143bf97361c3c5d78bab176a2eec2e5953e85f327cc324422b8dfa3fba003c431000d038e5188b5d055e2882063c7270e122eba055c68f27fa0be436d84b5261211ac3548ac10d1e0be436d9309128e014c9fe84b508d61aa491087530156031c07184e326ee08745fc860d021e1c8429395f881c7031c055868f27fa0be436d9309096a11ac35686a9128e014c1fa92210ea61d344918bf90c1a159439093190a4602fc03b844c818f1a3c9fe8f3481571a3c9fe8f3505f248843a68753015600a436d868f27fa12d423586a92612251c2b083330e424cd402989550abe46ba055c2f90db61a3c9fe84b508d61aa491087532612251c2b083330e42143c2af8167266a014c4aa874d01561b0c213860d01ca4d64b5b817b01ea140c060943900ee038c0ec822b1a5e031a115d5b323d633940428aa30dce1fe459b40c7877e14b40638d9704ca3ad2063c0c7045514b66f08d131d9e371a115ccdf1ad607046e340c7818e368c676803b0455031e02c81c1025a371c3d28d0b0942031a1dfcd951d9a38047598f2300f609ec0e09744800f001c03542f985f215642af868f27fa0efca0e860c877f1a3c9fe928d05f21564365963508d614b43a842f9877e0be2260c53f13d50efe34793fd0df21754a6883bf0b810be626086d10d1e4ff425a846b1cd64d1497c86cb0aae251c029860d00562fe477282f90b6f2a14afc42f981da0b8417c832315ad130634793fd0dae1304296c75b228d130623585d5220a19ac02988ef2519124e3478ab2878f4a3436c43338dfe3e3c07d8a14847f032c038423181da42e464941f18e9613020d2c34d28c904462c4802680cb08340f880650d2219a49bf8d4b0c8217547b7406583e20934032937f009e012c118863b0c8a124c11f858122e651a40d5891902ce4eec1e38ad92e9e04440d2833329665b2a1e3c52d29660f1c56d85b702225b2c19a45b7a9661bbc3428f5c878f14b41e386ef0d0a4de2296c33717b631044a481a515e2296c57e43c7aac2228c08887fb06920cd2118c23100ca4dfc027804b22e508c61068259251a4f42088c1111635069639d833717b64a744a487490ffe0cd41638ace822304445889449162904463428a9e80cb07c4320823f220a08340328aed251a198c36d4065847e07c4320868f041a441446e83d7249a08c435581110e9a1b8453c88c300ca0692088c641220a044446e42318dae1d3408841f18b6e00a41068231249a08fc0f885b726fe013c02581ab034a1d3434483c723221b721e3c6a90c9508c611f81f10b6e08c43549010846316dc0148581078e08fc34481f10b6e4dfc0298045009e012ca349173251a3d7c9a681ab0c9643dc9dd856104621ecc83c8231201a14b453495b28f670b6c7a682f6878f16dc0148587078d1b4e28e8f9a83e307c4249c5870eb236ac1e3d37f03ea402a0b8c171051f06ac9bf423faa0e43520f8c1f10b6e1a441068f6f0cd235349bf41f1841a3dbc0f886ad051e1b6a0f8c20d1ede08fc3a685b700524dfc805875b1f9e1b6c35581f0847f16dc0c18bb12a0e21f434486d3220a08fc913856d1766011487b80131ffa3bdc36b932309261ecc09087ed0fa62c841a683c697671a2433286d69763083412c928d21aa1ab434486d88b6f2ec40098753041a5dc47fd825921aa1ab42db4bb1815e3fec94548e78cfa239a045c08b08e92b462bf868d15a112561f080288117160423184952d7a49bc37c808a9673455459c928a88fb1c0c343886f0fc6220c499847d04ed2eb62ed89989753147c2938f8e9747148c28e8f8e9743406c5cf42ffa60a57ca063c0c7254508d695c823505fd2e7e24e846f1e9112ae3d0881f0a3212acb969054973b30bc6f485111bc92e6605c8b988c3b37f430e4b99815a0b0a5a5c2ad055e2d2a5cbc33f052649d25cac0e105852e4e05691b297171a4c7aa4b7d8d161e322ebd007009e08742eb840894c718d43984a31855a0ac4531440b881628c2593c21f021a25942fc821d171228c24decb2716fa2e2c4de4aad88464a3c5564b8b855a35425c4c6372d0a190420597b723e92e1e95c950f067d175e37c85d702871c7c490814300612e1634985d515a12c76345957a9133410444c8b1c970709347ac478d8baa00ca331cf610cc61e34ad348af8d2a2ddc4574b7b88ea04f25bccc4129a60b442ea930096ef175436a4b558c86145a5a0c681258253ba560c20b05fd1ac638e89370c761ac2511cac11446504c5354a2394460d3c4bb4b318d6e35647734b23a0fa0c1a58ed6c302c92c4e34485030dad2b0652e857312ed2a56610856f18ad28d652e856f149528ae38e8c0d1ebe597a4f9c71913e31d4c39943c79f2613d42e583c693c3317c2b78c2893932fdc1e58c2893732c4ca9043c78bca2f041e583c6934f1a348f98463110d2696af18a5e93470b4404b499994fa498a4c7c689145524de05e82a1083a18c2300c5db0c0124b62c480270d1a02242f2866926fe1a9411048bb808e0fe2334c58d011a4f8a1f1c58d011a0f8a045c68d1f0e19a48be808b195d221e4f8866888eb125437c84748ecb1d6c913858d07451cf63ae83a28d33102c36045898bca02242c485e7822e0c7c0f983a3234a1d348054589811217942c2c117063e07cc67391a48217) (ReplayFast.packedGroup 6 0x114a44bc0af1b491ffe2368479266a0ec474543bd8ece030426884d708da11c43618e95077a3a3a32cc1b70cb10f3e74b83cf1cf6038472381b701be1964680456f8ece1ffa1f7c77522650f3e03d805d0ece0a043628db3167a20f4723877901ba0fba012c0cd1d1a0174749876701b6036473d8e470ade3a3c04080251d2e0a043628b3c804b3a3c1d580d91c8e036c73d80d71a02017474987670d2a009444b8e8a804b00e45cf846f107a20ec012881b105a09ec1e748979d1e020406c8e47036e036c73d80d71a0201743b38ad71cee09ec7ce889716792b5e0268a49a6fe17d474a48978bf61b0cbbf456f81b2391c0db80db1cf601742508767018215bc3ba877f0ef2207c42192a3112e13446d98e77074a11b499a8e968adf036472381b701b639ec02e84a10ece03042b784d109ae36cc23686c31d2a3a5c1de8e77254629248308896877b4cd41de8fde9493036472380d71a021d9c51ac0092191225e3b380db1cf636cc74b84a10182135c36180d71a02225c2fd977e8adf036472380d71a021d9c060856f0f2d03367498a35019a3a3c5248d7f0adf036c73d828104f615bc74b4a499d2612843b38a490f0a1e2c3bc8843065e39ec06f83ee94933a4c51a80cd1d1e0edc5248d0101be037473d8e47050209ec74b8e77266a11b4682857f1b625adc106916a9493028c32cc4a10cb21dd42cbc85b0b2d19663b39132819b12843b38a49107a20ec3bc881b105a1e0c0668e7b01b6037c1f78d7e819b1d9c140827b1d2e39dc32c8d7f08e208349a58e8b013a014c56b8d0101ba2b640668e4695b302c41d7843f0062107c7d186192b192b5eac291268cb3035c6808e951d2e1d9c04e8e8b007211bc1d483cfa28219641e74a498ece0304268847108de35fc74580db1cf60a0448a4a359d2612840068d7f01ae036c06c8e7b065e3404723876701821e5e02b883d10721de404f800300d50cbe3b380c109ae36cc3618e971d2a183cbbf400d9d261284060807b001a376402c81c10f2e218c2ca806d8a263a42006c07b1d2612843b380c1016202bc0068e4701ba5ebc6808e7b00ae00d451a90b3025e388c744832f00da4cb43bf847910863a2c6d989159d2e027474a432f81ea340401a8e7b0ece0304ac291330eee1dfc3c18843065e36cc48a4a35806a1d9c0608775107201b42688db32b0a245623c8e97013a3a2a19dcd0100ae39ec03d84a10ece0304057847109a2099441c8e77216604bc9458e2306763a22006c07b1d26128405789150a1e28d440a809f00ae003468080df1cf62924747847108aa099432891d31ced292602b8d0100ee3e3251ac76701821dd441c84d108f211c47458e8f1f1a10fcb468d00922b3a4c0db807b094203049b881d90ece015c68080770b7e24523b3c0b1084e3a4421d8435085e34047458e8d1d2a037c06b80dd075e027473d8d7f1c8e107474b85b50a1e0a043b38e93149206dc7cd8a350a4201646ec47679d2210ec68080df1cf610bc7468e95086a3a2c04e8e970502128c21380dd1c8e16d406b8d7f00f61b1406091a31bb201640d98767226211c454ac8711d1d292674884351d1610ec6808047085e3a341d78921123a037472385b501be16fc1bd839b100e3a2251ac4a100f603049b849e7831a40f4b09437b815a02bc48e892106f5086633282190ab6181c98f49d9876244424d2d37f1ced21c60c387fd8abe388a3b9c2650adf3c9c73b43efa2663402197c08704ca060c94d8e76819b34146d840b390721efc06685b503ca0acc9c2408d865e1dcc3fe824f0ade0fbc79f82ad011a21c4524408d87de0b8c059808d004e28d2438d5990d22598c4ec47fd8ade0fbc17180b3011a009cacc89d915b6546454a47738ade2764046950707de0b8c05980272b32279ca8c8ad88adf27640469507134a0fbc36189d9011a541c17180b3004e0dcc19782b106aa3cfc1278a95057a105e1918ebc865f02cc8ee408dab32276423a808c82eb54646a6408dab321a344ec856d065e118c0ba92f7011a105a197c3ef2b3202cc231877321ee26948ee856f065e1ff443893a48ee7269457483ef2b3202cc3a391dd05620d543b9832e93c31d4c96e43ef95ae0fba2b7cc530ade30724d2cb0d0ade2bfa449d459274902ceacc80b3112522be2318b38816702cc9fd80128167269405988938b0a2762059c56d01662ba42b680b3115e27843318893114a1caca1d925893c3278457689d90eae0e8a3eec2af0fb92bb64ec856d24721a4c2c24adb983e15bc62a4417882e08343524ad995fa15bc5854ad7a77627620bac17509e259da23ac4752a0d125e38c958687df2ac42b78ac4811b02341f78496956710ec99640a19aee028254fc68124ee53ec7ac4a69996a5b22513c17f144d298e0bf8b4894b71b841b292472cae0c4c95c94a3089528860328c0c85d33c5c1748df893d74fecb6748f79de23bac2888eee80d301a43f947118e222b3a43ec2cb24e918461658b9688ef184423b47ff8ef244ca30ec61d1b851fe6288842b224a209442b854e8fdb01fc8ba47d39f1223da3d9c7c10f5e5a7a3a4c3af22091be60fb80be8dc3491c18986e12de51bbe44385628dc3491c12b868b0baa2f840099657081203bc46e8b268db3004c013447b8e8e11ea365c7550e6519a638a949c8cc71a04a7745c18646)))) (q (q (ReplayFast.packedGroup 6 0x1e8440a8b911d1a14946ec90871c4604c62af8129a6963a3a059c0031d16143c0048767018202b406f80d701ba02cc73d8d7f1c8e3a3403d84790a4a3a446ec85b500b206cc4f388351b623a5c09487850f0e1e943e29087117a388c0c191b28253002437b913d0306061c1328e231cee4e449b540b380063a2c06b8d7f007a11e42878b91104220b43c18218804b310c73b40059a021d9c899823f1afe036cac940038006127c74684a31229000e7488003000a002437b86fd008e009429883af06f5009606e8e4701ae35fc023850f00121d9c17e85251d1a05246d8818d0076239474783b1123a4072002c0030a1e002468080251c8e00146ec82fd0a4a3a3499b87c5016606c47118339203902ce2da80c12f320792002c0251c8e16d41a9850f0ece03046538ca9036600143d587a51f3e210c42c87c30ef64e14268854b03ca451411f867f0aea364a002c0251c8e06cc28780090ece03048bd88a7210e0b8c0028e2324c20df400e40258a1e00243b380b1015a02bc4428d7f22661dd43d080251bb2421c7119325067207dca03402580120bf40fe95668007143c00486fb0dee1bf43b380b1015e3a240018d7f004a391c06e88c91a0239ec13f80a9037606fc7118dd90a4a3a348998775103e59041998e8e8153340402b807b0ece030443583ee814f0b746d840259d1207640128d0101be0e6c74880251a02037c73d837f04fe06d40018d7f0ece16d403d8129121607fc4834025836a000c6bf807b0a1e00243b380c100ae00d474885b5003a43243ba877b0f4221ac3e291bb06b242249e381311c46060c6ec833d2369000e3b380c101ae036c06c8d011cf6391c1bf81b51d22409400e8003016500762da90df219100263b380c1004a3a440548d01032235fc06d80d91cf6391c2da81e31d1600741188009014e4324744877b06fe06d4b4842318946127c24e8e971d1a3a3c28e8523090e4c2a053c01d032235fc0f18e8b009a3a440548d0101b2391c2da80db1cf600943b380c100124324b9a877f0d861b144218e971d2a13448ab846d255a181a004c01d0a1e078c74581911afe036472380a91a02009400280371b62002474b80a71d1a22fc6ec85270a3e08c2053c01d0a1e078c74581911afe036472380db0152340401287670182149404e8dd92b2606cc6e34009800a0024001801d0a1e3a440c88d7f01b2391c2da80db1cf600943b382811b6617c441e8dd920c214942018e8c803b078c7458e91015234040c88d7f01b2391c2da80db1cf6015c0128767018202b43698e8d093e007474b82810d8a36cc10b973510723764001803726de21ac8b08db11d1206c407683051c4642e42ae8c92803b1b4c746849f032235fc0f18e8b009a3a440548d0101b2391c06d8e7b004a1d9c05880a7219208fc001958501663a248cf801d0af647f2059c057036a4dbc05940a78da63a3424f81911afe078c745804d1d2202a468080d91c8e16d406d8e7b004a03043bd877f0f8a210c9c28e950d8600740538e88803b02c4056919f225a385c2bd85c70c0e1d7488f855d00391b4e0f18e8b01620ebc20e832f887a3a520f1ce91015234040c88d7f01b2391c2da80db1cf600943b383c3024e49f43bd877f0f8a210c6d98b9f1d2e3a3c1db832f014a16441be837f1d12559c9c38f8d2316183c22741918da63a2c0c880b1004a02bc0f18e47119239ec0548d011d221d9c89987750efe099440a88431cee429c8e98e970ca219948a08e8e8da702c401280af03c6391c4648e7b04ca39dc0298a4889a7127474741918162009405781e31c8e232473d80a91a021d9c236847108f23a3c745967b0ca2064474b84a305021b1489984d30ee9064601284711d1e02c405781e31c8e23240c841e38152340401a8e91004a1d9c2da90c90eee1dec3bf87830f8a210c8448e2303c611c413d41e38ece030404384d1093a2a52054ce91004a1d9c06080d701ba35fc72385b501523a2c23c81e310e21aee747849d2359078e06b8d7f01523a2c23c8e9101ba391c2da8767018244f43c3878b0f8a210c26880a5228902a60548e8d004a02c41d7843f083a1b4c74a40a981ae35fc03d80dd1c8e037c73d8e91004a030435d84711d1e157c7118187036202a4890816b1b6203ac2b740a9893e01742da87b50f4e1eb442180a90f7e45e415581e28d77127c06e8e4701ae35fc74880250ece459c41e883b20c220b43c18d051b62086400484030cb314542b7c1491bb1086606b8d7f01ba0864723445388e20a96711827b8abe3a3a10cc0c1010e450c54a412781b2391c06d8e7b01ae3404746849f00ba1d9c06080b1015e00e413d842d00d617ec3ba877f0ef2205442181270d861b1474b91570d763a2432881b52efa450473b86651d1d049e06c8e4701b639ec24f805d0ece0304b378e8f0abe388c03e81b126de049c9518e891d2e086473b427b81ae0f0c06d87670892564c51940259d260094066c5ab1d21009674984a10ece033474680251afe09ec72380dd01c2340473d8035079e3a3c238833b054a4cb21e7c0e11cf61dcc1e741919cf61ffc0c843bd828e376213dc07b00ba12843b380c1036e09ec04f9065107215bc2688d0108da11c423c8e8f1d16011c74a844313b109ee1e784a10cb2340406f8e7b04f639dc1de883b105a225c74783ab08e2) (q (ReplayFast.packedGroup 6 0x524680927d100a1dfc0c1884301e23d2202dc4a10b56144c02d80d310be218c41f87c909a2081445e423182623a4c107c4a11d2216ac0a38dd90a2607042ca815310ba34043bc927c8323054c68041318322391c0a981911c8e051c6ec8d0124fa1dd43d088150262388c843850f025106461e180a9032237640ea8149088e12dc29285a683233a442da80d30152109c11880f10322388c2af86ba832302a41078d0105ba143c0c8826085bb0b7474885b5211235fc0699363046203c4054820f1a02109c182883d09a2128c74b8f8906050c1611882dd1d2216d48448d7f01a64d8c83096431d1a12dc8cf83039d120dfc17ed06b1cf50b76054820f1a023a443e190612c860986746825988823a52118c1b31d22060c8a287c10f0644f46bf819f0f66388a107c12503b2019c0b14205830603c20c8d2b3172105b606985af09561efc45e40f1800611b43d484791afd036e13c82ab058639ea054c11f0152403474840a981523a2c00180db01e20d8c094cd0124fa1dd440a934b1d1e12cca018ed10b4d03c606d87231d2202a474580030a1e4b0c3ab84350252340493e87750ef6207c3d088571722153c74685b50a4a391c6ec81cb210e08140cd8e2281b71c8c0018e9301b61c5c07883631a0103c67488e930a1e02a47458039087203c472381470f9503c62d692712191036e3918e9101523a2c07880db1c8d03c60a981471a02376421c85131735036e0548e8b0b5a1fe47468f8d1d1e036c8388d0081b702a474581491bb2144c21a8b9a815302a474880f11d1a10bc5cd85151bb2051c72385b5174902a628780f11d1a3a440b68d01015211b499b8f9f041e391c001819101b5083e24f843322ce20f48308779146a100a054c0f11d1a10cc08f80032c0a0ec474780a92c8235fc41287bd21ce067c3e28e470306388c0d8914482db0144001807881e3014408f90d3075e0fd4236820f1c46086401580e501e203b46ec816d0ba63aacac6871517023a420b6c1b9075e488c210841f2246227c747850f017a126c84387a30f5e20b40b68457064e0984977421980a20c0c869420f823e014486980ef060507deb8b81628323066c00993ce825f143c289841d096e3a4a06bd27d0efe210c3bd88570a962e7c28780d68253000c1b141278292340207bc1471c8d0386899877b0efe1f1442180e10a2214547498dd9028e391c2da908908a6459a070d33701523e7c42b8e8f0a9616d42d58e471d26157c06dce23028e421c6ec40d9a082124206bcf8d1d1d033693e846f07524d1c3bb40b38f7a35fa054c433014f43cc89940a382a6391a036c295096a442a012c0c92e66021a006c4a309423a5c4a08e92801311e440e400588e21342001c00900060014711800d1afe062c053400d80120014711800301b2391c0c280a6800b002400181831725000e0018e93019a009472380e101ba00146bf80031d2601b4051800d06763a341e78e8e80db03043b380031d2612840028d7f004a391c06e8d0101c239ec05980090b2a143c0368dd9226e3a2413f80a88167217442f8779107e449c15784d680db000c0368e92809311e4a98913c804b000c74981b70b5e03040f080031d2606dc2d784a10b2e1efa002c0031d26128400480c101ae036c06c8d011cf6391c02b85af000a0094744839b06fe09fc90387bf025e16fc4864025836e44dc287859510c61f240f0400580063a4c06c8e470b5e036c73d80d71a021d9c06080b11bb222f43e187bf0f921de4255884324fa00147468db31d1646243078e96800700243b380030166391c10780251d1603dc680927d00721dd43bb87ad0f0606447118049227a58841188d7e809304a46bf80b31c8e064471181851b62012400480251d1603dc0938d0124fa1dd440a934b1d1e0edc4954191804a3a2c07b8d0124fa1dd440a81308253009474580b301ee340493e8775102a391c438812881ef07dc0598e47001202b406b8d7f01ee009474580d71afe07dc00480030166391c107913d0f021eb40c89137264a3764b4f8e228323037c0fb80b30ece01dc0c841f7804a3a2c00480030166391c10787670182060c0fb82191c46060c0128e8b0012000c0598e47041e1d9c680927d0072460c3ba96211afe1eb4118c0db1cf60dfc744913702d603ac6ec4219830600947458009000602cc723820f0df61bdc37e80c1015e0864680805724fa460c3bc8d7f01b639ec621855f1cee3a3c24e92a28433060c0128e8b0012000c0598e47041e1d9c06081f781be035c73d8d7f08f244f43c3878b0f8a210c87d8e970fa643e47444025804a3a420c8ce7b1c8e3a241cd90da81ef061c8d98e22804b03dc68080d71afe037c73d80b31c8e06440c380251c45064607b8d0101ae35fc00480030166391c10791450f92210c0c881f7075e0ec47468e8f08e2459a0c8c0b31c8e0024001820f228a1f043c180f71a02035c6bf80df1cf603040c88086841f06d40d98e89226e37620fbc0d71afe002437b86fd007636c407890dc81ef02cc03380f702c5078e4588e2281ef002400180ad01ee0b240a240b3816202bc4648e7b015a22140598d7e832311c474783b1001202bc1328e77041e014c48e82588167002405782651cee083c1658258804b002437d86f70dfa02bc13280248007143c0018e8b0166340493e8775103e) (ReplayFast.packedGroup 6 0x3a2c051800301e2054c006cd01001a04b202cc0e11d160164749820f00b216fc000405980b202cc74680e11d16000c25b81d10abe02fc7478279010204c472381b3093a034ca8e413181c23a2c00085a902a62e84680412f80724322059c0a3000602cc096d01f1afd02ce74880e11d1610ac05180010b52127c07880c901661344680883d02924184b218dd881c300042bd80e0824f10bc74840e1824e3a3474880a30006127c21780e1107a20e43bc812d1d1e04bc6bf91331a0205240a98dd91c8e14540d9816c825f121c3d440e1824e3a34070812f1d2210bc24f8051000216a40988d01019e1344236960507f617d42264131824e3a34748842f093e00042d4814902a637649658e470b8e145410b81b301a645e43ac827902da1efc9b182ab032104be748842f093e028c00183b11d1e04b441e812f1a025c5c0a983d31c8e439c1189166825f00042d480cf033608c4268412d9d2210bc05190610ef2590432c8d01226604c46bf40e189e63a34748842f014600042d48003025a04bc68080e1107a1de442a8e95226615446bf87230f5217d41ef85990c9d0386748842f033603846bf412f9d1a3a442178659006a2e6a096c0010b3650442df4127824e04b46804127825e35fc09383af00a2028c000800d08da11c474784b112763a5421e9189043244e420e83ad0ee10036748843b22661dfc421877b0f8a030c00085a909a21284251849d1d263a5c747855f0ee6388c73d9089001a391a097c0a3026104b60288003087e01e2093c3af1d22000c07280ed01de376471181b9024e35fc197812f025a1eac421819b2e2e34020cdc0a300061ea474880010b52033c21d80a4824f0ebc19780ed1bb203bc71181b901ca3a4400085a9025e04b43d28f9f0f861dec8448e4702a6340421d91328167028c00085a901e249f48618f48814702cc74580a31afe0684723819f1c4606c400085a90306034c0f087c30ef249f468087c10f5e5a7c2b740b3814635fc0d08e47033e388c0d8807d030600042d480d303c21f0c3e487791086049c746805d093e44c40598d0104be08fc05284d7055229e473d40b3824e3a3424f80a31afe068472380010b52060c0698e91085e02ca093c003024e05a6bb48d00824f028c6bf81a11c8e067c71181b1000216a40c180d303c21f2442187c30ef2161c0018067015208fc85a95572432029453c9593087a20a2052c46d090e134c26840a38002060c2d480a31a02029472380a900e3030c89980710ef63a4c3e28e0e814f39dc1328e7a814b028c0528e8b030600040cd81eb03f6388c05383bc81ef02a468040a781d606e468080c300ae01ec74a80f70f42029c096849f093a143c7468e8f087a3e3207bcd010eea44cc054c43b1d21029e0dc87a10f5a21ac88d816904f20d74171832706e23a22051c0a30002029474580a700063a440c185a903b216fc0548e8d085e127c059c56f036622f428a816d0f7d02a621f91a303ed029e06281f51c8d029605280c3018a028c68040a59d22029c6ec80a5024e388c00085a9087244cc3bd87c5211203da052c0a71bb2060c0528e8d085611e401e805b024d02960cd8e47007a060c00085a9000611e404387810f0e20543e281e1014a06dc0da8e931d1212dc2af8c8b10ca3a3c97797aa814f00f40c180010b52029c2898e930152066c72388bd0f821e0c043847304f502a671180eb037200f40c184790cb5029e0c180a70f0e44f2053c183000216a47cf87c5210e22f4711819b1c8d016e89980c3213d00763df82a703c9001613c80be80033a4400085b51c8e051c6ec8e91000216d4723801d1d26016c74580a9084e00147468515037e110c68093371f3e421c711855f1d1e43ac053846d016506fe6ec8e91000a02a400085b5151e391a002c0a900b63a2c0008e910b6a391c0df801d1d2612dc102850f2805000602d8e8b015200140a38dd9000206fe24f80da8003007474980051d22000428785151d1a12dca014001800a0074749805b1d1602a42138003040a3a3400081bf03723a24711819b279e15542af963b1d1e42d4875823188e235fa102c01d1d26072c02d8e8b00a202a400183af087e12dc68080cf017e09e49528e2301de066c8d393cf156a00c2000ce910152109c000816d0eea08144928d00840b054c002c05b1d1602a401a800483234d7473d416d903e1e8420180170259001672380d3003a3a4c05484271a02045c0988d7f226601c43bf884310e23a3c24e80048263000c80f407181a644cc3bb877b0f061f1493690890549007602d8e8b1d2202a421385ab094200740c180711bb2052468080cf02da391c0db963d229e04c43e187c90a221de44218e8d2266134421e8d7f08da29e4ac9416d80e20ef2098d63d0f8a4cdc06d40719d22016c74580a9026201c46804131803a060c02d8e8b0152109c21f8e8d02da028a00ece9100b63a2c054801d1c8e051c6ec819100e3109c03880db865e3a32038c0cf038200042559398803b016c74580a9003a07640b1803588863a5200ec1b701a6128474885ab00b63a2c054842700060524680805700e2230426886c308da439c6bf807b006a44cc00e877506fa036c04f4071836e034c41e883f0f2e1de43e2913300e216446bf82a705f9016e74880a9084e04c474985ab094208c4723805b1bb2))) (q (ReplayFast.packedGroup 6 0x35fc2438e8b08da3a440008db100763a34b1c88171036207c41e964322ce011e0388dd88077000c1878e94806b001c6bf804b006a3a2c0008db1000a388c07480071afe3a440018091030644bc3cc87ad0076391c0b58099037216e46ec814d1a0100ee0008db11d22001471180e90362200a01ac007002235fa002c005030d003e40d883d22cd00160038d7f1d2211440008db10b56005c01d8047033a391c0db80d303c21f0c3d296471bb207340028e8b090e57da002c0d30b5606dc0f087c30f3a1efc22880011b62000c897800b001e00d4002809e808f00ec0038d7f08a2005c0208e910b56163c0008db12372121c2448e8b1e6213e44ea85bf23fe412c0a6899f13ba25c46ec82b3014e39ec74a93bf1d1900ee0038d7f08a2005c0208e910b5612840008db10006060c8dc846d090e3a2c01f84f9086a00ec268883d20c21e9440d8855224a591c1e683d10aa23a346ec83a5011212c48da85011242399201dc0071afe060c06a82fc802f34040678016800f00046d88007008e391a003c0011b6200ec711818b000d00ee228806d0076061a036c06d01863a2c2588e91000236c400384790316388c0a68dd9030e032425085130259030e0019768814f591c7d0912480db3a3474880011b62001c0c58e23029a37642af8e930b56127c0e080f080b700046d88047831a001a01dcd010186005e7488e8f000236c46808037000610ec2d584a100d61dd43bd877f103e1e8441588571086591c2688dd908da00d401d8e8b09f244942a58e8d0a1e505c06b96850ca2113c2fd860f002e3a5c05f82792cf100d642d84a10b563a3c258803480773a442d58d01087612840008db1006e01ac3bf884309a211b43ba87a12c8e376402b8003242e005c05f82792166388c07a803b2982285201dcd011d2210ec0008db1006e01ac3ba885b0b56128419780359d1a14442c94017800236c40e381cd03c6391a004d0f300d5001e74a80071cf6002402985f504ca2692003c03501ee00d4680800900a600046d8801701d2388c0738dd90016039400380c90076000c02d913308e21de4747893b0abe08347498e770942066c723806d1c663a5c74481c30fd900d600480031eea3a5200bc009000236c401d8131002e34048529132802f00240019769002d00961d890e0802f00247488017026200046d8803b1d1a00942368035020a1e643cf87ad10b2011c74985110b56152a023c3b1000236c42af94d11c46448498e8e470376084c7444035804a11b40048047002e0ec4279803507e901c60a68e46804b3a3424f80091d22005c09880c9000236c401d80870f0a1e2c3ce8843020a13442798537006a05945cd40179d22002406480011b6200ec0018e8f08e2021c3c2879d020a005c6808025084e5c5a012c009000236c401d8e911d1e11c400b8d010192021c3c58843093a000c268853711ca5da474640178876016a004ce8b001210d474840099d1600046d88e91227a1e143ce80c909f244bc00b8008800f03240008db100763a440038e8b086a13e489e80090f0a005c14b40079d221b0c06480011b6200ec0018007075e01c47478471093a021c012878b084e10ec4218d011d2a135402387930b56575c7494071800e0ebc74886c3000236c401d813100e23a4c2d584a1004a5cd42368d01008e10fc8704071800e04c47488001014e391c2da80711a0210fc083815e814f001c098800302d244cc2af80a71c45001e74886c3019200046d8803b01063a34217849f004a11b42388e8f07620644723819f0aa6157c2ad94d11c46141c0d08d01014e001a0d0c3b1008e084c8c783f50c8202aa0cfce8d093e3a4421786c31d2616acb9a84d71a0220e4255814d1bb1064624f80011b6200ec217802508e23a3c06485b522f220fc3e281e1211206dc0c84011800600420cdc0011b6206342d780708323388c0c3c55f1d25059690f8d7f01920ec4746849f000236c402383f508da3a440b2814d1c8e3414848916682cb143c00080031bb214cc0af832b04f24a943fe4131884e000cb8b80f6825b01ec0008db10006039c0e08823074209e43d18cab0f06341472341078a4a3e32053c0011b62062c07487750f5a05ac00181bd03763a4c74484b311b2230c05340f181ce14649b9905481c34494a73912e81b31444748400d9d2a447400640b388da11c41fa804d1afd028e1d7832f083a12dc24d8f8d1d1e340406780011b6200dc2d480031d2216fc21d806b0efe210c268846d08e207d48738d7e807b00046d881d5039607446ec8e471c46061445e400d800236c4745803f1d2213e421a800d1bb2039c0518e470b7e06cc4018185007a388a051c0011b6200346ec80e71d163a440518d0124fa1ddc8148106814707d412c8e8b1d2210d40008db109f23e34747846f01b22dc2006c00d029a01667458e91086a00046d884f90b52340493e80d70efe113c4218b9f1d1e5a14307863b1d2e36cc60582bd1cf500367458e91086a00046d884f9007e16fc0068587034e00f62af93291d1d00362df8e471d163a4421a80011b6213e40b2800d04b226ca006c0011b62000c0c681851afe388c02080910abe0362000c0030146038474580011bb203c40a4800c8003016471181b90166391c0708e8b014600042d4800301e2034c80f8d7f007a061c8ae40b381c2) (q (ReplayFast.packedGroup 6 0xdc001800b1c8e0ebc006850f083a525c05e849b096e3a5c7498e91087616ac01297350d861b140f98b951cf5003601d800f001a001474780031d2a027474b84a9075e00246808e91087600d474985ab16ea00947f380b2806b00240078003000200d201dc00f0012340406780051d1e000c74a809d1d2e12a40008db1006e11b4748843b00d61dfc42184d10b563a4c01ac52502c1003e0048d0101522e6a006c0031d2a000400680090146000a006d2cd2239002601d8003801a000c746800b1c8e001474780011b620534680825f006e033c004400d9d1a3a44001800b1c8e003c0a68d010866001474780011b6200dc067806b0eea20540068e8b006a35fc849846d228500d674680051d1e11c48a140258016391c0028e8f000236c401b80cf174201ac745877f108613442368471212635fa007c00f0a1e000401a801f004a2b5201ac50f0016391c00181c7004a0514015802d238d00960009006801f002c723814d00073a346ec800f004a37640028e8f1d1a000c0939640800700046d880e7000a3a3c1d584a500062084412882d1f3e1154b729055210e5b6c1718e931c463a24432907725dd0036002800d1d1d00966ec846d000a3a3c0058e4708e211bc6bf8e8b009a424c47c81831c4606e40008db101ce42c40dc80011b623a341d0800f8a2a3a42005c05b1afe00d47458003001611b4833400b80b635fc012800b00ae275a005c00b0b5e034c0028e8f094e06dc040800f2262060c001805b1afe00d46b98e8a801f016c6bf80351d160134012800b0b5e034c0028e8f094e06dc01e8dd90082003c0238e97050239ec02c93c50d86060c26a954103c1003e7468127000a3a3c1d5800e808f0ebc89194970e3618642908bf88083016c6bf80351d16013400585af01a606dc00187c303c2060c047403d84f2002c2d780d3036e000c01e8e7b008e1b0c02c8e9700821e943e1905903c901060008db101ce00d474580250082002a02cc27900b635fc01a8e8b009a000c1468e89058a1234245838f0581011e0008db1001616bc06980051d1e129c26a883d0f4a591c748403d800236c407380351d16009400585af01a6001474784a7036e02045878e97007a135441e87a50083584c82a850f1caa3a3201ec0011b62039c01a8e8b001616bc06981b705563a540f2809d0f863a343d29054806b009402d8d7f001616bc0028e8f1742275a012c00b0b5e034c0028e8f094e00046d88427004a3a2c01f83a908de134441e881b2c6e3a42012c0db084e016c6bf800b0b5e034c0db80051d1e000c1d580251d163a4428888fd104a41843e2883d006a4512012c0051d1e0eac00585af01a6129c23784d1107a003e007906111f9003e06c800b800a3a3c24e8e9303b201040058e97001e3a240da8e911d2600147478081000236c400180251a0200dc06590c9008e1dec8dd87c5195e16d401e402580163a5c0078e891d260764000800301a6009402c91bb00e232ba012ce911d2607640028e8f000236c402e8e8d004a3a2c27c806c80e307540af40599d26002c74b84bb001e3a240da8e91000a3a3c04080011b62000c43587bf00b2061471181d1017e0a5473d837f0b6a079202cc1b5000a3a3c040886b0f7e4512005c00b00b635fa023c057008d002e74981d90082003c744828d036a00147478081000236c40058d0100ae00dc0658047a0424322005c00b1d16003c744828d1d223a4c0ec8001004a3a3402e81b5000a3a3c040800301a616d4b559131108600d60c180a521cd009621f80348017003c744828d036a3a440028e8f010200046d884f9002e3404012800b00b235fc023806d88de001474783a9000236c401f932680b311cc8a94025800a3a3c0408e91001e3a240da828d002e34040008db1004a011c6bf80c508e65b843c74047884e4c32012ce91001e3a2406980051d1e02040da828d002e34041d480011b6213e401f906510360f3423684732bee35fa00bc0570872032c810812e801f3a4474980051d1e00046d8800300b6034c2da8d7f10ca3a5c0078d01006e2e8421d90c92e6a3a2c3bf86c5108639ec0528a78801f016c6bf8e910b6a034c74981d9000a3a3c0008db10082009474680171d1611bc0078046802f3a542218016808f11bcb1c401780b6005a012c00310ca3a5c0eb80051d1e12dc01280bf118e09e41498e771cf636cc36288411676218474586a1075e10fc8af40419d2200042138435085e3a2c7468035a346057a012c00500063e240eb88c725dd005e9868d7e80233404006d27d0eea20549a540078c722782002c001000e35fc00b8041002200147458487087e0092002c00d0306005c0028e23006a3a4c0de80011b6203a4748912f0f321e84b238dd9100601c2006c011000e35fc00b8041006a3a4c0028e231d2200046d880030122121c7988e8b086a16ac27c80470a96154428785130e4600346ec84c1029a06147234047800236c4074885310a240a43d0912f2c8e06140234011800e35fc00b8041006a3a4c74880011b62000c74685110022024423684871d162e44b6e9638802300d47498e911d1a00046d880051c4603a40038d7f030603840088e8a802f00d47498451002d00d60008db1000e35fc748803508da121c745806d1a0249f43bb88192c723a340b0852500b204a2036c035000e) (ReplayFast.packedGroup 6 0x4540188c9304221c1c96987430112517c58389311871078e30d808c83c321643cf41cd99623da20e3ca33055e2ee20e0d28d2de6528a02ec28b00b906fe7b182bc837b08a45ef414b9c223c440a58dbe8377536462741b99f52155c36541b7869a1a143f1971d1b4d06d62b695768363160c1f38504811f023c8fa875b06e602aa0d1c68316a5068627187f715dd067e44995da833b26aca7b419b86be175a0c9c2c9067e4e5c679820d257205fc0278e2483234eec0c9408b8116541a01dc01f007506362ba8ad282af0d340ab418b8bbe38b20c3c31917a10066359801882df1d7465d416b8a8e11620b4c7051595059601786c082b34eec50e41578d02476a09cc21f14a104ce2ba89b68263014c0b7412f80a61ec2096c3191e2104a61918e06824f0c5c4f9410786e6105a082c6330c0103fe91b8c0e81ef1c9c45188a90fc60dd4078c88b05d64602074c2ef0cde0bc2070c3d725c1036e2ae96f4802b118c346897b0afe005410f84bd1246181c531856881b336fc7718ea71a8a36747928e6f031a428206bc1331715034e9cf806c819b190494940c98646417a062c5cd146d030e2ea961e81530f9405440b38c865c52054c6372209029e27191fa814718fc9d8409fa7563472047c689078e58d201ac03507fa1d6423a857f013e028c09984630eb60b2ca9d808f015e2652051c0350afe012ca9d409f813e00840118c88813f0b2c01a83fd0266118c05983fd0eb615fc3ac8475006a04cc231809b08be00c404e953b211e4104053845b05961d4c3e887df0db64f243069685088e192a01ac3fd0eb211d43ad8753078600d427183eb07b20fb41ef82150136028c3e8802726fe16cca69929923aa0d4c04f80a918e24f0c5118e0310ed02a64cb8f9318d1028e1fe803507da0f6427183eb07be085404d8031123a1d6c3a9864b1376028c88c845b0fbe1b6cb8c80a90186223c1df40c384225202054d37f0c21028e01a83fd0afe1d641f684750eb61a4405390331e5502761299470813700ac90d403580a60ff40518759011a0f0c23a857f0eb61d4c04e941d01521364017809b041a08442fa895512720cdc1a980270069026e04e80a901460ff43ac84750eb61d4c2bf941d09b200bc1e1820d0bea026a059c5611f61027605183fd0eb21d6c34880b307fa1d642bf875b014e49bc3488475091e02c43f0817f1ce213a405786cd0ea600bc1ed83af07a60ed4325809d1346516a059c57f014e49bc23a848f01621f840bf8e7109d224740188c85016608344aa40b388ea15fc24780b1231213a48009566814f116c22f855f018a02ca051c0530596028c0178ddb0441028e34883fd0eb61d6405380c309d2031471d817f0062032412b80a2819315fc1fe87590d221d6c05380c309d2031471d817f26624c3c23a87df091e1a44a218d38818b13a42d2846308be157c48e92b50e3e48aa061c4751ce2014c0478d3908b6117c2af80b3a33e23ba053c57f283a029c029820b09b1029e054857f283a0ff43ad80a709d24c3c2b180b3142a0b2c01093310fbe1b6c1c48610816702a41068f6e815315fc34884630146373c93782571ca2140a053c0a707fa1d641e184750eb61d4c0298ef726fe026e4aa8353066e023401a80a90166026c5218f6b27f102a62638e1e813702cc04681a50152026ca1293511eb64992059d11721d219ec342876f186902a684281a5284900d62d9929929a6027c0d28034814f15fca0e8b48814b24bc19f40a38d22118c52b86a50cda289c0be81a30a05027e5b48b5f28ee477a04ec71b0e2e192a04ccb6f18be07745044091843a000c46e83990c1901c655184c9159901b6114800080bb5c1c2ff962d104d016e31b829080b35dc430840578c761132026cd29048a3b2a023d39f00010106158834d06fa0af46588a9e807b19ec3408c54806b29ac39c8a5d2a0e49544bb401180220d842eb40118022174c10584090b6100462eb939e8013282c98d400380120f5c001860c801f1c24388400980061114206860c80075c5403a836100060f842f785f7001e00d4020843f008a00ec2878427027201dc29996590dee00f444386b71b5e011c00486b7004e01d40ac90670021011e0ab8008807b04e4016802b0abe00f2020c045087e00ec016802b18f2009c09c85332cb2221c2af85b6807b2a143b6403b80563902008cd591c323cec6e08edf1b4100260088008806b0114012c31f00150046b288f18801f00b4015804520b6000c21f83e109da00b4015807506c25c54213813900ee40042999659001e16dc0e8855f0a0647d2007c0750a1e59ec013800f05be419c47683732b7a00446c08e9b0fe23a62008c02718f229c41148ace8007000c007c045001700b40158942800b2a141704003862a04e4276800b0a5e0014208910500ea0d84b8a80030d1e482c85786fb0e9a1d6c3ac96b305be009c04680ff18f2534c2af9051150223b4a4f85b32b7a29c461487050ec61fd458d902b159d00365268aeb1561000e03a8361220a5c54001400b800a441427686f30a4617e4b80874f282e158a002d10509da01d41b09715027240047e3894700070c7c15e8027247a2cc2000c00b000600041978e8a80033a440058427000236c40048d01006e001474784f90199002e0028e8f00163a2c0048010801700046d880091a02))))) (q (q (q (ReplayFast.packedGroup 6 0x533a03ec07d0102001c0abd6a311fd0206040807d1222001c18982c912a6248c0cd872724b655fa040c07d1222001c2c482c901022574393943b0e16255c726894480fb244400388a310de211443f815700fa258c8b78953239a064c70982308327001c2c4965702025a0449386830342490c49a822112ae138c85d407d80fa064c4b141e3927e18320c9c0131aca04e4320875b02fe026c15f8b12831f0d9492394a306320e7203ec8a300fa064c48180132d02595c10e818e8327228c03e87e300f601fc00996812cae08740c7834904ea19ec3438959115e24a20c7c75b140619040778bb11c5501f63fd87e3120a004c03e807b00fe0d2419a827504da0b1c34382a311f623ac3ad8641276d055e45187e30d0223a403d807f04e102069ab88812399001e0f1891111d20ab4148834f00f601fc13680070fce204484b400785220ab41a7807b00fe09b43f487bb23a2055c4b380810646063c4b1800701a6255a0c7c07b11e623ec2498007051a23d2040c2ad12ce0c8c0f186c3057a0a44131807d010201ec03f8cb1196636147618e2f1d520994a1c8ffd0ada063c6da855f07b65adc306415785220d3c4b3826303c601f403d807f0e320a5436182b102ae0af43f3881107060d4c18b82c91c5e0c2c184819323690a56148834f12ce098c03d807f052a29bc156826d0fd21eec7a988d0852b259c38c8291069e01ec03f8317059248cca208957052a1a142e595170bd10a5603d807f11c60ab413687e50fce1f6440882472cba0e0a148c26311ad0a364ab85cb254109ee38193d684f31d54b894265869a01ec03f826484c7259c0f1826284cb1a04a8942639ff6098a0bcc2cb02f1098e9dd89051222572403e88ff06aa0cc43fd880d2bb623a2130c2ad11d1078e0368966813b078c63c831713e6098c0f18c7929c6013c38c831704c2296c16482bd044244249bf9135013a084418482b906a63fec55f8f5309c602347a8874b00663f740e680e328260b62131c1e318f2538c0278719062e0b2410e8b87061a03b454941e3a776078c39381132afd078e13088a30fc6078c53389ff055a25d20f1c8ad1026078c130872318ca299c4ff8beb212e576c0ee835318a63be479a8b33092619346ed41e394b62afc130870114ce27fc15681e30d0a131c4fa8d510aee2fac60e88d32afe098c9f38c7484c700d456885e30bc23222130ca5b16c9094e3498d4d1c3508fe1658c82846308c4129823e84bf24741a2425384621a1412983c306b61c9c7f393bb0239094ea4d8230847f21b4044423184a608fc0f18231069a57249a98b4d168e2d64a8384df0b1e1982129c5890bca5a049bf924704624eec553423f8bca08fc129825985920c4cb418b5684a7078c11f8231069a094c164868526f217249804253a77649aa11fc589125a08c41a68b590b122cdc1318b468463023434289f483c70d4434281e313e906de0db909684330864341823106a215e2118c21913f21a0c2b88480843329946268b6113fa077415690972a7225d210ac36b15c9084e34886dc841f564c2738a3280771c7c20a8b3f0c6e00ec0c588dc808b014c0228446840b172c0cc41f783ee45320fdc92f068107de25b918b0c7a3e2a0f2cf8d0921068626786ed031901b6190806c8257176c09586650c6104ce44795650fe501b63ab873700da1914009406d91721d5c39b80130c8604cc0f281a1258601b4532928910ea212c30d81fa80db0a6c802939f03ca07dc0368ac483ef1d5c39b80130c860a6c802939f03ca07dc3ab829b200a04cc0f281a125864a2443a80d310962aec920861b156107ee5298a5f248229320fbcac700da2992099c1f703ca0684099861b041e172c10291c9184e29642f44133841e07ec0fb81e503421d5c39986f30dee1bd414d85e50b96186c45c96f3067e269c1b380330ce617a443a884b0426303c26e813317b1084e9208c2683f707ec107c7570e6e004c3218c6e83f7186c0f285cb0eae1ccc0fb81a10e0e40140fd8205917231720fdc703159a2c64613873b058e1bc20fbc1e50eae0a6c9619005156e4e7c0368a6e83cb1d5c39986f705c2079414d811f183907963ab829b258630ec3ab829b0e6e068400986450c861ccc37a86f303ca137463b8c6518a619f40fb8875109606346038bea83ef17ac9ab83cb18ea43c45f541e5a48221244398c7718ca19f42f59357079631d44d38bea83431d5c39986f720f502d6327864b0d5202d2028c61b142e07dc0d08c3f03ee079401393bb00a227ec9dc89ec83ef06446b141e5917207920c8c1fb032207dc0f284930e022c0445c89ed17a637546a841fb83ca124c0fb8af50322014429d955d197214ec5b341f7942e07ec0c881e5166607dc33a87390e1614ec0c88205136907ee0c881fb180508160098051163e0d3c84241fb83ca151c5998b9a83ef06440f2849314262ccc0f284931fae06440288af503ee14ec4ee8351197107de24989e9179e124c3808a6f1aa20a8c5928b4a832306440f2c61b1ec901460f1805103ca431c0f5d3bb004d07960f1805127761cf401341a18e164f9a028c0510c364c12028c61b00a21c2c29d81e30e7e1d0c3a391c118461c9c451886f09ca21fc249905327f6309c228865724610146028811593da15dc6014051a42e138c914922d034201441e183d507ca) (q (ReplayFast.packedGroup 6 0x176c38382c91cd103e63408bf4807721b401d40e58a92303a01dc72b0e4e1c243918151201a496401d80d78462554405a40c785a20dbc11c8cfc816b08c462640178b322a34a9e4007800e005a04bc0072d55017e0038dbc80bb001c4114055800e433a017c36b089500262e98637005e2abc03a80551e0a062c00480970891015602e802f80aa002600886370ba61c74314938900be08e4017840f0ba618dc314868b2bba327c004402f8c6e103c2e9862927f6505c05a843f005d02d631b8f0b27f6174c2fc8efd1f7a1d2c23793950a5a2fba017c5d30c6e18a422783e90012237407c8f4e802300448ca802e802300442e9863703162abc782805d1b76025e31b85f7012e3c2c25a89ea812f18dc21385fb2d1e20947cf82d30c6e496c46e82e301ca03e407e8df7209238e202ec6370ba6062c38e868b220a0b4c46e958d05c10046008802f00ab174c38e840f0c460a6a017c5d30c6e1c74314805f00ea3c44028844f0d160fa41698ca0804742fc6fd4021862a35540118021044601745198013005e2eec06388a90fb6091c1568b28805f0014011820b05921c7404b402387124eec00982c9000a017408f81250e3a51142fd8021004633cc436811b021a05240a38131005e087424987b700aa0af40e38ec301ae34447608ebf2872129430a842c805f00143278fa7005e5c4a011c2c9000a017408f8125288a1c7418481d3002653cc57c91e906ee0a84667925b0c9e3e9c05a82130045047e80393bb0042004c351804f02022e6c02e800502420b24086811f02622e040468efb0296087464f925b0e1e19340c888991b1e066c23f8b7e8337475c1cb8a2e832300d4232414b97564dfca0980b51769025e3058ca080bb1c64009805d13e20af202ec021012e2eac0028a3300260b8c02e832719e6013c9bf822122124754103800106a627cc32481c70bf63aa436f82830f9a41a4128935710ee204c294405d80420644010801302961c6400282c905c601741868ddf112a0a7423b85fb0c2e0ddcaf28ecb1d8206bc76385191b6d017604b80211dee194c009814b227e2be438c800505920c040e99185000247a41508ea90412066c02e91291135017676582e31d8251fc02e8b8d074e3afa0cdc2f9000906464f981c68297025c38c82c91cc60c2204bc0050e320b2410f81f8804700845d58703174e004c3518a330242008a017c02100261a8c51981210ce61a3c348868917561c0c011c02313ea26f2011cef70042366428d8d6107ee1c741df4005800a0c540108013057a071c7644005804200140898517062a21b47888b810926384c1df4005862a3c4400e82c905c20434027886d0e3a145c0118005190e2e0424991091dee5262011c71d004228cc1648013004628ac8848bbb032254dc3064023ab2653cc1844021862a0082002c2c90712044c10580052a6e2b72010c02300420ecc01180210592004c8818075012e00bc8038149288a08f4092c64b0926193204bc2c90e32125c186913f029233ca017d10300ea0e2473882c9004600841708149023e57340f64023805e0c54011812500420b2402987c725fe040408f915b0e321c743258096805f008c18a82c9221e008c18a812500420b240178f3521721c64170810102b6025e7828d270866052a017c2c90e3a3dc2011c0230e321c7418a815b003a0c54010829e80470c54164830d2172082c64440218592004c01183af271e008404b802f03360c546e8830d053a2a14ae7419b805e008c1d7938f059204fc09b80530f6d00be011802f00420ebc9c782c900260c5409f825d2aca2be4816409780420ebc9c782c90026440c03a913f17f500be1d7802f00420ebc9c7801315f23742010c3af19120ebc0158021062a3f8430683f8805f107c20e82370711008e0cd83bb07720edc011802d005e0b240098315232e326404b871924a2108c058910309ce0a5c32585f315ee2ab20cdc3150335079645b85d30441066e0cd910301620adc20e419b8592004c27381e5024e066c7cc86090c2e2b0c69881d30a42453435883771fc233cc0a385bf04cd066e093819b0c95079627381e50c92066e0cd842083cb0a8c27392a9271e0b2400986351f32182430b90d9158651140e9852106523e3449b8fad247614fc05894a506ee023434e8cf301c6013c9bf901f0ce24a446ae81e505762674a0942a389ce4e3c326864f0ba6185c14dd0d90c190a5e38c86130c99001637d85dd00090a562c09008852313ac20693f6851b2d8487a8b4684eb3e4483942719212467a136d16f08d507060e0839c84cb0dccab38058838307048ea40258e9a1cda00fc01f0049090e0ee90ee842f0c8c02341938d020774b788192839b0c7c02341b38c42090a0b6c3950579037e65981cc803b4c3488180af01be0074039816d25ca08348e9937f0e922a120b6d10301be02bc9868264803b3c14881849f01ba397406f8ec9018202bc9868f110b6a10bc5198265029237dc28a8217036605b400e4265a5ca33cc9454263988e29541148abc84c329dc24995fc84bf02e41b692b1060d064e406938082af1a3c0bb9507127e028c2ea95dd00ca097a03fc70522b101f61a48b4080f70d441024007800e01ec451807d0e4e1c244ab870b0716251203ec00700f6228c0ab407b8fc601f403d807f069a098413640818cea) (ReplayFast.packedGroup 6 0x87416d811d00260b7c083811f0262048c39388a311521f8c3ed8375027a03c456694ff002a31da09ec0f714dd0476a5981e50239048e9348a2502462db445188a9135a1f8c1ba8695099a07b48628b592b9226c49a94131821e06743918029020a00140ad813c823f043c0098107023e04c407c80a30c66124c554801b115a204c0b58687034d04c608f810f0026041c09880a30c66124c9a9946b101e05ac0cd83c513a2069e5ee90e31481066e0099353033629320b5cb3709862d62098c11f021e087410f819d00261c8c083864d03ca04740988b37098a2db2098c7271146211407b8c2717ea0d340b5411f821e087c0ce868b0baa004c0839105000a4be48c982bd01f2008c8fa870719861a547b98c2716da2b344b5854724f1043e39180fb011208c4098811f0c9e24b4596810f07e6069c0fa8117237a399c2f58a7910e63b5c45483810e4e1a6c38691e4834f26e4083413181f60224acf810701f6004c5a38547024624b41128b3682471c34544410f81f6022409180fb046202242c38fe503ea069c2ae85be80cb01948ea40fb80262d840098077158e1c3439388a30fc603ec1a9974f23aa0934032888b18dd03ee3868727115a204caed8a6480ef025c563401d803a01da054c59f02f625b2053c5d50d16577464f874d220a1d6c2498a29026205fc48e95ed2456390c2d34077a20a01dc1eb85d50d1657748b64077843a1a2c03b80a70436041c087874d0baa577488280311276236c4e283dd22aa15a437780fb0da21ab40e8875b092600a42818e53230e4a6c19e8fc32872246c0d9852700d2037480680a884371a2c03b85d5220a5774015802d04363ed207dc46715c101de2ea868b2bba376c23181c5041a327c018967702fe1b3a00ec0770baa1a2caee8015003a57d4306802b0435007608385d50d165774882913b003902a67848e0b2b22363c2388a7e80ef002488283d70baa101c054810f0e9a1a2caee821306c201dc209843f04ea083464f803101f64a7c790896d04f64a34047959314de12b452185bb12f909ee4cd8b2b2bda171464840fb8cca467407d856884eb4414004821300ee0f5cb1a861f0baa1a2caee892317f1084e345884f042501de315844d00ee09d20f7c65f133501de03b8a7d0b3e07ba13ac68b118a18ac35986b5089a043c3a6875f04f60e3c13a90fc84f72314004810f0ebe14343168cf50c561acc226827b072203748398a7c84f7043c3af874d0736467c2b2925302be44141eb80ef0c19043e10e9105021e0f5c34585d52bba250a087cf81020e441434585d51306043c881888e821f03242ea868b2bba441405780b12efe1e346a4957116ee08341fa8469021d099e1d9810684bb190c34585f884a30f24083418d8796441c0c6406f8c821a3c6a593fb07c2175479c806e84874a34225419981122d8204bc2e301122d8404b82e30112066453240978e1a0b8c0448727115a204c4548375004e1944121894f24ca27f41c1838706b207746268e1318de46042519609012d090e1718089055a29920e6c2290399085ea94802084275a1cb6941f983ae322c64841c7817602c4589419398d61a5c637412998c20cb4631411593a6220a083c1f9022a041c3aa83230e661c545d74121a5764e5a083c0210026041a079c2cb01e63fc2083cb290426045438a8fd1146604a45d58bb905661c0c0c9837d022a048415e834d020e17040468a9e8253064c08a8121019204a45dc808d171e071c382834d24ee2a7c6f34193974a084c08a8121137e085c5d580c9037e2ee40e38193064632c210bc1dd06a215cc51981150e2a048410b8239a69e204c13d42179fa22ee2109c1f9175d08263818685034907e62fd802114662a5c1148021042e0452083c115004220cc0834115822a004ca70419d80260084013411580422eec36c8bbb033a04540108728822b06745dd86890042045206aca83131d015613f80d500a907b633182eb1abd06760098b29177628cc010819d1772124c01480050c66066a002c02100261804002419d80422a5c38680f6822b2eac08a823083230b5c6bd40e58a8e039201ec03d0a8a35e200ec01d053d043e0879216800b064400280c9033a00a4249834d033506460c8874d092628cc0f685490a82151c5279033181d07b6519819d000a124c064802914be25e450781dd0986565c520803514350676002939f092600140f64191892600143479675032206740f6ca2516ca2d645948a8904521524753419d800a0644a598493019200a43479353033a28cc52f89790a920774a1890a2833b0324014935303220014249819ba9660ab40cd943b033222b44c482431589066e5d78c5313fe1524a104199a9fe4264a1d41918d1e06442ea9721000a59d40648029092631e40cc809914e22b3c11482ad000239249558e84833303245b74191819200140138b6f0926064438280c9005200140138c5f013229c4504819d18fd06460028027019230a43479344819318fc064418b86e602acad4414ba73a18ac25d8b2a8263507426c412582fe3c7a00dc03b0035047e01081110d12008408ad557011103f638e86e117c20d9492396e31f7a0c4207cc68701f100ee01d87270e161cac07e93051eca1c2461d86e30dca22e49dd8315134204540048199186d03f6395803b00a21c9c384870b1876))) (q (ReplayFast.packedGroup 6 0x3f604680351c3e0d4439740cb818600d406580fd22ca044207ec99324ca03f452d411180a200d470f930727f103a601a91648197030c0288035252e1c944528e1f0e0227f46358c1706a219ec2bb8762818707ac055c5850bcd004600880cb0156541c3808f7d14da25e433d89ab06a23774451870d0076283a055c1730156175406580c301d229bc320875b1aca071cb90892f2e6202fa074c0ab0196004408880e90b522dea088c0ab00220f84074c4c91481030e0888a0f0e1a02ac512813d0156175434580cb00221c040ab920b0186352ca1c89790786293452080e9010a151464a41118156175434580cb0e0200ec37088a3115228943f1837501e229bc0ab920b0c82352ca1c89790786290432e80e8821f541c54081e281ff183441b817f026a48aa065c0ab019614240b940e58f7227da065c03514ca286c065897906922b9c00885a9011a29342a293f90cf61a043438a6d14de05d452040cb830625a401a8a6500222b9c0658a6f149a15140c185a9011a4fe40b9806f2129032e526803514ca00442a280cb0d8616a404693f9147a4fec0b940cb94ce004438486811bb9031e0378004811f009c2ea80050146352c0474011806a299400880c7004e297c2498a25141e1c3409e40c79172297a055c03514c9004601a8a650156595c080861b0076228c422831502e608740088f431172293c04680fe8157289401a8a6514be124c53780ab1ef6299a055c709007622a41ba813d12c229b2044c56d1f4a023202ac34f115a204c45588690a8a0774aff8385070e12840e18054809710847c690f6806b022402580350b1200ec451886f0bca1a1411881732cae490c2f583c31c2631d4091863b0292113a044c0350b1200ec6e988a28097022402580350b1200ec451886f05c61794b4083132d06088494493570002081c14582330faa202425186a68113012c01a85890076228c45487db10de0b8c2f2968114de0c4cb41822126ae4e940d38001040e08cc3ea88090d3d012e01a85890076228c1188685108a21bc025965702024d5c63e90f117ea186c0c68c26809700d41188589007622a41ba8b732dd900d602593bb0069012e118892d0095021e1558356809700d40fa82f502b100d604480350d0a039401d4035811200ec451886f006a012c05593571266466490889a8809700d42f280970096022401d88ad102622a43ed88a30fc621bc34289791266576c9d29097055a53f497984c70bd211f413782470072032c04385cf050a1e241194035811200ec4568813114600d406381b7021e2b9c113410f8aee2932063cb470aee02ae01d88a3006a32f45714035818e02ac044803b115a204c01a804b0bca0c5443690072de63bdc5a38a8523aa077c1a9877d13ea576c4b740c78156022401d88ad1026228c437803510da2d1c9ab89db036e291a01ac03501574eec0bc8110806b17940448315200e3bdc08d8a8526fe25541a980350d0a012c27980890076228c063886f1b4e17ac2b6808d12de1d8405540c790de4d5c2f28bbd178a369a01ac0890076228c43793570bca131c02581df006a319c2f48ea50dca28043b589a880971794063804b0076228c43793bb116a189477b81a326ae32244ce81df26a1012e04482310bca24b408b81f502b246f4afb815d009608845d485be818f031c3a2872701cb48a445183c32c15031e9a98fe7069a5092055c4f30bca0b3414682ad296e23c427b880e814f0f5c540860c811f055c0c540758d1647d4b1a808f08ce02ac12a80a70dad0196032813f062a0e2403a816280cb043c0a881991fc6043c09f871f037a0194a2380c7046e03940f98d2c80cb06f40cc8fe3021e01940fe838903323f8c087813f05f608040968a912601080609f80e483fb080409f94c920262d1407281fc84030dac9334065821e01946c6958b08b907f603081f3af923c420dec315021d0666089810f80ca043c1008189811201da087cfe300ca022462681d900ca06240cc81fd063e07cc0448c170e1a1514b0e858f0112043c39184e9287e011c0de857f1c7a4f620ded42f1b1e086c0de8a38843711c423c8f091df60ec4b9c41f381122b1a0c4c08906fa01da032c1f503e601941188b6080cb07cc9dd81f504623f9c0ec821b03121c341a6908b00c9086e0f993bb03ea08c40ec9749115a204c1a68065870a0e1c1a9974f00ca28c2072c0e5121e041a0f2c539020d034e17180d318f1070610191d483670c7c0e041a785020a2c123419d85ee111c083419b9ece05ce010800482d709540524131a6ae31fa07ec2d101f9048e164968106264424a22411f914a00ea08ec319042a112a06cc7130649005655589ab130100160878015000a17d49144067a6a607b2002c015021e087410f819d00261c8c882800507e2047439388a9115a1f6c409811f02462db42ea821f043a44143458013057a28b47ff8107055a576c84b824b048e0d4c0ec806704464ba43af87510b1610eca1c80d88247043c009819d002a001488283f10d1657d4306811f043e087408e872711520dd445187e3020e17547ff910503da13144ce87ef02e63faa08fc21f043a289408e813c802b043c0ce8015043e1a2c2ea811f0dfa1bdc165892b08d2176200ac131021e048c0ce821f097a41e400a85d515a1056e4bf90e31535048e087819d043e) (q (ReplayFast.packedGroup 6 0x3dc63b40518452426ca1d4049804e00f49a98015000a4e7c10e821f0baa52cc0b98011011203940248229287622a43ed82470046482c037864125e232b46c1826b210901269a9801500222d944ff8c5324b229d201ec027043a087c00285d50d1605cc00f8031027223742054027802a004401a8ac718ca073404b4019a42e271a00ac015006a009c07d803d254e00f400c8159002a009c01e88b9031100f600c8027002a001401e8083016900f601a8a991442025c10c8a9c8033001400c868d08c625ea00cc0050092014400c803d017e1a3488982cb00ca2cac23181df1ca101962ed82cb0e36353a028c015000a01241b481c08093001401e8015004e21f402481890b1a05c2024c027002a001401a80fb007a0de403b868d07c6256c143403d8bb602bc05c82551331009e1648015004e00f402482cd00a2019415e803501c601c2041c03517ce13246374075806a08645f34071806a4eec18a821924ca51b46598bcb27962f52032c051002a00f402482cd004e001401a86e105da4eec30d89c1132629149fc4051917200540248035007a0b3400285db0e3a00ec4518701057a038c9dd9265287239a44e388831d3e3232024c015000a012431d8172809343dc2ed871d0dfe15846068a2b2cbe4e5c82b96f2807b00141178015006a00ec4548375000a176c00886d50d2a198c637402780ca005610f80050d1605cc070821d006224ac31b88cf1ef6084c4918027233a00f427091550d6a1acc9fd8a812872176c650894b002a01240288f65003e00c44a1837305be57e40a7815523d63c92028c68b01c200c42bd85c501520af40ff80be809305cc077817b0ab20b8405f875102da07fc391801f0ebd00f6124866502fe5c2c0a58124804f05cc9fd8005043e1a2c070821d00622a044958f7b0426233c97083c30c6e252c00a96350c5610fc00f8923043e24ac10e8011057a564c16f80ff1f8234bcb9297230ede47aa00ac0050d16176c3199475181a1aa487b95dd041a0ec4018817327f63dec03a40058c36030c00a802702e6087401e80050092026c46e4049aa0e4feca1c821d0c6e4b843a5831f1b22096c1348eae800b00f40618027002a00140b9821d27f64db402492e10e960e8a024c01f11b900f6061803d002a01240028173047601449fd808d00e24fc4a5088cc80e3030c01e801500920014a448173047601449fd872711460234013808317da233409e8c22800b01c404195070e7205cc063800506a2281a063c0710106523c02495070e72030c00a803d011a4fec11d805127f20d444fc84c913a101c639c80c3002a00f4038867502e6031c11d8050818f030c00a8049018e02341a493f8818f2c3426684c9020e4fec57940718e7201c4002c03d00920234002956d01d9001606180150ba600f402480051a9618cca5080c72836213c1b040c7811a01449fc4071802a00f4024808d018605cc10e85b100a21cac451884506922c6457f85d11605005601e8049011a009c061801527e201c406580c71d76047a065c071002a00f402480270186004406393f1296602340658b17069203b6a479084819752cc046867b019627bc1a48b18818f54cc0634071802a4fc401e8049011a009c0618011273e01c400286411aca4354076812d0cf627bc1a48a7b043e08a40498e7904d2360a096c08d27e252cc58b8349267503b69f8808d01da047e76e89ee81db1a1c5f44071a7e20234380801b11462fb4441807106922c32038d4b31dba01c4065841a80e331f41a48b1910f201c200ac015004e00f4024808d0022541c041801b11462294096874101da047c96c40edaa0e1d0400d88a30e0204d400d88a52a0e03b2096c08d0e0204b409ec845011a20dc375925f25bd04d650389ab18b9047e3808f57140903b6a59870101963d5c4ff4083807a03b40614015807a012404680c300221c04607801b114622a443d9507002a020c076c0fd0009020eaae87cf1af2220c18d860516b500f69dd802702e6030c189800914b64fc4b2b8101043a087c02480830076228c422808d0e022a9c4418bed007a35e427e84db207615fc232814301de03b412f831c8107009c0618173003e04e2013c0270076228c02480c30e02087c10e80830ce61d3c34785f70be60af409a80231d92330c16f88830a160232041c0270186020c2b6857f027a528409a811e827b15fc2b680270076228c3f1870117da04d444185810e723014011897517e104d6ae4950726a504b6a4788828107030c024808302e608740138fc90271047e0b9803b11461c0444193f101fb026c09c40838e464452024c0c309260124349948f02e60f847bf8083218e009c011803b11461f8c3c880fd16d9044618a8cb2809322e408881731c7e030c7bd957f043a06c4a50803b1146124c0088701023e01245f880cb17d5047e5b68fd712d653d2024c0c30926008c088803b11461f8c4ba81731c7e3dec0288427043a06c4a5088a906ea16a400886630f9e132c25f847b00920d3407e404984ee012457d41119172009a07ec0c316d623547bd8b6481971a5c4d640c38c36030c01a80cb01d30d444fe40cb81d2030c01a8e1f0e0204444fe80cb1eae047c39740cb806a030c07480cb01fa2c246374111818600d498340fd806a27f404680351c3e1c0407e803b1146220c4c9818724c9) (ReplayFast.packedGroup 6 0x15949d086fd08ce3ec2008c5812a0e05040088467274215a425d8a60828359341a283430df65baa008c5812a0e13bc0c880110217200408580308023160400893a103961f82008d50702821604277819102d602b40d5893d123a00c4ab3917126b213c43338011165505ae05f832b039258a42b2414183d21be2071c14f02b5035e27480d70ac903861a2834303ae492206bc5a50b4602fa06ac4c9011d015606b80e105660152038c1e5072d01a604280e2805b1a04054402b88c615fc36785690ac600acb44401d843e007432085d509d2004401680af00d211a40099567272e05fc018825710f901a600e8493019247d432080690c5d00b616580d5005a01c40fd817d017d03563558900805b1754016814102fa03520a0c4e9068a083412a8031017e11a4af6856a805b17542748011005904be06480b6805b05fc016802b272e32445428140803b175427480110d1e57742fc801d07c20f5c48e813902fe23bc1a2812f2ace242413281f90ad6159499a8e4e825f1d6c0cd81c703f5004638f8010803b0324249801d00d315fc047816b014d0076064868f0baa087400981c3092613a416586ff00522b042fc8751003a0b7c444812f0ac647d49e085a50a4e140c03480dd01324cfc04541c38afa57d483f406b884e01aa07bc42701ed03b621380ec8383109c20141078862041a0dfc433020d06f621b8106836f10e408341b38876041a0d8c401020d06b629e8106834f150c0834087868e021a0d1c3471fed066e3ad8eac83330d1c61540038c82000a038c0af00e106362ea825c8317084c9cf4189819206fa0c3c0c9005105ee38188e682f31cec45941758eb6004c5a781b3275e120c49741738c36019c2bb808882e3004c04c416f8786272a0b6c445047a041a099c133020d01a6034810682d7130c08341658d5e50f2069c11129a9001600280d282b700146384131800a04c20acc00504c10266002809882a3001463c414f800a27220a5c00516f1050e0028a3a827b00141a54135800a16ca096c0050cf104a60028288824b00144a44095800a025208fc00518810476002923c822b001494e4111800a3562087c0052b7903fe00295ac81f70014a6940f9800a524207bc0050a9903b6002854e81d3001455c40e5800a30c2071c005154103860028b3481af00145f940cb800a25da063c005139d030e0028a5c816f001453840b5800a2dba054c0051901029e0028bf68137001458d4093800a3112047c00518bd022e0028ace81130014614406f800a2862033c005141101560028a3e80a300145064035800a261a013c0051495008e00289de803700146124019800a31fa00ac1930251004616886fe800b0144013803500360bb40118019002a00140088c6518de2b1c588868905ce0d245b0943b0eb654cc451919b00a9014600882af0036008c00a8011006a31940288ac68037009c00c800500ce1d9445780190336006c00c800500ce2c740138349161a01bc2648af280df00640028067004e0d243b28b18803700640028067163a023400a801b11520dd445187e3002207b400c800500ce1d9400a8023296603e401385a12109019e037801900ce161c00a80050046023c2ea868b004e1c8c0b9821f043a029c23080af0126022434c891681130b7c0d6406f800a008c00c808f004e22ba033c72300460064047875f000a1a2c99e4055806a1c045528114804f009c00c803b8116043a013c02701560062013c023003205e40024023a77600660118015004e01bc00280190d16175410e8235013602a401d88a906ea228c3f180670021008e044806f0032001400a80270d16175402a821d046a026c05482bd043e05cc29a803b114a1c0444689cd0ec6008c08840a98dc20c4cb2b875d08c20dac591409b802a0014013806f00321a2c2ea8235043a026c370965708c202bc05e95e70239026e037801900aa0014a1c80270baa102410e821f0d1600ec45282c902e61c0415e808926a6008ca35876319421cec6598cc3191a0bcc5c485f50dce05940f7408980de015407c4019811201bc00a87230c8e00d4013803b11461c0400c809b057a038c9328cc31105026e037805505990066044806f002a1c8c3238055006a2cbc00c8a3105be3342044c03500aa009c01d88a5000a1c0437082ed011219cc3a789930ec651b44e380b7160a0db41b5816e811300d401380050dc20bb403780550076229438082cd13261d8c2e2946c80eb0524aea406f80de01540448075004e025c0b94089800a1a2401381730dc2479c2b68089012f087403b8c8881130154013803b114600d4380899305da045203bc02d02723bda037ce130009015603b859900ee1b0c0b9922d08da009c01d8427000a00d40378c17129e27f405a805516c25a0400f846326fe262a041d6570eb63b6203bc173245a001434680270076229400a80350e46020c88982bd004601dc98386471986022203bc005010605cc03b8026811300d43808c6f1eae27f2041c173245a023400a8005006a15fc5c28c1701ae31bc0748fbb0d020f0c57d40778baa10245994071817a05aa024c2ad055e2d8a01ec2ad150d009e0138015296605cc0028011007a01245648989151250ec15680f7114622b456687e31026124c037897502b5012601e8027002a52cc00280110092124c011805116ca)))) (q (q (ReplayFast.packedGroup 6 0x3e0088013003e003c3208090801f004400e8259015602540ad80130a1e00a40468003001e006c0a885cb09e9003e008801301561d6c1708429169e3f54108811b26fe09640ad8003005602e405d903f2386073c0eb83ff082a0544007916f09d2035c2b5874f282e19ac34a86028057004400980ab0eb60b842148b4f1faa084408d937f04b23bdc00e80950a1e00a40bb89c3131e054c015841508222e8c81f826d2bb220c49a6874f0acd00ae0ad808d0022004c0018057033a05bc0a84027815200442bd8ee0803718ec01a4017863e004600880a90112006c03380b50e0a006c0b9801100060d3c0158031002e0af408e8027016e364c06f82df1935009e1a980b7272e009c8ea82570022047415e82cb069e1c1400d81730006024c02a85d5009605445c38041062a494c04587210452036c6528dd71d06144c1cb404199660102025c01123aa4e5c08e82bd003605cc025805080ab0b2c0ad8a9f02161ba4a4340518126000c17f8cbf00e1012e0bf805a806300ac1a78705003605cc001811f131a359c3eb880d1122211c0258031016e4d3c0ed809b06a611749a782b3003605cc0018087012613741cb84ff0d8e128c003824a80630d3c018404b821e00c640580b68057006c0b9800300561c141a7811f131a203471b810f10160e140378051030a05e2015c101069e1c14013801b02e6004400b82cb19e60af408e8315047e2a7c3758029194a00ac05b808b0062042c114925302fa21340a88c9d0a260b9427d8cb72ace493c53e9635175a038a015cca5198202dc04580310452494c2af8151193a176c1728cb72782354a013c0b50036019c00180110036009c044802b00321ce43828173027a227443980550222029c05b8d93021e00849fd804a80ab006c0b98011027a02044488003023a1b1a015c0890e0a000c00c8739003605cc09a8118804f022400d80030e0a006439c8173016a04d403380270056026a025c13102b500ae39c82b1049e2612013c0b50e0a0ac44c2824d0e0a541493b401ba776006c01d809a803702d4045802b009602341a38327021e004408b936502ce237c3fd880d070601542ba801b0332009a025c32706e6043c0088003023a0af4534402b8022047405b81a319aa3cfc0a88019049a176c0e24029823e007404940118052166402580fb016a00a40158691011a000c04480b70e0a220c0d2880d212e026400880e0809700a411780b7011a02d4014802b02a2012c0ad82052046047c0a0809880970224046869100060334025900d101a05a41e18fb88097353406680b702e2425a016c20502a100ae09a8141024900a60148135016e000c05380b50112019c042802b003a50e4049802d0926023c04c8537212e203464a8ea4805b029c04280b5055a0224001815b029e2d0ca8a87eb0dd201fa015c0a701121c1405a82ad023e3542014c0b7014e02242ba802902b602d40a0811f01c20822001c687000500a60148a810271000e05380030d0a056a001c0030096007406285d50055000e00195330059000e03480a50096094c07c8187092a028c001844e8097012c062c67b0031029624980a8809701a40548493019a2e0402580cd0042004c11f8105025e054419280a51d4608a404540a5819a050a025c493019a2e04364804b0042004c082810f031604bc1b981511d3a3c7411481b101d100ae274802a80d31b0c0164065820e349a01ac4150c59007601d801d002e296c05b808b00470c7c0024017802e02a40b98017003a04d408e82bd004601943828069005a00d2034c151016e330c323814b047e09cc04540659fc6022201ac15102e604d444e83750fce055c05a80f102b5008e07d80f902221adc662889d06ea02a433180b6803b0b2c508801702e63f8c0ad83370252019400c80fb003a04d444e887326ad007616595370e3613a437f85df150a20da00bc2cb002e007438d90f713ca176c60686ff00425a1c095401d802e007400b8fe3014a008c01a857f123100d60ad8151016e02d404c9022804705440ad817328723bdcb9c8023018a019c053814f0b85008ea1c81350196008c52d806907960c7c6c580050069031608a815b0b960cdc7df40a59c26005a034c351018d008e1a88022802f3f8c05284930b3205640348017018a0542034c15b02e6004c096813500d1029600c82cb01ea28440ad80a5026a05cca0940f5814a0b2c7f18151018a03f40018fb1027201dc10e80f501de322416589951b1a057207ec019016e19ec09a80fb02e2022403380b51d4a53da062c0fb02ae056a052c0fb002603f40ad80a502ae0542052c0130eb603f40c780a5287205d2052c0130c761d6c1658691276e05940cd94a30149005e38d82cb1fc6005a034c01901f6031201ac069006905de3ad839e82d7504c00c40cb86a2032a0abc17300f6019a070d3bb021d00ee01d80e081a70024069414182ae0382085c2b110261fac0854119aa0602da070c0110e9e0382085d24b111503860bb82cb051e0d12018c2b1068a0d041268353292900460bb85810ea200440a080e1032213bc08586fd09e20d041a2803105320462085c58109de06442b285bb021503862c080e1291a15a2070c011028255ec2c08751291a15947e585bb035220040b5834501c2247405782b482d74ecc7e2845f118e23ba0a0c5810b3a) (q (ReplayFast.packedGroup 6 0xc007863d2ea256cc02382290c8a0072013c003001e006431e97510c8a56cc00688070c365c9429b939f000208a415e801d803a3b1200cc003001e59b4b91800d100e186cb9280158a6e3c42007c00319e6013c1a991d5041a4e5c0778005001e2374321896529621cda007c35300310036001800d06a600547d48643001e00668ea801919e5003e00180151f52003c807939f0c86513400688b92b665d44ba7800104520af4539801d19662a245668003274a21dc4098755269e06d40bd401d855e00f200ac003001a003c45c8005277a5c8c004861b0d965c9438a81e515be34947809565037a3bea006c0031172003c9de86cb0e2a0034002800906e60072006c0030d961bdc006857b2956054c7f7400d80063ea4321800d00061b2c38a93bd2d0a186c00787550af63bdc3298ad5009e1d440ce848507f50036001800d1f52190c36586f724761bd400793bd0af615a4929816107260b549bf91d4801b000c45c8fa90c86513400786cb0e2a4e7c37b923b0de6186c9de875504ca0dcc484912d1fe20404027857b0ea252ac339937f03b2054c48981670b7a157c3388001001a013411687cf002a28142bb80270bd621d43dd8195069e2daa013c0030eaa0f0c0ce8ef703ed0036001800f11721b2c38a939f0b521d5430d8fa90dee48eca268909225a0dcc7f8857b2956054c321804f26fe244c2de855f0de619c40008a6f1efa008c0068d2917423c32006cf6b14ca00344bc85771f29008e3ca8a66803f4474775401d9a3a005e77781bf036e3bacab28ee8801f3d4c001400b855e37aa004c009261a002c14a91028017440c001800f0c364c340108013000a0dcc05780ad01620374039800b0e2e4ef4961874b0e9a270c00b801d100e007c0a496611a5a14bc8cb882f255222ec33b81f108d6028200fc003277a1c5c010822b05c24c6c295892b0832007a00bc003000a02b44e18cd9277a1c5c06e930d002602c405780210fc213a498d80171a5a052417086fb125613bc35e940f003e008cb9291eb034e0552011c021002600141b981e6803f0084009800506e6201c6b889730001005e1db892b1e99002e00180dd001639c42bd94aa80170374056861b261a0084009800506e616fc0058149245e007440380171f1a028200ec021002600141b98e612e4a47ac0d38d9b0b5e396a00bc021002600141b988070c3a35dc4f1400b81ba01cc056802102be002c0a2400f80063ea4b36800f002e1bf437b87310e9a440c0568e712366159200bcfef0005003e001966d1f520014021810d00f25c3c39a80ad1ce21d3437a81810ac900160018005001e005c1918cf30c3604345a4894d02d9005e00180052e2a000c0078005064633cc02780170c3600748818e712e1e1cd40b6874d0dea48742b1401d80060c8c007800500ca3c1200bc003000a3ea2007c0030646000c002966d00060b2c679804f000a004c010823f001e1c5421195650162440c02c820e801f465c3cd889b292e02ec8469042800b000c1658021000a0c8c00b400580060b2c009802106463fbc7fd810d003a0324334860d0bea17cc2f688cb003e003c4ca80d900461d4439693131a9202c488180048047000c3a6873308d2228200fc2790005007600e857b0006186c19181b90b320fcc3aa93bd05963fbca55966902a63bdc0fb8266803b000c1658fef064600840098ffb001e49d400cc11b26fd005e008871719b203cc32484e9229500466798149028e494c090400f815e3634881816280130c8c0014005826617d40ce40038c36000c0448705016e005c00280090a1e007401480268013000c0448705016e005c0028011012622e426e808f0cc614dc448884509fa040441b802a800700140088013000600249fd80a711720352004c009011602dc01180108007002404580b7000a056c00187dd02a1000e0ad8017000600ec033835102d6000c01d806706a2056c34a80b7000a0abc2ed801924c6003c05386e90bf9006610180108007056c0448705016e001415780170006047c04d8349032e00642ed8b83001f056c34a80170006498c0a78f92801302dc0448705000a0abc00880032cae5a04080801f0d2a00240ad937f0442491c108811f01360d240cb801924c6003c05340098d2a00441899657002600143618009043a296c088868b0baa58d411a84610532090a00fc0110626004c00286c3003e52940168009043a296c7b695df1d6258d407f402d800a0044b4080890e0a02dc00b937f248e00ae08f8026803f0044b408313016e02243828005055e005c7658ec9196611dc00f937f248e009e03e809a803f004418980b7000a0abcb2b80130d86002410e80d314b609240178b7c803702e47fa401780220234863817300221cf4046400f8aea22743b18873108e0682002c0b70152005c013800f0036022c008875b001e26440098005090640fa00dc00f00360014045401b80221d6c00789910026120c31d891f1762303407f8eae801f003c046801100261d6cb2b807700364eec79b84290982056cb418083169e0d441b28215023e120c016401b801e0044b2b8101011a004c0158c0f0186039400d84dd02b65a0c041801f09f900ae044800f0022595c0808013016e024c00d924102b65a0c041801f90920db443993a502a2048c241883100e9006e00880970025) (ReplayFast.packedGroup 6 0x396c72582b10011005e0018217000900460068a5e80132d1c5a68537143d001e51281dd12f100160018005289a000c0048005000e004430d80192a4e1ae4ab3890906f20dcc7f982c30d7e073c67982cb1b0e3ecc0868a85052230ec01280170026008a00bc0032de623740c64013801a06ec3e7853700923b12004c003000a513400e8007002e30ec00480110016006c00c861b1dde004c29b8ebd168e0acc60d401b80060074003800900da0034628800b16a20acc15e8ebc802f0024008801d048200040028007001a314c0018fcd2cda3f6c0058013013e11040f3814d02a601847f7401380162e540f34009803a001c5334005801600140134007801617ec0038009000a347400b8007000a002400980110bf60904000800b00363bd4b1292231de6007c32491f500460af404f401f99b2000a00dc0030bf6006c25c8cd90d7d006e0058009005a3472003c003002217ec12080010016001c2878fdb2cda3f3400d8ff3003e489477a96250516104422091890a4a02fc68e8ee91bda030493e84a3254a1dd471a88150abe4d2c776401f8bf6002c05d81af03a207540e58b990d7e38d46f68e571d7a3bd407580d104fa128c02e401b8006001c7ed871700220a4400d86b906f20dcc95e8f85039e3ecc027895e8037000c2fd8007003659b405992c31fb63f8c00882410002002c0068ef51dde58947788411088246242578d1d1dd200e42d58c0f04c60f2c559809f0452423c0f88a9a8037000c7e6871700221afc20884e90a55001e00185fb0022002c00d806d289a001c35f8909097612e447b4007800601b400d80110bf60904000800b001a007cb42802904e212dc2d394031dea3bbc776912b035e395c14584a91dd2001c77984411a3900a600185fb0036007cb42802924a615ac2b386f50ca900a600d801f0bf6002c0148eef1bda144c778402980060044b42806d12120de421281cf080900966fc8f170a263c4a00fc00300da00442fd82410002002c00696250d7209c4017401b8bf6006c001801100160034036944d0d7e30cc48484bb0055006e00180110016003400d806d003e1ae40158c328037006c00fc003002217ec12080010016003403682711866589425b940303cd006e006801b1866007c2d785b51e1d007e001806d0022002c0128ef5003e397a012c003289a01b400885fb0482000400580250882128c014802b9de216ac7774029800601b4008956706f20b0c0d781c927ea373402f8cfa804b00440058ef31cba007e0e48378803700442fd82410002002c0068f0318665894001800100da018c2d68379039239642ff8e5e8023000c00680b9017a007c80c82a100020014036952706e63fec6c68029003600449f4802b004a018c781802f0b5630ca012c003084a0ee4b428441004a158a017c00100c63c0c28993cc8057000c00f800500da00341b98ffb1b1a02e414c82cb245600a49f48011003633cc08d817f0c36549ca2682a1052602f40578a67187600bc39b873308821bcc174802b093250bc0248b9d180100ae006802a805f30ec006874b0e9a1da401886f50ac65a14017403198760034a86802f85d200ae0dd87cf0a6e3ccc63b402980060014036837319e6046c38b84e9016644d2002c013000a0dca00fc0030016003400c801f1b1a395c01491d519e6001410695271faa3bbc9b0802a8053002c0148027804e3bba016c1071dd500a6001800b0032003400f8d8d1cae02e4a938eef0056143c96184e900521d3468e8163138615942928eeb03ce03b442b9336805702e4005800d00363bc42d68c330a2614446f68eeb24a65a2cb42856a8053000c0058eef0c36003438b966d09d21104221853103ce3ba40a48c0f09f236e200fc003015e002c00681172476160437e86f70df60b3c00f8ef1003659b4777802700520c3c22190dd00c20f040a68f3c8053003400d800b1dde009c28781171b7234740b080370a4a3bac001849f019e011403589510eea0e9440f81c0804f002c00481b31a39007e001923b0df61bdc37e85810016163c2b1856506663ba400f9527001206f468e401f8016045c6dc803f0b1e060c00f92532d0a37b4073810320523bac3d19054803f000c91d86f70dfa002c08b8db90306143c777852b09f2042491181e101ed007600180190c36002ca93800500120dcc68e81bd020e3ba400f8ef2803301b4001400b800601b40054015a00a000a005c00300160084a93800300160b241a987190616003418492b923aa04fc9dd813b026e06047a8874d04164ac4a71801b150a4c4c2b3400f80062d54010400b8006003cad98019002a002c38a852d031218d42e9874b043a087cac985f9109e250c1d786268017000c00c80c9057a003cad98019002a009c005801d273e000412285f5037a3afa013c0030192190ca9382bd003b4e7cac940158006003c30d972500320034403800926c2190c00a97228017000c00c80c9001e56cc15e800b1a21006630d800f2e9e0064b928251003a5c8c0068807035a0234470884910e624ca00ec00f00325d3c00688071fc65c940d38251003a3bec02990d3020e3c0200ec00f00323f8cb92800d100e069c0048d248033000c007974f2b66003440380190c7a1914ba880272e463f8c04680470452007453d8a89159a1cec1a385b5047100760018645057a))) (q (ReplayFast.packedGroup 3 0x1c30d8015024e30ec04e8f51223e42743a594e3009e052433b8013009900460018005002a049c16487190bf600647a8874b0022538c027810d10ce08d4186830903a619dc150911f2de600ca00cc00f000900460018005004217ec003801129c6013c5aa93bb024e1adc006861b011a0054164871900160af4884830d0002052402682af032632cc104807b135d004600180050c3600840058b550006049c7eb8015071a4eec5b68a0723922a2a004c003000a0084b36863d0225001e0018005059248ec001800500422d540018017000a005409382bd002229bc30d82c90e320034a718fd50226082c003830d028e) (q (ReplayFast.packedGroup 1 0x2c8848001189a067c5ac40098022002430d800b0002005c61d88951dde14dc60e40018006001410b8003000a0b2438c8309061a074c00780010012) (ReplayFast.packedGroup 0 0x183230006001400c94e3009e00240068007002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40068 : (runProg 6 (evenMask 217) (s40068,get4 s40068 0) p40068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 33] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h40 h52 h63 h64 h69 h76 h82 h84 h86 h90 h94 h104 h108 h109 h127
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40068 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3606,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z803 76),Z5051,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1773,Z5759,Z1773,Z1773⟩,⟨Z2633,(R Z7261 u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5433,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1949,(R (R Z5872 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u62 (R u22 Z2787 22) 62),Z7582,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨Z440,Z4386,Z440,Z440⟩,⟨Z1384,Z5552,Z1384,Z1384⟩,⟨Z2162,(R Z6808 u28 28),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7750 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z646 u69 69),Z4956,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1620,Z5663,Z1620,Z1620⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6962,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u82 Z913 82) u84 84) u86 86),(R Z5121 u84 84),(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,⟨Z1815,Z5784,Z1815,Z1815⟩,⟨Z2657,Z7306,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5462,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6263,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2848,(R Z7608 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4511 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1433 90),Z5591,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2230,(R Z6841 u28 28),Z2230,Z2230⟩,⟨(R Z3069 u127 127),(R Z7780 u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z689,Z4982,Z689,Z689⟩,⟨(R Z1656 u94 94),Z5689,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2432,(R Z7036 u52 52),Z2432,Z2432⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1854,Z5814,Z1854,Z1854⟩,⟨Z2704,Z7382,Z2704,Z2704⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R Z1232 u86 86),Z5491,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u40 Z2035 40),Z6523,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2877 u127 127),(R Z7690 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z532,Z4614,Z532,Z532⟩,⟨(R (R Z1496 u94 94) u125 125),Z5613,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2250,(R Z6870 u108 108),Z2250,Z2250⟩,⟨(R u62 Z3183 62),(R (R Z7849 u52 52) u108 108),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z723 7),Z5002,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z5712,Z1706,Z1706⟩,⟨(R Z2503 u108 108),(R Z7172 u52 52),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u69 69),(R Z5179 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1903,Z5853,Z1903,Z1903⟩,⟨Z2757,(R Z7457 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),(R Z4162 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5519,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z6723,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2930 u104 104),(R Z7727 u108 108),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z4726 u63 63) u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1577 u63 63),(R (R Z5642 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u109 Z2339 109),(R Z6897 u108 108),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3318⟩,⟨⟨(R Z780 u12 12),(R (R Z5020 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1750,Z5739,Z1750,Z1750⟩,⟨(R u121 Z2550 121),Z7239,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z5056 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5770,Z1791,Z1791⟩,⟨Z2642,(R Z7274 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z286,Z3822,Z286,Z286⟩,⟨(R u7 Z1146 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1959,Z6039,Z1959,Z1959⟩,⟨(R u126 Z2800 126),(R Z7588 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4422,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1389,Z5569,Z1389,Z1389⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6819 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3020 57),(R (R Z7755 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z656,(R (R Z4965 u63 63) u127 127),Z656,Z656⟩,⟨Z1637,Z5668,Z1637,Z1637⟩,⟨(R u126 Z2391 126),(R Z6992 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5128 u84 84),Z926,Z926⟩,⟨(R u40 Z1819 40),(R (R Z5788 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2661,Z7340,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z317 7),Z3862,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1189,Z5468,Z1189,Z1189⟩,⟨(R u7 Z1993 7),(R Z6411 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,(R Z7633 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z512,Z4543,Z512,Z512⟩,⟨Z1455,(R (R Z5597 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2235,(R Z6847 u28 28),Z2235,Z2235⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7801 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4987,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5696,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z7064 u108 108),Z2454,Z2454⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5154 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z1867 u104 104),Z5839,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2715 u84 84),(R Z7421 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4082,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5502 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u40 Z2044 40),(R (R Z6553 u28 28) u108 108),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2905,(R (R Z7695 u28 28) u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u76 Z574 76),Z4663,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u22 Z1509 22) 62),Z5618,(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨Z2259,Z6882,Z2259,Z2259⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z739 71),Z5007,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R (R Z5716 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2507,Z7185,Z2507,Z2507⟩,Z3475⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3762,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u22 Z1084 22),(R Z5187 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u109 Z1914 109),Z5858,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2766 u125 125),Z7467,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),Z5535,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6744 u108 108),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2942 57),(R Z7733 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z620,(R Z4907 u84 84),Z620,Z620⟩,⟨Z1582,Z5648,Z1582,Z1582⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6907 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3328⟩,⟨⟨Z787,Z5026,Z787,Z787⟩,⟨Z1754,Z5743,Z1754,Z1754⟩,⟨(R (R Z2582 u18 18) u52 52),Z7245,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3617,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5102 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1796,Z5775,Z1796,Z1796⟩,⟨Z2646,(R (R Z7288 u52 52) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R Z295 u69 69),Z3827,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1161 71),Z5448,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u104 104),Z6071,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2812 126),(R (R Z7593 u28 28) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4467 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1393,(R (R Z5576 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2194,(R Z6829 u28 28),Z2194,Z2194⟩,⟨(R u57 Z3033 57),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z666,Z4972,Z666,Z666⟩,⟨Z1642,Z5673,Z1642,Z1642⟩,⟨Z2408,(R (R Z6999 u28 28) u52 52),Z2408,Z2408⟩,Z3385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,(R Z5136 u84 84),Z942,Z942⟩,⟨(R u40 Z1825 40),Z5800,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2665,Z7346,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u22 Z1197 22),(R (R Z5472 u63 63) u127 127),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u71 Z2016 71),(R Z6493 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2858,(R Z7651 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R Z518 u12 12),Z4562,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1470,Z5604,Z1470,Z1470⟩,⟨(R Z2239 u108 108),Z6856,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3119 u122 122),(R Z7821 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4991,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5702,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,(R Z7097 u28 28),Z2467,Z2467⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R Z5163 u84 84),Z1049,Z1049⟩,⟨Z1871,Z5844,Z1871,Z1871⟩,⟨Z2719,(R Z7440 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4111,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5509,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u40 Z2052 40),Z6607,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2913,(R Z7703 u52 52),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4690 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u22 Z1520 22) 62),Z5633,(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨(R Z2268 u12 12),Z6888,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z746 71),(R (R Z5011 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,Z5723,Z1738,Z1738⟩,⟨(R u57 Z2518 57),(R Z7198 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3778,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u22 (R Z1099 u18 18) 22),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u22 (R Z1099 u18 18) 22),(R u22 (R Z1099 u18 18) 22)⟩,⟨(R u40 Z1928 40),(R (R Z5862 u63 63) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2771 u125 125),Z7487,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4342,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5540,Z1373,Z1373⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6757,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2948 57),(R Z7738 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z628,(R Z4911 u84 84),Z628,Z628⟩,⟨Z1600,Z5653,Z1600,Z1600⟩,⟨(R u62 Z2362 62),Z6923,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3339⟩,⟨⟨(R u76 Z795 76),Z5037,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1758,(R (R Z5749 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2598,(R Z7250 u28 28),Z2598,Z2598⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5113 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z5779,Z1805,Z1805⟩,⟨Z2651,Z7298,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5454,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u104 104),Z6099,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2828,Z7598,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z479 76),Z4487,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),(R (R Z5585 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2207,(R Z6835 u108 108),Z2207,Z2207⟩,⟨(R u121 Z3048 121),(R (R Z7768 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z677,(R (R Z4978 u63 63) u127 127),Z677,Z677⟩,⟨Z1652,Z5678,Z1652,Z1652⟩,⟨(R Z2426 u63 63),Z7021,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5142 u84 84),Z961,Z961⟩,⟨Z1833,Z5807,Z1833,Z1833⟩,⟨Z2697,(R (R Z7360 u28 28) u52 52),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z330 71),Z3876,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1228,Z5479,Z1228,Z1228⟩,⟨(R u71 Z2022 71),Z6503,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2873 u127 127),(R Z7671 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4586 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1485,Z5608,Z1485,Z1485⟩,⟨Z2244,Z6863,Z2244,Z2244⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7831,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4998,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5706 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z7128 u28 28),Z2484,Z2484⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3732,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1070 u69 69) u86 86),(R Z5174 u84 84),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨(R Z1897 u45 45),(R (R Z5849 u63 63) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2741,(R Z7446 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z362 71),(R Z4142 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5515,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u40 Z2056 40),Z6713,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2926,(R Z7714 u108 108),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z589 76),Z4711,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1558,(R (R Z5637 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u109 Z2330 109),Z6892,(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R u126 Z3304 126)⟩,⟨⟨Z758,Z5016,Z758,Z758⟩,⟨Z1743,Z5735,Z1743,Z1743⟩,⟨(R u121 Z2542 121),(R Z7217 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3510⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3784,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z5424,Z1129,Z1129⟩,⟨(R u40 Z1937 40),(R (R Z5868 u63 63) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2780 62),(R Z7576 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4358,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5547,Z1377,Z1377⟩,⟨Z2151,(R Z6775 u108 108),Z2151,Z2151⟩,⟨(R u121 Z2961 121),(R Z7742 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z637,(R (R (R Z4920 u63 63) u84 84) u127 127),Z637,Z637⟩,⟨(R Z1604 u127 127),Z5658,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2368 62),(R Z6942 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3353⟩,⟨⟨Z799,(R (R Z5041 u63 63) u127 127),Z799,Z799⟩,⟨Z1762,Z5754,Z1762,Z1762⟩,⟨(R Z2607 u122 122),(R Z7256 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z804,Z5052,Z804,Z804⟩,⟨Z1787,(R (R Z5760 u63 63) u127 127),Z1787,Z1787⟩,⟨(R Z2634 u52 52),Z7262,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨(R u7 Z1141 7),Z5436,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,Z6029,Z1955,Z1955⟩,⟨(R u62 Z2789 62),Z7585,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4411,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1385,(R (R Z5558 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2167,Z6810,Z2167,Z2167⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7751 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z652,Z4959,Z652,Z652⟩,⟨(R (R Z1628 u28 28) u64 64),Z5665,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),(R Z6969 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5125 u84 84),Z917,Z917⟩,⟨Z1816,(R (R Z5785 u63 63) u127 127),Z1816,Z1816⟩,⟨Z2658,(R Z7322 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),Z3859,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5463 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6319,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2849 u63 63),(R Z7614 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4514,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5593,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2232,(R Z6842 u28 28),Z2232,Z2232⟩,⟨Z3071,(R Z7791 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z693,Z4984,Z693,Z693⟩,⟨(R Z1658 u94 94),Z5691,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u109 Z2438 109),Z7044,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5148 u84 84),Z969,Z969⟩,⟨Z1860,(R (R Z5815 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2706,(R Z7392 u108 108),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z335 7),(R Z3903 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),Z5492,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u40 Z2041 40),(R Z6527 u52 52),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2878,(R Z7691 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z535,(R (R Z4618 u63 63) u127 127),Z535,Z535⟩,⟨(R (R Z1497 u94 94) u125 125),Z5614,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2253,(R Z6878 u108 108),Z2253,Z2253⟩,⟨(R u62 Z3191 62),(R Z7850 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z725 7),Z5003,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5713,Z1712,Z1712⟩,⟨(R Z2504 u104 104),Z7173,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1078 22),(R Z5180 u84 84),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u109 Z1905 109),Z5854,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2758,Z7458,Z2758,Z2758⟩⟩,⟨⟨(R Z386 u104 104),(R Z4167 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1341,(R (R Z5520 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6727 u108 108),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2938 57),(R (R Z7728 u52 52) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z4727 u63 63) u127 127),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1578 u63 63),Z5644,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6898,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3319⟩,⟨⟨Z782,Z5022,Z782,Z782⟩,⟨Z1751,Z5740,Z1751,Z1751⟩,⟨(R u121 Z2551 121),Z7240,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5095 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1792,Z5771,Z1792,Z1792⟩,⟨Z2643,(R Z7276 u52 52),Z2643,Z2643⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨(R u7 Z1148 7),Z5444,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z6051,Z1968,Z1968⟩,⟨(R u126 Z2803 126),(R Z7589 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4441,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1390,Z5570,Z1390,Z1390⟩,⟨(R Z2187 u122 122),Z6820,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),(R (R Z7757 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,Z4966,Z657,Z657⟩,⟨Z1638,Z5669,Z1638,Z1638⟩,⟨(R u126 Z2393 126),(R Z6993 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z5131 u84 84),Z935,Z935⟩,⟨Z1820,Z5796,Z1820,Z1820⟩,⟨Z2662,(R Z7341 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z319 71),Z3863,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,Z5469,Z1191,Z1191⟩,⟨(R u7 Z1995 7),Z6419,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2854,(R (R Z7648 u28 28) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R Z514 u12 12),Z4546,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,Z5598,Z1461,Z1461⟩,⟨(R Z2236 u108 108),(R Z6852 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7802,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4988,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5697 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u40 Z2459 40),(R Z7072 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3430⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3713,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5155 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z1868 u108 108),Z5841,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2716 u84 84),(R Z7434 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),Z4086,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5505 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u40 Z2046 40),(R (R Z6555 u28 28) u108 108),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2908,(R Z7696 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z575 76),Z4666,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 Z1510 62),Z5622,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2264 u12 12),Z6884,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z740 71),Z5008,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z5719,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z7186 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3498⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u22 Z1092 22),(R Z5188 u84 84),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R Z1920 u69 69),(R (R Z5859 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2767 u125 125),(R Z7472 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4327,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5536,Z1369,Z1369⟩,⟨(R u121 Z2123 121),(R Z6754 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2943 57),(R Z7734 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4908 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1584,(R (R Z5649 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R u109 Z2347 109) u125 125),Z6908,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3333⟩,⟨⟨Z788,Z5027,Z788,Z788⟩,⟨Z1755,(R (R Z5746 u63 63) u127 127),Z1755,Z1755⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7246 u52 52),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z5104 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z5776,Z1797,Z1797⟩,⟨Z2647,(R Z7289 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3828,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u71 Z1163 71),Z5450,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u104 104),Z6075,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2815 126),(R Z7594 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z473,Z4478,Z473,Z473⟩,⟨(R u90 Z1421 90),Z5579,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2196,Z6830,Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R (R Z7765 u28 28) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z667,Z4973,Z667,Z667⟩,⟨Z1649,Z5674,Z1649,Z1649⟩,⟨(R (R Z2422 u45 45) u63 63),(R Z7000 u28 28),(R (R Z2422 u45 45) u63 63),(R (R Z2422 u45 45) u63 63)⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z943,(R (R (R Z5137 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨Z1827,(R (R Z5801 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2693,(R Z7349 u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z327 71),Z3873,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,Z5474,Z1200,Z1200⟩,⟨(R u71 Z2018 71),(R Z6495 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,(R Z7656 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨Z1471,Z5605,Z1471,Z1471⟩,⟨(R Z2240 u108 108),(R Z6859 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7822,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4992,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5703,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u40 Z2469 40),(R Z7116 u52 52),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3446⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3726,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1060,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1060,Z1060⟩,⟨(R Z1893 u45 45),(R (R Z5846 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2729,Z7441,Z2729,Z2729⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4117 u63 63) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u121 Z1276 121),Z5510,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u40 Z2053 40),(R Z6615 u108 108),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2917,(R Z7708 u108 108),Z2917,Z2917⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4691 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6889,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z748 71),Z5012,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R (R Z5724 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2535 121),Z7199,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3780,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u22 Z1100 22),Z5418,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1931,Z5863,Z1931,Z1931⟩,⟨Z2772,(R Z7488 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z422 65),Z4343,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R (R Z5541 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2136,(R Z6760 u108 108),Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R (R Z7739 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z631,(R Z4914 u84 84),Z631,Z631⟩,⟨(R Z1601 u127 127),Z5654,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2364 62),(R Z6928 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3341⟩,⟨⟨(R u76 Z796 76),Z5038,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1759,Z5750,Z1759,Z1759⟩,⟨(R u82 Z2599 82),(R (R Z7253 u28 28) u108 108),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,Z5780,Z1808,Z1808⟩,⟨Z2652,Z7300,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),Z3835,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5457,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6127,Z1977,Z1977⟩,⟨Z2829,Z7599,Z2829,Z2829⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4506,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1427,(R (R Z5586 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2212,Z6838,Z2212,Z2212⟩,⟨(R u121 Z3058 121),(R Z7772 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z679,Z4979,Z679,Z679⟩,⟨(R Z1653 u94 94),(R (R Z5679 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u109 Z2428 109),(R Z7031 u108 108),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5144 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1836 40),(R (R Z5810 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2698,Z7367,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z331 71),Z3877,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5480 u63 63) u127 127),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u71 Z2023 71),Z6507,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2874,(R (R Z7683 u52 52) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z525 76),Z4594,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1487,Z5610,Z1487,Z1487⟩,⟨Z2245,(R Z6865 u108 108),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7832 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4999,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2490,(R Z7143 u52 52),Z2490,Z2490⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z5175 u84 84),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u109 Z1899 109),Z5850,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2744,(R (R Z7449 u28 28) u108 108),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z363 71),(R Z4146 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5516,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨(R Z2927 u104 104),Z7715,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4717 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1559,Z5639,Z1559,Z1559⟩,⟨(R u109 Z2332 109),Z6893,(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z761,Z5017,Z761,Z761⟩,⟨Z1744,Z5736,Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z7229,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z1939 40),Z5869,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u62 (R u22 Z2781 22) 62),(R Z7578 u28 28),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4359,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5548,Z1378,Z1378⟩,⟨Z2157,(R Z6783 u28 28),Z2157,Z2157⟩,⟨(R u121 Z2962 121),(R (R Z7744 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u109 Z638 109),Z4953,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1605 u127 127),Z5659,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6945,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3355⟩,⟨⟨Z800,Z5043,Z800,Z800⟩,⟨Z1763,Z5755,Z1763,Z1763⟩,⟨Z2613,Z7257,Z2613,Z2613⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,(R (R Z5053 u63 63) u127 127),Z808,Z808⟩,⟨Z1788,Z5768,Z1788,Z1788⟩,⟨(R Z2635 u52 52),(R Z7263 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u22 Z267 22),Z3820,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1143 7),Z5437,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1956,Z6031,Z1956,Z1956⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z7586 u52 52),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4419 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1386,Z5566,Z1386,Z1386⟩,⟨(R (R Z2183 u108 108) u122 122),Z6811,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7752 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z653,Z4960,Z653,Z653⟩,⟨(R (R Z1629 u28 28) u64 64),Z5666,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6982 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R (R Z5126 u63 63) u84 84) u127 127),Z922,Z922⟩,⟨Z1817,Z5786,Z1817,Z1817⟩,⟨Z2659,(R Z7333 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),Z3860,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u22 Z1183 22),Z5466,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u7 Z1990 7),Z6407,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u63 63),(R Z7621 u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z493,Z4526,Z493,Z493⟩,⟨(R u76 Z1439 76),Z5594,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2233,(R (R Z6844 u28 28) u108 108),Z2233,Z2233⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7792 u52 52) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4985,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,(R (R Z5692 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u109 Z2440 109),(R Z7058 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3425⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3708,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z976,(R Z5150 u84 84),Z976,Z976⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5816 u63 63) u127 127),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2709,(R (R Z7393 u52 52) u108 108),Z2709,Z2709⟩⟩,⟨⟨(R u7 Z336 7),Z3915,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z5493 u63 63) u127 127),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u40 Z2042 40),Z6529,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2888 40),(R (R Z7693 u28 28) u108 108),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z545,(R (R Z4619 u63 63) u127 127),Z545,Z545⟩,⟨(R (R Z1498 u94 94) u125 125),Z5615,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2254,(R (R Z6879 u52 52) u108 108),Z2254,Z2254⟩,⟨(R u62 Z3192 62),(R (R Z7851 u52 52) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z733 71),Z5005,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,Z5714,Z1723,Z1723⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7178 u28 28),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1079 22),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1909,(R (R Z5856 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2761,(R Z7459 u52 52),Z2761,Z2761⟩⟩,⟨⟨Z387,(R Z4178 u84 84),Z387,Z387⟩,⟨Z1358,(R (R Z5531 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R Z6729 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),(R Z7729 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z4730 u63 63) u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1580,(R (R Z5646 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6899 u52 52),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3324⟩,⟨⟨(R Z783 u12 12),Z5023,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,Z5741,Z1752,Z1752⟩,⟨Z2560,Z7241,Z2560,Z2560⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5100 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1793,Z5772,Z1793,Z1793⟩,⟨Z2644,(R Z7281 u52 52),Z2644,Z2644⟩⟩,⟨⟨Z291,Z3824,Z291,Z291⟩,⟨(R u7 Z1149 7),Z5445,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z6059,Z1969,Z1969⟩,⟨(R u126 Z2806 126),(R Z7590 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4443,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1391,(R (R Z5571 u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R Z2188 u108 108) u122 122),Z6821,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u57 Z3022 57),(R Z7758 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,Z4967,Z663,Z663⟩,⟨Z1640,Z5670,Z1640,Z1640⟩,⟨(R u126 Z2394 126),(R Z6995 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5133 u84 84),Z938,Z938⟩,⟨Z1822,Z5798,Z1822,Z1822⟩,⟨Z2663,Z7342,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u22 Z1193 22),Z5470,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u7 Z1996 7),(R Z6443 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,(R Z7649 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4550 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1464,Z5601,Z1464,Z1464⟩,⟨(R Z2237 u108 108),Z6853,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3102,(R (R Z7813 u52 52) u108 108),Z3102,Z3102⟩⟩,⟨⟨(R Z704 u94 94),Z4989,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1675 1),Z5698,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2461,Z7073,Z2461,Z2461⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5842 u63 63) u127 127),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2717 u84 84),Z7436,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4093,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5507 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u40 Z2047 40),(R Z6565 u28 28),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2909,(R Z7701 u108 108),Z2909,Z2909⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4670 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R (R Z5624 u63 63) u127 127),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨(R Z2266 u12 12),Z6885,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z742 71),Z5009,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z5721,Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R Z7192 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3500⟩⟩,⟨⟨⟨Z164,Z3775,Z164,Z164⟩,⟨(R u22 (R Z1097 u18 18) 22),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u22 (R Z1097 u18 18) 22),(R u22 (R Z1097 u18 18) 22)⟩,⟨Z1924,Z5860,Z1924,Z1924⟩,⟨(R Z2769 u125 125),(R Z7483 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z5538,Z1370,Z1370⟩,⟨(R u121 Z2125 121),Z6755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),(R Z7735 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4909 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1585,(R (R Z5651 u63 63) u127 127),Z1585,Z1585⟩,⟨Z2348,Z6920,Z2348,Z2348⟩,Z3335⟩,⟨⟨(R u76 Z790 76),(R (R Z5028 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1756,Z5747,Z1756,Z1756⟩,⟨(R u82 Z2590 82),(R Z7248 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5105 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z5777,Z1799,Z1799⟩,⟨Z2648,Z7296,Z2648,Z2648⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3829,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u71 Z1165 71),Z5452,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u104 104),(R Z6087 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2825,(R (R Z7595 u28 28) u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u90 Z476 90),Z4485,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5580 u63 63) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2198,Z6831,Z2198,Z2198⟩,⟨(R u121 Z3046 121),(R (R Z7766 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z675,Z4975,Z675,Z675⟩,⟨Z1650,Z5676,Z1650,Z1650⟩,⟨(R Z2423 u45 45),(R Z7005 u108 108),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R Z5138 u84 84),Z954,Z954⟩,⟨(R u40 Z1829 40),Z5803,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2694,(R Z7353 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),Z3874,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1207,Z5475,Z1207,Z1207⟩,⟨(R u71 Z2019 71),Z6497,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,Z7657,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z520 76),Z4575,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1472,Z5606,Z1472,Z1472⟩,⟨Z2241,Z6860,Z2241,Z2241⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7828 u52 52) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z713 7),Z4993,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R (R Z5704 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u40 Z2472 40),(R Z7118 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3449⟩⟩,⟨⟨⟨Z88,Z3727,Z88,Z88⟩,⟨Z1064,(R Z5172 u84 84),Z1064,Z1064⟩,⟨Z1894,Z5847,Z1894,Z1894⟩,⟨Z2735,Z7443,Z2735,Z2735⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4118 u63 63) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 Z1277 121),Z5511,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u40 Z2054 40),Z6619,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2922,Z7709,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4706 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1554,Z5635,Z1554,Z1554⟩,⟨(R u109 Z2325 109),Z6890,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z749 71),Z5014,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5732,Z1740,Z1740⟩,⟨(R u121 Z2538 121),(R Z7200 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3782,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u22 (R Z1101 u18 18) 22),Z5419,(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨(R u40 Z1935 40),(R (R Z5865 u63 63) u127 127),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u62 Z2774 62),Z7567,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4347,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5544,Z1375,Z1375⟩,⟨Z2141,Z6761,Z2141,Z2141⟩,⟨(R u121 Z2956 121),(R Z7740 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4917 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1602 u127 127),Z5656,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2365 62),(R Z6936 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3351⟩,⟨⟨(R u76 Z797 76),Z5039,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1760,(R (R Z5751 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u82 Z2602 82),(R Z7254 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5117 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1813,(R (R Z5782 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2655,(R Z7303 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),Z3840,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5458,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6191,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2838,(R Z7601 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4509 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),Z5588,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2226,(R Z6839 u28 28),Z2226,Z2226⟩,⟨(R u121 Z3059 121),(R Z7778 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,Z4980,Z680,Z680⟩,⟨(R Z1654 u94 94),Z5687,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u109 Z2429 109),(R (R Z7032 u52 52) u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5145 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1847,Z5811,Z1847,Z1847⟩,⟨Z2700,(R Z7379 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z332 71),Z3878,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u86 86),Z5488,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R Z2024 u104 104),Z6511,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2875 u127 127),(R Z7688 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z526 76),Z4595,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1490,Z5611,Z1490,Z1490⟩,⟨Z2247,Z6866,Z2247,Z2247⟩,⟨(R u62 Z3181 62),(R (R Z7838 u52 52) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z720 7),Z5000,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5710,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7154 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3753,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u69 69) u86 86),(R Z5176 u84 84),(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,⟨Z1900,(R (R Z5851 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2748,(R (R Z7451 u28 28) u52 52),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z365 71),(R Z4150 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5517,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u57 Z2086 57),(R Z6721 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2928 u104 104),(R Z7716 u52 52),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z4719 u63 63) u127 127),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1564,Z5640,Z1564,Z1564⟩,⟨(R u109 Z2334 109),Z6894,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z774,Z5018,Z774,Z774⟩,⟨Z1746,(R (R Z5737 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z7236 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5431,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1942,(R (R Z5870 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u62 Z2783 62),Z7580,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4366 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5549,Z1379,Z1379⟩,⟨Z2159,Z6786,Z2159,Z2159⟩,⟨(R u121 Z2963 121),(R (R Z7746 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4954,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1606,Z5661,Z1606,Z1606⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6960,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3357⟩,⟨⟨(R u76 Z801 76),(R (R Z5046 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1764,Z5757,Z1764,Z1764⟩,⟨Z2629,Z7258,Z2629,Z2629⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z5055 u63 63) u127 127),Z811,Z811⟩,⟨Z1790,Z5769,Z1790,Z1790⟩,⟨Z2640,Z7264,Z2640,Z2640⟩⟩,⟨⟨Z269,Z3821,Z269,Z269⟩,⟨(R u7 Z1145 7),Z5440,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,Z6035,Z1957,Z1957⟩,⟨(R u62 (R u22 Z2792 22) 62),Z7587,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4421,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1388,Z5568,Z1388,Z1388⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6814 u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3018,(R Z7753 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z654,Z4964,Z654,Z654⟩,⟨(R (R Z1632 u28 28) u64 64),Z5667,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),(R Z6990 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R Z5127 u84 84),Z924,Z924⟩,⟨Z1818,(R (R Z5787 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2660,Z7336,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,Z5467,Z1187,Z1187⟩,⟨(R u7 Z1992 7),(R Z6409 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u63 63),(R (R Z7628 u52 52) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z505,Z4539,Z505,Z505⟩,⟨Z1447,Z5596,Z1447,Z1447⟩,⟨Z2234,(R (R Z6846 u28 28) u52 52),Z2234,Z2234⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7799 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4986,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),Z5694,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),Z7059,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5153 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5838,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2714 u84 84),(R Z7413 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4062,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u40 Z2043 40),(R Z6539 u28 28),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7694 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4654,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1504 62),(R (R Z5616 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2256,(R Z6880 u108 108),Z2256,Z2256⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z736 71),Z5006,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,Z5715,Z1724,Z1724⟩,⟨(R (R Z2506 u104 104) u108 108),Z7179,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3473⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R u22 Z1080 22),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u109 Z1911 109),Z5857,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2764,(R Z7466 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z5532,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z6741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z7732 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R (R Z4731 u63 63) u127 127),Z599,Z599⟩,⟨Z1581,Z5647,Z1581,Z1581⟩,⟨(R (R u109 Z2345 109) u125 125),Z6900,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3326⟩,⟨⟨(R u76 Z785 76),Z5025,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1753,(R (R Z5742 u63 63) u127 127),Z1753,Z1753⟩,⟨(R Z2581 u52 52),(R Z7244 u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1794,(R (R Z5773 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2645,(R Z7287 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3825,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u71 Z1158 71),Z5447,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u104 104),Z6067,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2809 126),(R Z7591 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4466 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,Z5573,Z1392,Z1392⟩,⟨Z2189,(R Z6825 u108 108),Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R (R Z7763 u28 28) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z665,Z4969,Z665,Z665⟩,⟨Z1641,(R (R Z5671 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2401,(R (R Z6997 u28 28) u108 108),Z2401,Z2401⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5135 u84 84),Z940,Z940⟩,⟨(R u40 Z1823 40),Z5799,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2664,(R Z7343 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u22 Z1195 22),Z5471,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u7 Z1997 7),Z6463,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,(R (R Z7650 u28 28) u52 52),Z2857,Z2857⟩⟩,⟨⟨(R Z517 u12 12),Z4554,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1469,Z5602,Z1469,Z1469⟩,⟨(R Z2238 u108 108),(R Z6854 u52 52),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7814 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z705,(R (R Z4990 u63 63) u127 127),Z705,Z705⟩,⟨(R u65 Z1689 65),(R (R Z5701 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u40 Z2463 40),(R Z7078 u108 108),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3443⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3716,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u22 Z1032 22),(R Z5158 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5843,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2718 u84 84),Z7437,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4095,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5508 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u40 Z2048 40),Z6603,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2911,Z7702,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4689 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 Z1516 62),Z5632,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2267 u12 12),Z6886,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z745 71),Z5010,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z5722,Z1735,Z1735⟩,⟨(R u57 Z2516 57),Z7193,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3501⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3776,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u22 (R Z1098 u18 18) 22),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u22 (R Z1098 u18 18) 22),(R u22 (R Z1098 u18 18) 22)⟩,⟨(R u40 Z1925 40),(R (R Z5861 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2770 u125 125),(R (R Z7484 u52 52) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4334,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5539,Z1372,Z1372⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6756,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2946 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z626,(R Z4910 u84 84),Z626,Z626⟩,⟨Z1590,(R (R Z5652 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u62 Z2360 62),(R Z6922 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩,⟨⟨(R u76 Z791 76),Z5036,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1757,Z5748,Z1757,Z1757⟩,⟨(R u82 Z2596 82),(R Z7249 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5111 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1802,(R (R Z5778 u63 63) u127 127),Z1802,Z1802⟩,⟨Z2649,(R Z7297 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3830,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u71 Z1167 71),(R (R Z5453 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,(R Z6095 u52 52),Z1975,Z1975⟩,⟨Z2826,(R Z7596 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4486,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1424 90),(R (R Z5583 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2200,Z6832,Z2200,Z2200⟩,⟨(R u121 Z3047 121),(R Z7767 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z676,Z4977,Z676,Z676⟩,⟨Z1651,Z5677,Z1651,Z1651⟩,⟨(R (R Z2425 u45 45) u63 63),Z7006,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5141 u84 84),Z958,Z958⟩,⟨(R u40 Z1831 40),(R (R Z5806 u63 63) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2695,(R Z7354 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z329 71),Z3875,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,Z5478,Z1217,Z1217⟩,⟨(R u71 Z2021 71),Z6499,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2872 u127 127),Z7659,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z522 76),Z4582,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1484,(R (R Z5607 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2243,(R Z6861 u52 52),Z2243,Z2243⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7829 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z714 7),Z4995,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5705,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),(R Z7126 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3729,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R Z5173 u84 84),Z1067,Z1067⟩,⟨(R Z1895 u45 45),Z5848,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2740,(R Z7444 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4119 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u40 Z2055 40),Z6627,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2925 u104 104),(R Z7710 u52 52),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4707 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1555,Z5636,Z1555,Z1555⟩,⟨(R u109 Z2326 109),(R Z6891 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z751 71),Z5015,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z5734,Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z7216,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3783,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u22 (R Z1102 u18 18) 22),Z5421,(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨(R u40 Z1936 40),(R (R Z5867 u63 63) u127 127),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u62 Z2777 62),(R Z7568 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5545,Z1376,Z1376⟩,⟨Z2147,Z6772,Z2147,Z2147⟩,⟨(R u121 Z2957 121),(R Z7741 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4919 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1603 u127 127),Z5657,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2367 62),Z6937,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3352⟩,⟨⟨Z798,Z5040,Z798,Z798⟩,⟨Z1761,(R (R Z5752 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u82 Z2605 82),(R (R Z7255 u28 28) u52 52),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5120 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1814,Z5783,Z1814,Z1814⟩,⟨Z2656,Z7304,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),Z3854,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z5461,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6203,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2847 u63 63),(R Z7603 u52 52),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4510 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5589,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2228,(R Z6840 u28 28),Z2228,Z2228⟩,⟨(R u121 Z3060 121),Z7779,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,Z4981,Z683,Z683⟩,⟨(R Z1655 u94 94),Z5688,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u109 Z2431 109),(R Z7033 u108 108),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z5146 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1848,(R (R Z5813 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2703,Z7380,Z2703,Z2703⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3879,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5489,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u40 Z2033 40),(R Z6519 u108 108),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2876 u127 127),(R Z7689 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z529 76),Z4602,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5612,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2248,(R Z6867 u52 52),Z2248,Z2248⟩,⟨(R u62 Z3182 62),(R Z7842 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5001 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5711,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7168 u52 52) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u69 69) u86 86),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R u109 Z1902 109),(R (R Z5852 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2755,(R Z7452 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z366 71),(R Z4154 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5518,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u57 Z2099 57),Z6722,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2929 u104 104),Z7717,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4722,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1574,Z5641,Z1574,Z1574⟩,⟨(R u109 Z2336 109),Z6895,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z779 u12 12),Z5019,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨(R u121 Z2548 121),(R Z7238 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5432,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1943,(R (R Z5871 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u62 Z2786 62),Z7581,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z436,(R (R Z4367 u63 63) u127 127),Z436,Z436⟩,⟨Z1381,(R (R Z5550 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2161,Z6807,Z2161,Z2161⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7747 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u109 Z644 109),Z4955,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1614,(R (R Z5662 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6961 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3359⟩,⟨⟨(R u76 Z802 76),(R (R Z5050 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,Z5758,Z1765,Z1765⟩,⟨Z2632,Z7259,Z2632,Z2632⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40068 ok40068)
