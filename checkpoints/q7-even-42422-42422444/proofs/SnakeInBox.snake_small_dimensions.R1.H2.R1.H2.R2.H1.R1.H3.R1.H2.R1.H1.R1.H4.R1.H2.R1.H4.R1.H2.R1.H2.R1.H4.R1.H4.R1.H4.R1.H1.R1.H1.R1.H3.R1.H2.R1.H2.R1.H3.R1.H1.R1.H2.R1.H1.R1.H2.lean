import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25272 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13691347020) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 963870384271835190) (lf 12416508069) (lf 12416508069)) (node (lf 5167996997) (lf 1130496975025029142) (lf 5167996997) (lf 5167996997)) (node (lf 2056411) (lf 765699902281170976) (lf 2056411) (lf 2056411))) (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 16643981370) (lf 16040452263) (lf 16040452263)) (node (lf 14430150857) (lf 134702523875376) (lf 14430150857) (lf 14430150857)) (node (lf 3211569) (lf 1044942878038360132) (lf 3211569) (lf 3211569))) (node (node (lf 14429905047) (lf 8264961094718503436332) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 9150539935839179931724) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 8781370829800298774536) (lf 6913040483) (lf 6913040483)) (lf 3228009)) (node (node (lf 1318945) (lf 8486367063997741006900) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 14630600794) (lf 15235326147) (lf 15235326147)) (node (lf 876589) (lf 828747003763834900) (lf 876589) (lf 876589)) (lf 1008905281906409524))) (node (node (node (lf 1335443) (lf 119855828156506) (lf 1335443) (lf 1335443)) (node (lf 15637815433) (lf 1116992771602710582) (lf 15637815433) (lf 15637815433)) (node (lf 130856783569098) (lf 1130500273828397082) (lf 130856783569098) (lf 130856783569098)) (node (lf 17248821441) (lf 8781559994178788212768) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456909) (lf 8486367050803601473564) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8043735284817523802176) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 134705074077790) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522875) (lf 1044942872669372484) (lf 3522875) (lf 3522875))) (node (node (lf 1515669) (lf 112161729380396) (lf 1515669) (lf 1515669)) (node (lf 1414164371814563866) (lf 13691076684) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128108474425541) (lf 1071957875511640072) (lf 128108474425541) (lf 128108474425541)) (lf 3506553)) (node (node (lf 2617548835) (lf 954862085505450036) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 136354743648356) (lf 125907571875973) (lf 125907571875973)) (node (lf 679987) (lf 7010456384819777716246) (lf 679987) (lf 679987)) (lf 1035927978913873974))) (node (node (node (lf 11074084997) (lf 9329164394) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 1035940071326974010) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134467) (lf 1130514567882424352) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 8486457122796149047324) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 123158187999296) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832853205) (lf 1103509465611436106) (lf 14832853205) (lf 14832853205)) (lf 3244363)) (node (node (lf 18143888236565) (lf 126455380754476) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 9150611997831264501844) (lf 8523341883) (lf 8523341883)) (node (lf 108203214755541699262988326) (lf 828744804203675660) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 900805696441352220)) (node (node (lf 10773348927598900822020) (lf 136351522422836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1468229558448218178) (lf 1103472077786349576) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9224480056518695862450) (lf 1044936278686892054) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136348770959418))) (node (node (node (lf 17717329929) (lf 7084360458003596869660) (lf 17717329929) (lf 17717329929)) (node (lf 97318390243469) (lf 14630469690) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832803989) (lf 1130507971215212582) (lf 14832803989) (lf 14832803989)) (node (lf 3490077) (lf 828759099868315690) (lf 3490077) (lf 3490077))) (node (node (lf 117110136283283) (lf 125354795368476) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 8265105225299742343240) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087639) (lf 828744803935240200) (lf 6376087639) (lf 6376087639)) (lf 3359067)) (node (node (lf 6936696433977169445004) (lf 864790088797077556) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691323553) (lf 125358687682646) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638257893) (lf 828752500785184780) (lf 15638257893) (lf 15638257893)) (lf 819749699509993516)) (node (node (lf 125906229436549) (lf 8486367065097252634678) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1130491476795719692) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 7453250302382673575962) (lf 16712130791) (lf 16712130791)) (lf 918844284206678088)))) (node (node (node (node (lf 1161964990027153412) (lf 14228185172) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11879637129) (lf 9150593966940080570422) (lf 11879637129) (lf 11879637129)) (node (lf 630797) (lf 138001058545686) (lf 630797) (lf 630797)) (node (lf 2105589) (lf 101165807747104) (lf 2105589) (lf 2105589))) (node (node (lf 1187979) (lf 954848888547131420) (lf 1187979) (lf 1187979)) (node (lf 167130062790700) (lf 8043681241621995257920) (lf 167130062790700) (lf 167130062790700)) (node (lf 16711868617) (lf 138000521019440) (lf 16711868617) (lf 16711868617)) (node (lf 3391797) (lf 127555697705030) (lf 3391797) (lf 3391797))) (node (node (lf 10134659209) (lf 954857684640153644) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 8265123241897275113548) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 747672309632122888) (lf 15369789635) (lf 15369789635)) (lf 3285391)) (node (node (lf 53330676293661) (lf 864790092957876276) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1026943867457142880) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 7010483405318030360596) (lf 1957999) (lf 1957999)) (lf 12080734260))) (node (node (node (lf 1089541) (lf 1117015861950873696) (lf 1089541) (lf 1089541)) (node (lf 1044931881714614408) (lf 981890277923356730) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 22549364812) (lf 1130514567479771162) (lf 22549364812) (lf 22549364812)) (node (lf 3219847) (lf 828759099465662500) (lf 3219847) (lf 3219847))) (node (node (lf 792721505079361672) (lf 864776898818342940) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959873587) (lf 116561118134336) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 134706147819630) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440961) (lf 1044957166320730182) (lf 3440961) (lf 3440961))) (node (node (lf 1515657) (lf 954857686116761644) (lf 1515657) (lf 1515657)) (node (lf 12953559197) (lf 1117004866230616140) (lf 12953559197) (lf 12953559197)) (node (lf 9003056068993060733092) (lf 8781505937789120135176) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3416479)) (node (node (lf 11476967587) (lf 981883683269722164) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 15436071014) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007267) (lf 720658408449245206) (lf 2007267) (lf 2007267)) (lf 1116992772206690358))) (node (node (node (lf 11074183301) (lf 1138814) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 112158642372666) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 1130494776941264932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 8412679153700431380508) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 9150611986836148224064) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101304989) (lf 1130534363252768862) (lf 15101304989) (lf 15101304989)) (lf 3244369)) (node (node (lf 1279039888305635348) (lf 136350985551916) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12886466734) (lf 1117009263874359380) (lf 12886466734) (lf 12886466734)) (node (lf 1108013067185963174) (lf 8781325796003048243212) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 954848892238331932)) (node (node (lf 15369281699) (lf 954863182198292534) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 134702523547656) (lf 4899528773) (lf 4899528773)) (node (lf 2007221) (lf 8191210135125922136086) (lf 2007221) (lf 2007221)) (lf 954868683179196480))) (node (node (node (lf 1155211) (lf 8043591149838238384156) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1117015860944044090) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 1130525563401519142) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 7231979454286396899370) (lf 3227941) (lf 3227941))) (node (node (lf 12147925125) (lf 1035913684658733084) (lf 12147925125) (lf 12147925125)) (node (lf 105015642742935) (lf 119860189937736) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973774) (lf 8559964864919107715080) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3539291)) (node (node (lf 8117414155484147122316) (lf 1008905279020417076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 1035945570495938646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241481) (lf 8560054939110678544396) (lf 15638241481) (lf 15638241481)) (lf 94567328989228)) (node (node (lf 161631833481250) (lf 8265042165009354391606) (lf 161631833481250) (lf 161631833481250)) (node (lf 1486246157188948034) (lf 134702523580428) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 16577781943) (lf 1044936278955327514) (lf 16577781943) (lf 16577781943)) (lf 981894678989979720)))) (node (node (node (node (lf 1335429) (lf 1008923973335646294) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 1026920779055136822) (lf 12416589989) (lf 12416589989)) (node (lf 121509793800333) (lf 1130514567211335702) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007229) (lf 1071957877122252832) (lf 2007229) (lf 2007229))) (node (node (lf 1433739) (lf 1116978477548388380) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 7822338327135587500096) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852233) (lf 1130534360165761072) (lf 16711852233) (lf 16711852233)) (node (lf 3359031) (lf 1071978769453793374) (lf 3359031) (lf 3359031))) (node (node (lf 12416458903) (lf 7822284272944942678060) (lf 12416458903) (lf 12416458903)) (node (lf 16711622837) (lf 123158993305676) (lf 16711622837) (lf 16711622837)) (node (lf 1035953273856082082) (lf 828755799051681800) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424627)) (node (node (lf 15100813469) (lf 8265060178308352278580) (lf 15100813469) (lf 15100813469)) (node (lf 97926681079912863791333380) (lf 126458870415456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040706222) (lf 101165002440724) (lf 16040706222) (lf 16040706222)) (lf 100064886734902))) (node (node (node (lf 4630585349) (lf 126453166194790) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 105560230330426) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1130493677161185312) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 1044936279626416164) (lf 3318163) (lf 3318163))) (node (node (lf 3422724115) (lf 7896125283639350624284) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 117660629778496) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 1130525565012131902) (lf 122610245001371) (lf 122610245001371)) (lf 3342661)) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 57731273482311) (lf 999873890375745544) (lf 57731273482311) (lf 57731273482311)) (lf 3441023)) (node (node (lf 12013887651) (lf 1008905281033994292) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 136347898544234) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651)) (lf 109960223064122))) (node (node (node (lf 1122439) (lf 8264916049926136627228) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 1117009263874179130) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647124) (lf 134701180829732) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195157) (lf 7231979452087373643814) (lf 3195157) (lf 3195157))) (node (node (lf 46732801122309) (lf 981870489130188828) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424645268) (lf 12885770304) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 88521223397525) (lf 7822239241346715402292) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 1117009264277127252) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 693631313126834188) (lf 66527500755045) (lf 66527500755045)) (lf 1026906486276390940)) (node (node (lf 11611185285) (lf 100062672142390) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 1103489669972656136) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147479) (lf 8560289131788860375062) (lf 8121147479) (lf 8121147479)) (lf 1035933476472012864))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1117018059967332410) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 1130500274902138922) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211559) (lf 999900284157935664) (lf 3211559) (lf 3211559))) (node (node (lf 117110136348821) (lf 10470015004) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 8486529204579442917448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177982670) (lf 6125039683181291503624) (lf 122610177982670) (lf 122610177982670)) (lf 3440993)) (node (node (lf 516129) (lf 98964502691892) (lf 516129) (lf 516129)) (node (lf 9445602263833815416992) (lf 1117010363788755030) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449960491) (lf 101164465569804) (lf 7449960491) (lf 7449960491)) (lf 819754097288069172)) (node (node (lf 12282290339) (lf 112162400469046) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 1130531059214909452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161192) (lf 999883785980395546) (lf 206716307161192) (lf 206716307161192)) (lf 1035937874518523976)))) (node (node (node (node (lf 1597575) (lf 1117010364392734806) (lf 1597575) (lf 1597575)) (node (lf 15637880997) (lf 12214681654) (lf 15637880997) (lf 15637880997)) (node (lf 120960037978252) (lf 1130491477735243802) (lf 120960037978252) (lf 120960037978252)) (node (lf 1720444884563640382) (lf 8781505950983259668512) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695919) (lf 7822284264148849655836) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 8486421113790339317824) (lf 106114751766673) (lf 106114751766673)) (node (lf 2040033) (lf 16443179078) (lf 2040033) (lf 2040033)) (node (lf 3359035) (lf 999903577189695550) (lf 3359035) (lf 3359035))) (node (node (lf 10805747849) (lf 105564659515436) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 9150611993433217990732) (lf 2039993) (lf 2039993)) (node (lf 7047258149) (lf 101164197134344) (lf 7047258149) (lf 7047258149)) (lf 3408249)) (node (node (lf 15100813457) (lf 918833288486420532) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311491) (lf 1117015861346893920) (lf 125907840311491) (lf 125907840311491)) (node (lf 974931) (lf 882786895523250196) (lf 974931) (lf 974931)) (lf 954863185621057590))) (node (node (node (lf 2483200005) (lf 1117019160754192486) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965354539) (lf 954875276826345530) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14698586323) (lf 1130500274231050272) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 1071946878650204196) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 119859653066816) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9224371956933029609626) (lf 134705073340486) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293511)) (node (node (lf 119857237680266) (lf 1008900882987483180) (lf 119857237680266) (lf 119857237680266)) (node (lf 4362592311) (lf 9150593983432754987092) (lf 4362592311) (lf 4362592311)) (node (lf 56631493189671) (lf 828743704692031500) (lf 56631493189671) (lf 56631493189671)) (lf 774704907143184412)) (node (node (lf 55528894275619) (lf 1026919679543509044) (lf 55528894275619) (lf 55528894275619)) (node (lf 56629748359235) (lf 1130485978969063432) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056371) (lf 855785094336987158) (lf 2056371) (lf 2056371)) (lf 126453166161978))) (node (node (node (lf 17716813828) (lf 94568469331996) (lf 17716813828) (lf 17716813828)) (node (lf 103915728511147) (lf 14362001466) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916741) (lf 1130496976098770982) (lf 14295916741) (lf 14295916741)) (node (lf 3211543) (lf 909818389160575014) (lf 3211543) (lf 3211543))) (node (node (lf 12147925139) (lf 123155772080156) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503578662) (lf 112163608428616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 5903633718300100444168) (lf 69825498701911) (lf 69825498701911)) (lf 3359063)) (node (node (lf 103914386186381) (lf 819754095341912116) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926222913568) (lf 8412724221582542372950) (lf 175926222913568) (lf 175926222913568)) (node (lf 1621353597059760200) (lf 7010483400919983849484) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 10470121500)) (node (node (lf 15369281669) (lf 7822284278442500816950) (lf 15369281669) (lf 15369281669)) (node (lf 15638012101) (lf 1130525561388253192) (lf 15638012101) (lf 15638012101)) (node (lf 8523800631) (lf 8781370839695903424538) (lf 8523800631) (lf 8523800631)) (lf 1116998269764829248))) (node (node (node (lf 112711552868493) (lf 7084369465202851627036) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 126452293746746) (lf 11745452199) (lf 11745452199)) (node (lf 16577716439) (lf 138000118366250) (lf 16577716439) (lf 16577716439)) (node (lf 3162411) (lf 999903583229689918) (lf 3162411) (lf 3162411))) (node (node (lf 47832446984211) (lf 8412526040109193527340) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639157) (lf 13422641224) (lf 12416639157) (lf 12416639157)) (node (lf 17248821471) (lf 720650711867850760) (lf 17248821471) (lf 17248821471)) (lf 3539301)) (node (node (lf 778267) (lf 7896071253637961613364) (lf 778267) (lf 778267)) (node (lf 5033746499) (lf 125358956118106) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 8781505939988143390732) (lf 61030076604459) (lf 61030076604459)) (lf 954862086109429812)) (node (node (lf 15503646887) (lf 954863185017077814) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 1130488178931875862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130793) (lf 7010510433512864399392) (lf 16712130793) (lf 16712130793)) (lf 109960223506504))))) (node (node (node (node (node (lf 548869) (lf 1117004866834595916) (lf 548869) (lf 548869)) (node (lf 11208532105) (lf 119858981978166) (lf 11208532105) (lf 11208532105)) (node (lf 5167996941) (lf 1103478675795738646) (lf 5167996941) (lf 5167996941)) (node (lf 2105595) (lf 828759099197227040) (lf 2105595) (lf 2105595))) (node (node (lf 6346382602072256233604) (lf 819740902544556060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 1032250) (lf 16040583343) (lf 16040583343)) (node (lf 16711868629) (lf 138001058758704) (lf 16711868629) (lf 16711868629)) (node (lf 3244337) (lf 1071964475802632260) (lf 3244337) (lf 3244337))) (node (node (lf 118209782145171) (lf 819749697295401004) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 954875279644983372) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 828752500516749320) (lf 7181492323) (lf 7181492323)) (lf 3309929)) (node (node (lf 4362346525) (lf 864790091615698996) (lf 4362346525) (lf 4362346525)) (node (lf 14161633475) (lf 136354072559706) (lf 14161633475) (lf 14161633475)) (node (lf 827469) (lf 7010456383720266088468) (lf 827469) (lf 827469)) (lf 1026919680415924276))) (node (node (node (lf 1597587) (lf 119856096591962) (lf 1597587) (lf 1597587)) (node (lf 15637880969) (lf 900825483422728250) (lf 15637880969) (lf 15637880969)) (node (lf 6510190665) (lf 138001058578458) (lf 6510190665) (lf 6510190665)) (node (lf 141303889002688) (lf 828753601907441700) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10805715081) (lf 864776897476165660) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 8265096213702441074752) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 138003608961118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 1071964470836248644) (lf 3350935) (lf 3350935))) (node (node (lf 12416458889) (lf 9150503889449974857772) (lf 12416458889) (lf 12416458889)) (node (lf 1414162721943142426) (lf 1117004865827848268) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474179749) (lf 7231979435594699227144) (lf 128108474179749) (lf 128108474179749)) (lf 3539321)) (node (node (lf 2885984291) (lf 117659824472116) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 15301853284) (lf 125908377247941) (lf 125908377247941)) (node (lf 1666396739890462770) (lf 693636810684973078) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035927979182309430))) (node (node (node (lf 13221568645) (lf 16644104312) (lf 13221568645) (lf 13221568645)) (node (lf 95668988559498) (lf 112157300195386) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134419) (lf 1130525562998865952) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 855785095410728998) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 9150593972437638709312) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853197) (lf 1130534361910591562) (lf 14832853197) (lf 14832853197)) (lf 3342667)) (node (node (lf 18143888236557) (lf 11543593004) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 1026937271729553492) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365787996386) (lf 7010438364923710062604) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 900805696709787676)) (node (node (lf 10773348927599370608644) (lf 12080627764) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1468229559387750471) (lf 1103473177297993736) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2040053) (lf 1071957876451164182) (lf 2040053) (lf 2040053)) (lf 9060728890))) (node (node (node (lf 1122437) (lf 7379508363183486566428) (lf 1122437) (lf 1122437)) (node (lf 103915728511117) (lf 1117012562409111610) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295802005) (lf 134701315047462) (lf 14295802005) (lf 14295802005)) (node (lf 3277089) (lf 8560081977201117233194) (lf 3277089) (lf 3277089))) (node (node (lf 10537312389) (lf 9150611967044938924060) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 117661166649416) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195735) (lf 7231799291609604079624) (lf 123710025195735) (lf 123710025195735)) (lf 3391835)) (node (node (lf 8117288054694580748428) (lf 918833285130829876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197744817) (lf 1026938371241181270) (lf 141300197744817) (lf 141300197744817)) (node (lf 16712016103) (lf 8560027917512914272268) (lf 16712016103) (lf 16712016103)) (lf 864785695783780396)) (node (node (lf 8412526040113556504708) (lf 864791191127326774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486237360156401730) (lf 1130493675819008012) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16712130775) (lf 855785094605422618) (lf 16712130775) (lf 16712130775)) (lf 954873081225707592)))) (node (node (node (node (lf 1106053) (lf 1117009264881107028) (lf 1106053) (lf 1106053)) (node (lf 15637815463) (lf 1026920777712959542) (lf 15637815463) (lf 15637815463)) (node (lf 121509793849541) (lf 1130507970141470742) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105565) (lf 909828290536620064) (lf 2105565) (lf 2105565))) (node (node (lf 1187975) (lf 981870486714007580) (lf 1187975) (lf 1187975)) (node (lf 20401496108) (lf 8265042170506912530496) (lf 20401496108) (lf 20401496108)) (node (lf 1761481) (lf 1130514568956166192) (lf 1761481) (lf 1761481)) (node (lf 3424565) (lf 130854232637510) (lf 3424565) (lf 3424565))) (node (node (lf 12416376981) (lf 94565114003500) (lf 12416376981) (lf 12416376981)) (node (lf 12953526453) (lf 119860458373196) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (lf 3482023)) (node (node (lf 1297089473536073756) (lf 8043681235024925491252) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55530505183301) (lf 125359358771296) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 720657308937617428) (lf 69826438324327) (lf 69826438324327)) (lf 1116991672695062580))) (node (node (node (lf 872488965) (lf 123154363039840) (lf 872488965) (lf 872488965)) (node (lf 1044936279761125512) (lf 1008911876090232890) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 22549364808) (lf 1130525562596212762) (lf 22549364808) (lf 22549364808)) (node (lf 3227907) (lf 8560081973902582349860) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 8265042150715703230492) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 9150539929242110165056) (lf 3691405347) (lf 3691405347)) (node (lf 1558295504352788506) (lf 138004682702958) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506497)) (node (node (lf 828750302433935496) (lf 116559775957036) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (node (lf 1099004218327990436) (lf 882780298453483528) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359103)) (node (node (lf 12013838499) (lf 8412724202890844700724) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 1117019159881777254) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007251) (lf 7453205264187376533526) (lf 2007251) (lf 2007251)) (lf 1116992772475125814))) (node (node (node (lf 13221666949) (lf 136348502573176) (lf 13221666949) (lf 13221666949)) (node (lf 3288703019) (lf 1008922871206674490) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149))) (node (node (lf 29139004465157) (lf 117658213859356) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 1026926276613275712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804045) (lf 1103512766159634536) (lf 14832804045) (lf 14832804045)) (lf 3342673)) (node (node (lf 1279039888305635340) (lf 11543756844) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565935550638) (lf 116556689129556) (lf 105565935550638) (lf 105565935550638)) (node (lf 1108016365787996326) (lf 5903651734897633214476) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 963856091224653852)) (node (node (lf 125905692565667) (lf 963870381587251254) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 138001058430984) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 882787995034877974) (lf 2023543) (lf 2023543)) (lf 963875882433953856))) (node (node (node (lf 1269899) (lf 8264952078723155656732) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 1035953265466703930) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 47834326425623) (lf 1103509463195516966) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309861) (lf 8781505956480817807402) (lf 3309861) (lf 3309861))) (node (node (lf 14295408773) (lf 10469851164) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 981894678385999944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373654) (lf 5903651732698609958920) (lf 123160269373654) (lf 123160269373654)) (lf 3318163)) (node (node (lf 8117414157133615890572) (lf 1026919677798334516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 14362165334) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016073) (lf 828759097855049740) (lf 16712016073) (lf 16712016073)) (lf 11543830572)) (node (node (lf 161635054706722) (lf 109963377180726) (lf 161635054706722) (lf 161635054706722)) (node (lf 113813212455107) (lf 138001058463756) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577650871) (lf 1071957876719599642) (lf 16577650871) (lf 16577650871)) (lf 1008916276754251848)))) (node (node (node (node (lf 1597573) (lf 1035945571099918422) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 126456051843126) (lf 11879620745) (lf 11879620745)) (node (lf 120960038027460) (lf 1130525562327777302) (lf 120960038027460) (lf 120960038027460)) (node (lf 1810621) (lf 855771894828744736) (lf 1810621) (lf 1810621))) (node (node (lf 1695883) (lf 85770363158556) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 7896125303430559924288) (lf 12953460911) (lf 12953460911)) (node (lf 1745097) (lf 134702926594110) (lf 1745097) (lf 1745097)) (node (lf 3408183) (lf 1071984267011932264) (lf 3408183) (lf 3408183))) (node (node (lf 1319063) (lf 8265006130714777223212) (lf 1319063) (lf 1319063)) (node (lf 1581241) (lf 9150593979034708475980) (lf 1581241) (lf 1581241)) (node (lf 1876069) (lf 828759097586614280) (lf 1876069) (lf 1876069)) (lf 3506547)) (node (node (lf 106113677893777) (lf 918833287144243252) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342723) (lf 15033253984) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407076245678) (lf 1044936278552674324) (lf 131407076245678) (lf 131407076245678)) (lf 864791193073483830))) (node (node (node (lf 1409392645) (lf 15436144742) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 1116998268757737530) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 1130494776672829472) (lf 5704933443) (lf 5704933443)) (node (lf 3326211) (lf 1071957877390688292) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 8265060165114212745244) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 963875881829974080) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 1130531062570352702) (lf 120410684874907) (lf 120410684874907)) (lf 3162439)) (node (node (lf 6107389979) (lf 8412724198492798189612) (lf 6107389979) (lf 6107389979)) (node (lf 35738356244535) (lf 9150566961834990714964) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616135) (lf 1044909887320539144) (lf 61029942616135) (lf 61029942616135)) (lf 3473791)) (node (node (lf 15235113123) (lf 1026919678201331764) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 16644030584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023635) (lf 747680006213517334) (lf 2023635) (lf 2023635)) (lf 116557292929082))) (node (node (node (lf 1237127) (lf 8412490002516081475612) (lf 1237127) (lf 1237127)) (node (lf 3288703013) (lf 116556688949306) (lf 3288703013) (lf 3288703013)) (node (lf 1531270608053633044) (lf 1103503965503078436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 8191210143922015158310) (lf 3227925) (lf 3227925))) (node (node (lf 10182836931262867980292) (lf 8412724189696705167388) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 105561572851776) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 828743704423596040) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 88521223397517) (lf 7896026217641687826484) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 8412697199984778100822) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498697) (lf 8781343810401557757964) (lf 57731273498697) (lf 57731273498697)) (lf 85770967531548)) (node (node (lf 15369347237) (lf 12214288438) (lf 15369347237) (lf 15369347237)) (node (lf 7047028805) (lf 134699301781512) (lf 7047028805) (lf 7047028805)) (node (lf 8121147447) (lf 828750302701420570) (lf 8121147447) (lf 8121147447)) (lf 105562176831552))) (node (node (node (lf 1206988891270258692) (lf 9150395794262824747036) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11879702695) (lf 125352782102586) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 134702523826218) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227943) (lf 8781505959779352690736) (lf 3227943) (lf 3227943))) (node (node (lf 117110136283269) (lf 1116978477951549468) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 125357748158536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 828750301493461000) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 778273) (lf 7379562419573154644020) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 7181459499) (lf 999900281742016524) (lf 7181459499) (lf 7181459499)) (lf 819754097556504628)) (node (node (lf 15503515811) (lf 8265096208204882935862) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 1130534357749841932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 206716307161192) (lf 828752502127362080) (lf 206716307161192) (lf 206716307161192)) (lf 13422878792)))) (node (node (node (node (lf 1204363) (lf 117656804900950) (lf 1204363) (lf 1204363)) (node (lf 15637717129) (lf 100064014712886) (lf 15637717129) (lf 15637717129)) (node (lf 14966972619) (lf 1130493676758532122) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 882793492593016864) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 927837190414745734) (lf 8043645193033766928412) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12953460881) (lf 918839884214009920) (lf 12953460881) (lf 12953460881)) (node (lf 2040009) (lf 16845832262) (lf 2040009) (lf 2040009)) (node (lf 3391803) (lf 8781650082664010203198) (lf 3391803) (lf 3391803))) (node (node (lf 12416458901) (lf 864785694911365164) (lf 12416458901) (lf 12416458901)) (node (lf 34638576050203) (lf 1026932873683042380) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 909828288926007304) (lf 57731139018789) (lf 57731139018789)) (lf 3424633)) (node (node (lf 15101075617) (lf 8043735278220454035508) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 126459138850916) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 999880487445512212) (lf 974899) (lf 974899)) (lf 963870384875814966))) (node (node (node (lf 4630683653) (lf 126452897923174) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 963882476215304250) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 134702523744288) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 828755801064947750) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 918820094346887196) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9150566950839874437184) (lf 1482805) (lf 1482805)) (node (lf 9224362949183415074970) (lf 138003608223814) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3342663)) (node (node (lf 981870491076804746) (lf 125355869110316) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956087) (lf 1008922873220038740) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231)) (lf 810733704162213916)) (node (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 1103466580228128776) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 101165136658454) (lf 1859795) (lf 1859795)) (lf 1105978))) (node (node (node (lf 145140366778372) (lf 774704906270769180) (lf 145140366778372) (lf 145140366778372)) (node (lf 97318390292621) (lf 1117010363385823290) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916693) (lf 1130500274633703462) (lf 14295916693) (lf 14295916693)) (node (lf 3293463) (lf 999890383050162214) (lf 3293463) (lf 3293463))) (node (node (lf 14295408787) (lf 1008892086894460956) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 8265096218100487585864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338135) (lf 6051207670890045292552) (lf 6510338135) (lf 6510338135)) (lf 3408215)) (node (node (lf 121506572230797) (lf 100067638165556) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 123159664394326) (lf 106115691421873) (lf 106115691421873)) (node (lf 1621361843598311496) (lf 720652910891106316) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 1116978478555529244)) (node (node (lf 99517413499013) (lf 7896071254737473241142) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495625) (lf 1103509461182251016) (lf 13490495625) (lf 13490495625)) (node (lf 7986798679) (lf 828752501724708890) (lf 7986798679) (lf 7986798679)) (lf 1116998270033264704))) (node (node (node (lf 95118293049477) (lf 7822239228152575868956) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 868410) (lf 12819226795) (lf 12819226795)) (node (lf 14967038103) (lf 1130525563669954602) (lf 14967038103) (lf 14967038103)) (node (lf 3195179) (lf 1044939579503476798) (lf 3195179) (lf 3195179))) (node (node (lf 5838921751) (lf 810742498040643628) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 136352864600136) (lf 12416639157) (lf 12416639157)) (node (lf 15101321377) (lf 7453205256490795139080) (lf 15101321377) (lf 15101321377)) (lf 3424615)) (node (node (lf 516119) (lf 8043645206227906461748) (lf 516119) (lf 516119)) (node (lf 5570617411) (lf 1026940570264436826) (lf 5570617411) (lf 5570617411)) (node (lf 13355938164155175485482) (lf 999876089399001100) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 954862086377865268)) (node (node (lf 127005875364007) (lf 8265105215404137693238) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1130491477466808342) (lf 1679437) (lf 1679437)) (node (lf 17249018089) (lf 747685503771656224) (lf 17249018089) (lf 17249018089)) (lf 1026932874287022156))))) (node (node (node (node (node (lf 286739) (lf 963886877550231636) (lf 286739) (lf 286739)) (node (lf 15637733541) (lf 8486511180285328752694) (lf 15637733541) (lf 15637733541)) (node (lf 630853) (lf 1130500273559961622) (lf 630853) (lf 630853)) (node (lf 2056413) (lf 792721500045443104) (lf 2056413) (lf 2056413))) (node (node (lf 7526974222789667537028) (lf 864776894657544220) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 136347898544186) (lf 1450033) (lf 1450033)) (node (lf 1761493) (lf 1130507971886301232) (lf 1761493) (lf 1761493)) (node (lf 3309873) (lf 111063023042630) (lf 3309873) (lf 3309873))) (node (node (lf 963870385950048390) (lf 100067101294636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515703) (lf 8412679180088710447180) (lf 1515703) (lf 1515703)) (node (lf 6913024035) (lf 6272640657369000624136) (lf 6913024035) (lf 6913024035)) (lf 3342697)) (node (node (lf 6509830173) (lf 105565196386356) (lf 6509830173) (lf 6509830173)) (node (lf 1017928978064244931) (lf 14630764634) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 827437) (lf 8781343814799604269076) (lf 827437) (lf 827437)) (lf 1035926879402246196))) (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (node (lf 828759099600830600) (lf 954868679756480570) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 184724396539976) (lf 1130507970409906202) (lf 184724396539976) (lf 184724396539976)) (node (lf 3162371) (lf 828755800930730020) (lf 3162371) (lf 3162371))) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 8412670166292385923136) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275530) (lf 134705745166440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375425) (lf 8781695121958818873412) (lf 3375425) (lf 3375425))) (node (node (lf 1319049) (lf 918828890439909420) (lf 1319049) (lf 1319049)) (node (lf 12953559221) (lf 136353133035596) (lf 12953559221) (lf 12953559221)) (node (lf 1099005867797004484) (lf 855758700689211400) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3187075)) (node (node (lf 2886000675) (lf 9150548929844295155764) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 15435907174) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023669) (lf 828750302432985110) (lf 2023669) (lf 2023669)) (lf 100064887128118))) (node (node (node (lf 11074117765) (lf 16644137080) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 13690830906) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1130531060557086752) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 882806693175001126) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 1026926275271098432) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853149) (lf 1103509466953613406) (lf 14832853149) (lf 14832853149)) (lf 3178833)) (node (node (lf 15944730714125) (lf 1116987273641803820) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 126458065109076) (lf 105565935550638) (lf 105565935550638)) (node (lf 9076870068535266394278) (lf 675616914617319436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 918820094950866972)) (node (node (lf 11611185315) (lf 1116991672091082804) (lf 11611185315) (lf 11611185315)) (node (lf 1468229559387742274) (lf 1130496974085505032) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2007269) (lf 855766397270605846) (lf 2007269) (lf 2007269)) (lf 9329164346))) (node (node (node (lf 1187977) (lf 7527082315773431414812) (lf 1187977) (lf 1187977)) (node (lf 103915460010125) (lf 123152416636986) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 137999849930790) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178789) (lf 101166478835754) (lf 3178789) (lf 3178789))) (node (node (lf 12147990677) (lf 1026906485403975708) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 963880279876485192) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 675614715594063880) (lf 123710025195727) (lf 123710025195727)) (lf 3440987)) (node (node (lf 8117414157133615939732) (lf 954862082686664756) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288670369) (lf 126458199326806) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638257865) (lf 828753600296828940) (lf 15638257865) (lf 15638257865)) (lf 918828891312324652)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 1486246156249423938) (lf 1130496974353940492) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 16712130743) (lf 101165405093914) (lf 16712130743) (lf 16712130743)) (lf 954873081494143048)))) (node (node (node (node (lf 1138821) (lf 116557293273172) (lf 1138821) (lf 1138821)) (node (lf 15637880999) (lf 125356540198966) (lf 15637880999) (lf 15637880999)) (node (lf 112713566560397) (lf 1130511268676403222) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105533) (lf 999900283084193824) (lf 2105533) (lf 2105533))) (node (node (lf 1433745) (lf 1026906483658801180) (lf 1433745) (lf 1433745)) (node (lf 20401618993) (lf 109964048269376) (lf 20401618993) (lf 20401618993)) (node (lf 2040023) (lf 1130525564072607792) (lf 2040023) (lf 2040023)) (node (lf 3506485) (lf 1071967774337515594) (lf 3506485) (lf 3506485))) (node (node (lf 1237141) (lf 11543199788) (lf 1237141) (lf 1237141)) (node (lf 1515701) (lf 8412724216084984234060) (lf 1515701) (lf 1515701)) (node (lf 15504007363) (lf 8191102041038283653128) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 10805813393) (lf 109963242962996) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 9150612004428334268512) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040902862) (lf 828753600833699860) (lf 16040902862) (lf 16040902862)) (lf 98965107228724))) (node (node (node (lf 1409359877) (lf 15301927012) (lf 1409359877) (lf 1409359877)) (node (lf 1044936280432230536) (lf 1026926274868150330) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728595) (lf 1130531060154433562) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 101166076182564) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 954868682575216704) (lf 3959840787) (lf 3959840787)) (node (lf 122610379350171) (lf 138001460543550) (lf 122610379350171) (lf 122610379350171)) (lf 3522881)) (node (node (lf 1269787) (lf 954857687458938924) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9150548947436481200212) (lf 12685058205) (lf 12685058205)) (node (lf 1099005867796758692) (lf 8191237149027105013768) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3383707)) (node (node (lf 15235063971) (lf 123157382692916) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 16643981418) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007219) (lf 8191075027137100775446) (lf 2007219) (lf 2007219)) (lf 100064618856502))) (node (node (node (lf 13221798021) (lf 7527046286976412385308) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1026937269984591930) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 134702523777060) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 1044936279760633894) (lf 3244301) (lf 3244301))) (node (node (lf 46731190509573) (lf 8265123215508996046876) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 126456722931776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803997) (lf 828739306377019400) (lf 14832803997) (lf 14832803997)) (lf 3277139)) (node (node (lf 1279038238836817932) (lf 819754092120686644) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819284142) (lf 136353669906516) (lf 12819284142) (lf 12819284142)) (node (lf 1108016365720846502) (lf 828747003226963980) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981870490002604060)) (node (node (lf 125906229436579) (lf 1026920777309962294) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 1103486371437723656) (lf 7047028807) (lf 7047028807)) (node (lf 8523817079) (lf 999881586957139990) (lf 8523817079) (lf 8523817079)) (lf 981890281211904064))) (node (node (node (lf 1400971) (lf 8412526031313100505116) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 125351439925306) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 1130531060959739942) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326245) (lf 1071950177185087530) (lf 3326245) (lf 3326245))) (node (node (lf 14295670933) (lf 85770363551772) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 123158724870216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373646) (lf 828747002958528520) (lf 123160269373646) (lf 123160269373646)) (lf 3375457)) (node (node (lf 270363) (lf 12080070708) (lf 270363) (lf 270363)) (node (lf 9445602264933595480224) (lf 136353804124246) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1117020816129425608) (lf 8560081960708442816524) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 11543863340)) (node (node (lf 1324114369164140578) (lf 900819989488533558) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 120410416455883) (lf 1130507969470382092) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117028512710705334) (lf 8191210137324945391642) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1008916277022687304)))) (node (node (node (node (lf 1204359) (lf 117656804737110) (lf 1204359) (lf 1204359)) (node (lf 15637815461) (lf 9150620988537844842550) (lf 15637815461) (lf 15637815461)) (node (lf 120960038027404) (lf 1130531059885998102) (lf 120960038027404) (lf 120960038027404)) (node (lf 1153058959936684220) (lf 7453340377673756033056) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1433735) (lf 7379562406379015110684) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 8265060184905422045248) (lf 12953460909) (lf 12953460909)) (node (lf 2040021) (lf 138001461477438) (lf 2040021) (lf 2040021)) (node (lf 3424567) (lf 882809985267433534) (lf 3424567) (lf 3424567))) (node (node (lf 1237129) (lf 8412580083304722071596) (lf 1237129) (lf 1237129)) (node (lf 16711688377) (lf 1008918475173527628) (lf 16711688377) (lf 16711688377)) (node (lf 6778806309) (lf 855785093397463048) (lf 6778806309) (lf 6778806309)) (lf 3252619)) (node (node (lf 123708011454621) (lf 112162266251316) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 136354475212896) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407076245678) (lf 1071957876316946452) (lf 131407076245678) (lf 131407076245678)) (lf 864791193341919286))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 2483134469) (lf 2483134469)) (node (lf 1342104577746755618) (lf 13422362682) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6107619411) (lf 1130496975696117792) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 7231979450987862016036) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 918820093004709916) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8265123235300205346880) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 1130534361105285182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211591)) (node (node (lf 120407060603027) (lf 1008900881645305900) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592315) (lf 981901275455766612) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616103) (lf 1071931485487415304) (lf 61029942616103) (lf 61029942616103)) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 125356405981236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 1103458883646619656) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2023603) (lf 8191102048734865047574) (lf 2023603) (lf 2023603)) (lf 117656804573242))) (node (node (node (lf 1368199) (lf 8486276978811053899804) (lf 1368199) (lf 1368199)) (node (lf 3020201997) (lf 1026938369496236090) (lf 3020201997) (lf 3020201997)) (node (lf 1531270608053633044) (lf 1103509463061299236) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277077) (lf 8781505954281794551846) (lf 3277077) (lf 3277077))) (node (node (lf 10182981046450943836164) (lf 8486511165991677591580) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701915) (lf 7231790284410349322248) (lf 69825498701915) (lf 69825498701915)) (lf 3490133)) (node (node (lf 103914654638235) (lf 8043600170231632674868) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028256) (lf 119861129461846) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755017) (lf 6125039685380314759180) (lf 66527500755017) (lf 66527500755017)) (lf 85771235967004)) (node (node (lf 12148056197) (lf 1116992771199549494) (lf 12148056197) (lf 12148056197)) (node (lf 4899512329) (lf 1103492968507588616) (lf 4899512329) (lf 4899512329)) (node (lf 8523800679) (lf 7010483408616565243930) (lf 8523800679) (lf 8523800679)) (lf 12886007872))) (node (node (node (lf 1207006483456303108) (lf 810733703289798684) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12819243183) (lf 126450951569466) (lf 12819243183) (lf 12819243183)) (node (lf 14967038163) (lf 138001058709546) (lf 14967038163) (lf 14967038163)) (node (lf 3309863) (lf 104465953243198) (lf 3309863) (lf 3309863))) (node (node (lf 7822230220957683957892) (lf 7527082324569524437036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 9150611991234194735176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338081) (lf 7010483398720960593928) (lf 6510338081) (lf 6510338081)) (lf 3514795)) (node (node (lf 221207) (lf 7527136372163099492404) (lf 221207) (lf 221207)) (node (lf 4765294659) (lf 123159932829786) (lf 4765294659) (lf 4765294659)) (node (lf 7181262891) (lf 1044936278015803404) (lf 7181262891) (lf 7181262891)) (lf 864790093830291508)) (node (node (lf 12282355879) (lf 116560447045686) (lf 12282355879) (lf 12282355879)) (node (lf 981897982156300426) (lf 1130507970007253012) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 25233924214) (lf 738678304516898848) (lf 25233924214) (lf 25233924214)) (lf 13422911560)))) (node (node (node (node (lf 1335435) (lf 14630871130) (lf 1335435) (lf 1335435)) (node (lf 12416589961) (lf 136351656640566) (lf 12416589961) (lf 12416589961)) (node (lf 16040714443) (lf 1130494776270176282) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 999887084515278880) (lf 17249018081) (lf 17249018081))) (node (node (lf 9731940489) (lf 8265006121918684200988) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 112163071557696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867253227720) (lf 134703731900490) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3440955) (lf 8781695118660283990078) (lf 3440955) (lf 3440955))) (node (node (lf 1319061) (lf 109962706092076) (lf 1319061) (lf 1319061)) (node (lf 1414164371814629418) (lf 126457528238156) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6778560549) (lf 999900281473581064) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 1008911880453062800) (lf 8265096207105371308084) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907840344261) (lf 15301689444) (lf 125907840344261) (lf 125907840344261)) (node (lf 811091) (lf 5903651740395191353366) (lf 811091) (lf 811091)) (lf 981884783653765174))) (node (node (node (lf 4630814725) (lf 1138794) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 1008918473160097850) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 138001058627616) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 765703200816054310) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 8043735265026314502172) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 8412724209487914467392) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 134705744511046) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 119857170497674) (lf 9150611975841031946284) (lf 119857170497674) (lf 119857170497674)) (node (lf 8523358271) (lf 1026937270387376212) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798918) (lf 5903633720499123699724) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 819740903416971292)) (node (node (lf 10773132750418740527108) (lf 12080463924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687883331) (lf 1130488177992351752) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859763) (lf 909828289865531414) (lf 1859763) (lf 1859763)) (lf 1138746))) (node (node (node (lf 145140366778372) (lf 6715425576528734748700) (lf 145140366778372) (lf 145140366778372)) (node (lf 95119232770189) (lf 117656200593466) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 134702523793446) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391773) (lf 8781559997477323096102) (lf 3391773) (lf 3391773))) (node (node (lf 99516339626131) (lf 8486529180390187106332) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091763) (lf 116561655005256) (lf 105015777091763) (lf 105015777091763)) (node (lf 8523620447) (lf 6124994647185017716744) (lf 8523620447) (lf 8523620447)) (lf 3424599)) (node (node (lf 103914654638221) (lf 9150404814656219037748) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 9150593984532266614870) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904835916005) (lf 8560009903114404757516) (lf 136904835916005) (lf 136904835916005)) (lf 85770967695388)) (node (node (lf 125906229502117) (lf 8265006136212335362102) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012041) (lf 1103512759717183496) (lf 15638012041) (lf 15638012041)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647)) (lf 105562176995392))) (node (node (node (lf 112710479093893) (lf 8264961085922410414108) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 136347495776314) (lf 16040452267) (lf 16040452267)) (node (lf 16577650839) (lf 1103509463463952426) (lf 16577650839) (lf 16577650839)) (node (lf 3244331) (lf 1071961177267748926) (lf 3244331) (lf 3244331))) (node (node (lf 1252047979033059346) (lf 98967589650476) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 136901614297269) (lf 13422805064) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564941984) (lf 8191075019440519381000) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457383)) (node (node (lf 778263) (lf 8265006135112823734324) (lf 778263) (lf 778263)) (node (lf 13624713411) (lf 1035947768177016922) (lf 13624713411) (lf 13624713411)) (node (lf 876645) (lf 828744804740546580) (lf 876645) (lf 876645)) (lf 963869285364187188)) (node (node (lf 8486322024707295297670) (lf 117659958689846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996997) (lf 1130493676490096662) (lf 5167996997) (lf 5167996997)) (node (lf 16712016057) (lf 8191102054232423186464) (lf 16712016057) (lf 16712016057)) (lf 112159515033676))))) (node (node (node (node (node (lf 548899) (lf 1035944471588290644) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 123157516910646) (lf 12416589991) (lf 12416589991)) (node (lf 5167947789) (lf 134702523662358) (lf 5167947789) (lf 5167947789)) (node (lf 2056381) (lf 855785095008075808) (lf 2056381) (lf 2056381))) (node (node (lf 7527046280383705464964) (lf 918820090991296540) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 167130062790700) (lf 7527172407557188288576) (lf 167130062790700) (lf 167130062790700)) (node (lf 1843415) (lf 134701986136112) (lf 1843415) (lf 1843415)) (node (lf 3375413) (lf 122058139484230) (lf 3375413) (lf 3375413))) (node (node (lf 10805764245) (lf 918828887084318764) (lf 10805764245) (lf 10805764245)) (node (lf 16711622839) (lf 117661435084876) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 6510092321) (lf 9150449850652492824628) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 1117012562812010586) (lf 1613893) (lf 1613893)) (node (lf 630829) (lf 828750302298767380) (lf 630829) (lf 630829)) (lf 12080701492))) (node (node (node (lf 7158066364012550996100) (lf 15033524320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936280432230564) (lf 963875879145439290) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 22549200968) (lf 137999044624410) (lf 22549200968) (lf 22549200968)) (node (lf 3187075) (lf 8560054952304818077732) (lf 3187075) (lf 3187075))) (node (node (lf 11879587985) (lf 9150449837458353291292) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 954868681233039424) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224275482) (lf 138004280049768) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408193) (lf 1071967769371164742) (lf 3408193) (lf 3408193))) (node (node (lf 1515681) (lf 8412670155297269645356) (lf 1515681) (lf 1515681)) (node (lf 12953559213) (lf 13691240524) (lf 12953559213) (lf 12953559213)) (node (lf 1099005867797004452) (lf 8191210127429340741640) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3219847)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 136354877866086) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056437) (lf 7010483406417541988374) (lf 2056437) (lf 2056437)) (lf 12214919222))) (node (node (node (lf 13221601413) (lf 1106046) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1117004865827602490) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1130534359092019232) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 101166210400294) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465171) (lf 954848891365916700) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 125357211287616) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 1130531064717836382) (lf 15101305037) (lf 15101305037)) (lf 3211601)) (node (node (lf 18143888187405) (lf 94566456573996) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466742) (lf 14227947604) (lf 12886466742) (lf 12886466742)) (node (lf 1071984270166999206) (lf 8559964867118130970636) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 954848891969896476)) (node (node (lf 12148056227) (lf 900819985864540214) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 1103478674856214536) (lf 1646665) (lf 1646665)) (node (lf 2007253) (lf 7453340372176197894166) (lf 2007253) (lf 2007253)) (lf 900825487650652224))) (node (node (node (lf 1646729) (lf 7822230220953321111580) (lf 1646729) (lf 1646729)) (node (lf 846773498580123812) (lf 15033172026) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002017000365523092) (lf 1130514568285077542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195173) (lf 1071957877793341482) (lf 3195173) (lf 3195173))) (node (node (lf 14295474325) (lf 126454307012636) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841239) (lf 8265123239698251857992) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245099727) (lf 8191029983444245594120) (lf 122610245099727) (lf 122610245099727)) (lf 3490139)) (node (node (lf 8117414157133615939724) (lf 981883680853540916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7121298999747529801888) (lf 9150621006130030886998) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712016101) (lf 828755799320117260) (lf 16712016101) (lf 16712016101)) (lf 1026915282369413164)) (node (node (lf 56628540137507) (lf 9150449851752004452406) (lf 56628540137507) (lf 56628540137507)) (node (lf 1486246157188956235) (lf 1130500272888872972) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16577781975) (lf 909828290133966874) (lf 16577781975) (lf 16577781975)) (lf 963880280480464968)))) (node (node (node (node (lf 1204357) (lf 981902375571374166) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 9150611981338590085174) (lf 15637733513) (lf 15637733513)) (node (lf 121509793849485) (lf 137998776188950) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007261) (lf 1044936279357980704) (lf 2007261) (lf 2007261))) (node (node (lf 1695889) (lf 10469457948) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 900825487046672448) (lf 11879702701) (lf 11879702701)) (node (lf 1843413) (lf 1103509463866605616) (lf 1843413) (lf 1843413)) (node (lf 3522869) (lf 1044957171689521246) (lf 3522869) (lf 3522869))) (node (node (lf 10805764233) (lf 7527136367765052981292) (lf 10805764233) (lf 10805764233)) (node (lf 16711622837) (lf 1008918473831350348) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 8781397851398063046664) (lf 15504007331) (lf 15504007331)) (lf 3391859)) (node (node (lf 12953329821) (lf 7896125296833490157620) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 1026943868799320160) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040902830) (lf 882806691967041556) (lf 16040902830) (lf 16040902830)) (lf 100064618299446))) (node (node (node (lf 2483101701) (lf 15301959780) (lf 2483101701) (lf 2483101701)) (node (lf 1044936280432214152) (lf 1035933474257109050) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5839167571) (lf 1130534358689366042) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 999900283352629284) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 900805695837372444) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 963875880487796800) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066907) (lf 1130514569895690302) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 3959660571) (lf 117659287601196) (lf 3959660571) (lf 3959660571)) (node (lf 12684992669) (lf 8265123246295321624660) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455)) (lf 3408255)) (node (node (lf 11476983971) (lf 9150593965840568942644) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1032298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056439) (lf 738672806958759958) (lf 2056439) (lf 2056439)) (lf 105562444922938))) (node (node (node (lf 7231862348606289805445) (lf 8043555121041219354652) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251173) (lf 14227767354) (lf 3020251173) (lf 3020251173)) (node (lf 186922681647172) (lf 1130507971080994852) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326221) (lf 1071957877524906022) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 119857237147676) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1035933475868033088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832738461) (lf 5534689829625983565832) (lf 14832738461) (lf 14832738461)) (lf 3375445)) (node (node (lf 1279039888305586188) (lf 7084369478396991160372) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 14228111444) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 7010456379322219577356) (lf 1908841) (lf 1908841)) (lf 1026906486007955484)) (node (node (lf 12148121765) (lf 1035927976698921014) (lf 12148121765) (lf 12148121765)) (node (lf 4899528713) (lf 1130507969201946632) (lf 4899528713) (lf 4899528713)) (node (lf 8121147495) (lf 1044917583901933590) (lf 8121147495) (lf 8121147495)) (lf 1008911878707740736))) (node (node (node (lf 1663115) (lf 8486313007608072929308) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 15301640250) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12618104422856248672326) (lf 1130534359494672422) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162407) (lf 101166881488944) (lf 3162407) (lf 3162407))) (node (node (lf 99516339626117) (lf 136349911810076) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1008916276150272072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269340878) (lf 6051252706886319079432) (lf 123160269340878) (lf 123160269340878)) (lf 3408225)) (node (node (lf 270359) (lf 1116991671687921716) (lf 270359) (lf 270359)) (node (lf 9445602264933327044768) (lf 14362329174) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960523) (lf 855785093665898508) (lf 7449960523) (lf 7449960523)) (lf 1116987274916986924)) (node (node (lf 161635054829607) (lf 8412634131997808754742) (lf 161635054829607) (lf 161635054829607)) (node (lf 120410282221763) (lf 1103509461450686476) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 8781505947684724785178) (lf 2039929) (lf 2039929)) (lf 1026930675263766600)))) (node (node (node (node (lf 1335431) (lf 14362402902) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 1035927978309894198) (lf 12416491657) (lf 12416491657)) (node (lf 990904631520952460) (lf 1130534358420930582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1720444884563640414) (lf 8560145022098342395936) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695879) (lf 7527136358968959959068) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 8412634137495366893632) (lf 11879686289) (lf 11879686289)) (node (lf 1843401) (lf 134703329247300) (lf 1843401) (lf 1843401)) (node (lf 3522871) (lf 8781532989073698357310) (lf 3522871) (lf 3522871))) (node (node (lf 1515671) (lf 864785693569187884) (lf 1515671) (lf 1515671)) (node (lf 16711688377) (lf 125358016593996) (lf 16711688377) (lf 16711688377)) (node (lf 7047258181) (lf 882806691161735176) (lf 7047258181) (lf 7047258181)) (lf 3375481)) (node (node (lf 12953329809) (lf 9150503893848021368884) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289283) (lf 15033417824) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 8781505944386189901844) (lf 974947) (lf 974947)) (lf 900819990092513334))) (node (node (node (lf 4630618117) (lf 1117019160485757030) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966025822242) (lf 109959619084346) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 102157552558725185994768402) (lf 1103478676466827296) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3514795) (lf 8781505953182282924068) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 112160655638556) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8412697187890150195264) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 138002265882694) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227975)) (node (node (lf 85772310036618) (lf 123156845821996) (lf 85772310036618) (lf 85772310036618)) (node (lf 69823350956091) (lf 123159530176596) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273252903) (lf 8560289124092278980616) (lf 57731273252903) (lf 57731273252903)) (lf 3539327)) (node (node (lf 1351717) (lf 9150611980239078457396) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 1103464381204840456) (lf 47833655337027) (lf 47833655337027)) (node (lf 2056419) (lf 792716002487304214) (lf 2056419) (lf 2056419)) (lf 123154362794042))) (node (node (node (lf 1122313) (lf 774704904928591900) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 117654858416186) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681532436) (lf 1130534359360454692) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162391) (lf 8191237165519779430438) (lf 3162391) (lf 3162391))) (node (node (lf 10537312403) (lf 1008892085552283676) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 1116998269160849472) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 666607516339306504) (lf 6510338139) (lf 6510338139)) (lf 3539285)) (node (node (lf 86322065875085) (lf 8264961099116549947444) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 9150566962934502342742) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500738633) (lf 828750301761896460) (lf 66527500738633) (lf 66527500738633)) (lf 10470088732)) (node (node (lf 15369412773) (lf 7379562420672666271798) (lf 15369412773) (lf 15369412773)) (node (lf 7047028745) (lf 1103503963624030216) (lf 7047028745) (lf 7047028745)) (node (lf 8523800663) (lf 720660607472500762) (lf 8523800663) (lf 8523800663)) (lf 12886040640))) (node (node (node (lf 1207006484530044932) (lf 819740897981153308) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 16040468655) (lf 15435874362) (lf 16040468655) (lf 16040468655)) (node (lf 14430134423) (lf 1130507971483648042) (lf 14430134423) (lf 14430134423)) (node (lf 3326247) (lf 909831590682116158) (lf 3326247) (lf 3326247))) (node (node (lf 1237015) (lf 7822230229749414133804) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 126457259802696) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818464) (lf 7231844327605877866504) (lf 193520556818464) (lf 193520556818464)) (lf 3506533)) (node (node (lf 516123) (lf 7822284277342989189172) (lf 516123) (lf 516123)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 7231979437793722482700) (lf 61030076801067) (lf 61030076801067)) (lf 900818890580885556)) (node (node (lf 15503581351) (lf 9150539923744552026166) (lf 15503581351) (lf 15503581351)) (node (lf 981896882577490058) (lf 1130534358286712852) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 25233924200) (lf 828753601639006240) (lf 25233924200) (lf 25233924200)) (lf 1117002667811340360)))) (node (node (node (node (lf 1597579) (lf 1117012563415990362) (lf 1597579) (lf 1597579)) (node (lf 15637881009) (lf 12214845494) (lf 15637881009) (lf 15637881009)) (node (lf 16040845519) (lf 1130496975293464602) (lf 16040845519) (lf 16040845519)) (node (lf 17249018049) (lf 1044923081460072480) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805715085) (lf 8412580074508629049372) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 9150503900445091135552) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 138002266783818) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 999906875724578884) (lf 3506491) (lf 3506491))) (node (node (lf 1220745) (lf 8265060173910305767468) (lf 1220745) (lf 1220745)) (node (lf 1414164371814629402) (lf 1035940072937799756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13134550210374361710628) (lf 1044936277747367944) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473785)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 1117018059967381604) (lf 125908377215173) (lf 125908377215173)) (node (lf 811059) (lf 828747003898052630) (lf 811059) (lf 811059)) (lf 1008906381149601846))) (node (node (node (lf 9463472261) (lf 136348770959466) (lf 9463472261) (lf 9463472261)) (node (lf 95669055742090) (lf 1026932871938015290) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698602707) (lf 1130507970812559392) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 8781415882289246978086) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 8265096193911231774748) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 8486511185782886891584) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305051) (lf 1103503968053215306) (lf 15101305051) (lf 15101305051)) (lf 3195211)) (node (node (lf 1286173) (lf 1026915281496997932) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 125358553464916) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 6124994649384040972300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 864776899690758172)) (node (node (lf 10773348923200854310916) (lf 98964503085108) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468220762355195970) (lf 1103469878763061256) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1728691) (lf 999900282413105174) (lf 1728691) (lf 1728691)) (lf 136348502523962))) (node (node (node (lf 145140366778372) (lf 810733698726395932) (lf 145140366778372) (lf 145140366778372)) (node (lf 103915460059277) (lf 119853881704506) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832804037) (lf 138001058676774) (lf 14832804037) (lf 14832804037)) (node (lf 3440925) (lf 8560289140584953397286) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670547) (lf 1026906484061798428) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 8043744296414825070664) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 6493929528659879837704) (lf 69825364451415) (lf 69825364451415)) (lf 3490135)) (node (node (lf 121506840682637) (lf 819754096684089396) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 8486529212276024311894) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608659657) (lf 8781370831999322030092) (lf 128108608659657) (lf 128108608659657)) (lf 85771236130844)) (node (node (lf 125905692565637) (lf 8412580088802280210486) (lf 125905692565637) (lf 125905692565637)) (node (lf 127556839309448) (lf 1130534357481406472) (lf 127556839309448) (lf 127556839309448)) (node (lf 7986667575) (lf 828755800259641370) (lf 7986667575) (lf 7986667575)) (lf 105562445430848))) (node (node (node (lf 112711552835717) (lf 8412535038512355262492) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 8456585274) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951382) (lf 1130534359763107882) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178801) (lf 107764488126532) (lf 3178801) (lf 3178801))) (node (node (lf 12282159251) (lf 810742499382820908) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 116561923440716) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 8560009900915381501960) (lf 1859683) (lf 1859683)) (lf 3178857)) (node (node (lf 778303) (lf 8412580087702768582708) (lf 778303) (lf 778303)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 876621) (lf 675621312663830548) (lf 876621) (lf 876621)) (lf 981883684142137396)) (node (node (lf 11879637157) (lf 9150548930943806783542) (lf 11879637157) (lf 11879637157)) (node (lf 5167996941) (lf 1130494776001740822) (lf 5167996941) (lf 5167996941)) (node (lf 9445854497302812360888) (lf 828755800662294560) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 13691314252))))))
set_option maxRecDepth 524288 in
private def p25272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dc40978be5183a2df433786270cfe30e25f2cbeb0b5e16dc2a6860118e12f860b68be0978b2fac08a825d18b231e45e28c7f17ca0f3c6444c7f822a31fa12ec06d04f608fc12e8f6299570944145486f80d200fc041485590aa21bc0dd88dc991300ac001805d03d618f400386270d660f02001c66f0cea189c318863d0d72000a63fcbeb04ba16bc2db854d1ee231fa12ec06904f608fc1a6825d05c2089263fc601183e31c65bf813314ed000e001805c8d6f1c5435b4c5b8cea1bac35c4c39974a29dc119828a97e718045d28b7f14ee08cc145867f0c4e19bc5be813318392df60d281ea87cb181c30185b90b5e0bc41b88346825f0f94034812f013231fc7b88c21199205e461c8f6f191904be5f58c5b02360f946558c7100d218042dc85b70b5e0d241a682ff17e604bc178809b1ee230840bc8c8d083615346448c8b0a7615e453a813316f932ae03486070c0616e42d7827b047e09741a4834d05fe0bc41b8810f044931fe0348cc918fe3dac61c43e582362fac62d86011ec62f9c0a88c7119560d1c1a680910132332461c83e5180a31fc0be8f5d191a3dce0ca84ec87cb06947b88c21191205e429d8c8d07ca07aa664c16d02de30846648c0499572fac08d8c5b1ec6054463881a505a607a45f38cab1ee230840bc816d191a0f9461c4f7180d633221f2c6710c521afc7b7841b191632242bc83ff06f20f927b7c6011ed313ec2764cab8b7216bc18282f097d7046c13f8cab1ec63da41a4834d05fe07e46418beb049225044a1858b12953da66558f6302a209fc63a82df06993d9603982870c961a0639386808d0b18c43424f5394f604cc5c04f4f9e9a30ac0be8bf89e9b05d40bc8c128007000c1e04cab84fe181c3018349069a0b7c17483711ed63024648c175184531fe6108175180931be60f8175180104be3038603013e3d1a08dc607025e3d94034811b109e09fc7a6826718af06bc1214c4786ba0b7c1a3484f8236315c63781a1025e0914303884f188e3d7c648826704f60d341a48bf785a60d3c76e4bdf9ea619ba08dcf65109e311c7b58c2f1e9e0b4c097825d18fe046c313866f0d2e31bc1748175182d046e7a78f65025e09846488cab17be213c62382450b7216bc31e867f00b23da4143802d069e2fdc1a4811b1edb09fc1784f6b82a63d727a7c84f188e3d3c1a34f69820e01640168bf69957085c6554edd850e3b740f44f678e4a19ba7b2c12f1ec63d3613a8f4d06913d8e303826b04de01b413d81a904853d8639286b29ebf09d41b08348825f04bc6554f5d8c023d6e03581389eb30d3413a837097e716e42d7805300aa0bc47a4412f825e3d545f94f578cde00bc313863d00b13d561af8348825f04bc1a3835f17e7213c623412f811a02440a88c7f025e09d4648824718ae09245f9804501060b8460b884f188e054c0ba8c2e8caf016432b8f538e4a18f27a8c7270ca13d3e1af8caa9e9b0d74655415180da054276cc06f1db13d2e31886748e0f1ca43834cc98c023d2a0a8c27b047d04be4278c47025e30bc0ba8c1719560b841af8346825f213c623860100d604e40a8813f02a62fdc5f9803300e6192c3148681109e311c0978349069e0d841438c90909f18040b6816f185e305c0358f4a8d2f06940f4412f8c02024404c827f04ea09ec7a68c6f192231fc66481a509da04bc1a38697185e04f405d8c1702de13ec623469782ea1a5c60b412f8c020d3c7a78287185e19fc0b68627188e19e40ca8235026604bc4274f4f8c0204e409e81950176311c0b78c169e9b18040be8179182e30bc7a5c0bb02793d2604a834c9e8f0dc41a44f459d7a17c27a1c6011e8301ac09e4ec18b9a3b0234bc2e1195518e631c86969e7f0b0477dcefb0d313cf62288f3b8daa17d431bc6370e413ce631d8f049e6f1734794863b8c761caa79ac31f0b42129a799c10105e13cc61c384189e5f173c2aa85f09e5b04c40a44f2b8daa0a8c31b868d05813ca62e6861a9de73bcc34c4f2785823c9638c86898e521a22791c7190be93c762e48f1c8c6b1c6c31a86a906a518ee31d87170be93c8621784509e3f176c1dd846e9e3b0abc1654f1b86923c6604c84ee9e2f1cac31d868705813c562d082c09e2717342fa41ab8356009a788c18909ed3c3e31d86a49e1b13dc21786f11e171b4c2284f098d5618dc37984f69e0f10c42534f058bb2186a781c35505b61a94348c72d0d213c060c483549dff10d4253468b8d160d5431a86a89dfb1cac77dc72d0d0d3be615082c09def130c30a47118e22168a369c71d0da53bd636786e18e5a1b82779c72d0e2d3bc631a869505b53bbe2378eed8d9e1b6639686d89dd71c74345423b84f608ea774c27904793b9e26583a308253b9638d871d0de114962e285249dc710bc2274ee18b920c2419282c89dbf0a2c76ec66f0e4a19fa76dc3270c2906b60498097004d06ae0d581ad0b813b6620d83f89daf107c04d4ed581721122769c4c708293b4626384189d9f022c0ce4ecd84ee164a765c5c903ae14b2764c1e1039a009a763c4cf065e1852762c4cf0c293b0e26386149d8317cc75fc6191d7b1c5c75dc72d0e553ae62e885f49d6f174c2fa4eb5887610f40134eb39d6616040eb89bc9d67074c0eb88fc9d630aa4199831c9d5f3a6c74c853b1ca53ab60d7827903f93aae26984350949) (q (ReplayFast.packedGroup 6 0x245e4e882ad0b7216bc0fa86729217242c4a38337122d274615685a7025e2f9c4e88c1c97cf309456986070c06315c60d8be71216251c19b891705fe0da25f3c60717cd306e612860713c62f9e1338201184528c634c8a3093c7278c48549d18b4e0ab4303860303ca27445d8c31306d12b4e303806d00d209ac3b449d1855a30945698a7f14620cec4e8830518452b4e1568c250b7216bc34c8673860a0bb2156c5a7025e0ab43398c209307080413345a7825e260c09785a712b32f9c1a445a794f6169c6128bb1066e2eba2d3ca7b0b7216bc7b88959040e0bd42d38699052a278e4a3833f12051a6634c8333067e2b4a34cca1b066e278a2d3c5b70b4e2564108821f0a4e3dc42dc85af040e0bd46278cb317621a6428c8a0a8d3329ec14282a90d320c7a5d8c98315a11a661a98f0f0d31260e14a894292b33dc453d85b90b5e0bbc4ac8295128e260c48149598b7216bc1778a7b12b2278c5698983867e32524acc5b90b5e0bbc53d8c95066e0ccc50d467f86762742328cf25057d04be0978a7a86bf14bc2c642ad97ce30541af8c82825f16e42d782ad0d321cb4343865117ce19fc60d8f7119220bc40fc812f0b1e08e2097c5a70b6e07fc1058527025e319c0dd8b9c8d4b175c26c861a8cff19fc328cc3313060ab434c872d0d4a19446428bb10422313c1a989589763260c64a46519866260c6128f71181609145d88c77055a1a643968687048e09245f68c5917ea02b43288c6785460afa619c983055a1a6439686870552306c1698c91048a2ec463b8c33049a2fb47b88c0b1ed631125d8c06b176130ce64a806b048a313c15f821704222f3c6428c3317da092463b81a9048130ce6328f71181631645fa80ad18da30cc6334c9197ce0d3260dc983184a19fc6114bb184822b160108f42855b0ab44c1c341175d0176018805c92b3169c2db821f0a4e260c4f18a0b037625624c1c2ff05f2260c0dd8ac490df06dc18a8309176226fc15f868f0d5e1c8c75b466f8d1e1abc39185f4855b0c7c19082ad05520a8c328c6510cde04bc5de8c23043a085c6108247183519be1228c25179e19bc5f68f71181602744378153188b05bc61f466f849a09246278213190919466228c2518ca016431e863f0e4a1c9c33786510d2e31846338bed049a092462781ff1909319e035860118b22fd4069813f02713166035860118b131960358601005600b45f68bf518b302d40ab813a988b2f9c09783491846256617f830912b104be5f386070c0a18040358c09027230541af8349025e01c40b58f5f19052f9e1418275047104be60486070b4e16e4097835d059626f2097c6070c0604bc5f382831ed60d7c1b84c159ee216e42d7828504720a0c1af834d182a0bc2620c2a9067e0c7a395c72d0e563ca2619c6510e4e18fa618cc1f0af230a25ffc41f0b2119ce142823905060d345ff8c31050a08e414185b90b5e0b4c1788349069e3dc414386830e2a19cc61981ef186b14bc2c74c33983a164420f817918d130c6142823905060d3460ac1f90b1d0b86170834c981b02744374c09816a3d0a5ffcbff05060d7a5ffc28504712ff6620816f18212fc61518bf097f330545fc816d17f5190661a816d02de307c7b88c008c6300ac02c43e58e2a19ca144c7150c8108e65f5860104720a243188c6717fe01bc1f2816f18663d5404c83f900463d0c0ba8c1c87cb2ffc2dc85af05e20f941a3825d01323192318c23902362fac300867f07ca0974048809904f62ff41fc802306e60df47a18c91181e3034600853b16fa19d431886b907820f2c0928bb897fb19fc1448c9e97e30afc77d831e97c71cb434c435f86be0d225e2c27b06910d7e17f834c8513046c1af857917fa30245e2812f17d605bc0ba8289048e09246188bf10432306c7b58be297e316dc2d78545174a14d45f88f6b185930c6622821918610a260d282888cff0c4c33f4c458b6e16bc2a28c591889322615f8c6f9e4a17ca1afcbfd18de05441af816f186931fe0d081ea86bf0d7c6044c6f97fa08e47b18c7f02de31bc7b58c3498ff3d8c0348bfd04722fac13d824304ba00847a18c1582de05d460c4bfd98122f1408d8239025e2fac5fe8c0100da09ec121825d00422fec7a1816d17f12ff62bc81a5182a08645fe824718f308dc33d8c718d020a2a60ac5b70b5e151460a8c598a6a2e92604c23918122fac11c83e504ba02642d785b905e20d1c0ba817d0c02308c62c8ca2978b2fac5e28c5e98db00b402c4c658c0205d40be8c1d18d231667b98f5c978b2fac5e28c3306bf0d7c33f4c499e4e17ca5e2cbeb047205bc5ff467f860a0d1a12ec5b90b5e3d54178834c84732fac12e82388c53319c29d8cb684732f147b8811b17d631643148c7118f208e2313c7270c9508e65f5811b18ca14cc6368beb0c0204bc624828b0cfe189c11c8b809893091c624821918bd31c608d8beb1ee22f143148c59034a04bc6388289023631e62c58601170a04cc5414c71823631c42c58233150531c63008f528cf304cc53d4629983a14ec61342398cf204cc11c4289846e19e433d86270c5219fc338869705a60d1c1a7828898b32f1408d8beb18b214ec63c4c39808a020a12ec06d04f608fc121825d069a071417082270c0e180c10d822304ce043c13d8f4697cb06541b84bc5978a2fac2d785b70a9a) (ReplayFast.packedGroup 6 0x1c2432a4073826601cc320857917f9097609e8f71050609745ff835d9ee20d740b7817d18850d765fd81731825067e0d2813d02663074610835d00da054413d8243048a0d241a6819f17ed0d760998c29027a28c460f8283069a0b4c34b86750b1e1bac29786b91906309a0d2c13d026616e42d7827506920d341ae85a705e104f60998601034a309434c806b027a008c1fc8133034a1a64612860100d604f405a8bf51eba04fc6328c6d0c7e1c9c325816f187e3dac5f6862987fe01d20d2c6010c5204cc0d2841b09e211ec52446298c52213c7b8817b181d1ace122828a8c5318a409980730d6609e45188f710d691ace3148be11ee21acc5244be18b5e16dc2a68133185e307429d8a7706822ea2314c62917c23dc45244be1826630a40998c57183e15d40394a49826618040bd8171034a3da45fd43f9995e0fe420d817d19610d7e30386050c020d7a518c1331861213e0998c268d6702640498601027a00841218f71026601cc359841b0d6b05ec60b8c110af23002359c133034918a6099841f03490d7e0358f5d027a005405a809b0142029c0b542e180b60efc11fcf610c7906960bd817f18263dc461541338c5204cc11c81a4826704cc0d28c59083e05e465d41a586be04ce31481330b6e16bc0d2823f17d6213c2a686b2847f069411f83cf026618040bb82e1194613c427686b308d213cc5f941a5847e316411f8cb70c0205dc17084f108d2069211fc6290266180411f82790d6a2fac0bb82e1194631dc20d8caf0af22e0235ac23f0132107c1708c471e9908fe09985b70b5e08fc2a6817719461ace3008b851702162c5bf423f81320f3c314841f02f20b846348c8d06920d341a782d3047e30d463d423f8132024c121823f033e091476e467987260f7a314c6790c5209cc1988a488cf318a40bb8207192918a6314827506920d747af816d187918a60bb8c6105c2180433c84f109da28c423484f3195a0f3c35986288cf304cc20f841b195a328c657853b06f2320c33c86b50d7f1c9c35f4a5f80da09c404d43f580de0fd2314c3cf0c5119e661983e318ee0ffc52f8bec8c530efc1e1837306f22f843148cc285c305dc0bc8cb0826719e41708cb7189e2fac0994c4f82ee0b84139813314933d7c62742e185c219e452481330472180427885b90b5e09d41a4834d06ba11ec1784a498cf23164099c13306bf05dc65641338c020b8433c84ed09e613c42348177079e0d7c65b813286bf0f3c30082e10cf213b427984f108d205dc0d28133994604cc65a8a48834b0f3c2c8828304fa31dc63081a506be0efc1b9837917c232ba1afc6b90dd619d41af81ea989f04b40b68bf9187e311e174834c97e714bc5244be18c0229d603783f894930f0c359c6b30e4a1b14215467982ee0b8420f8679195a08e404c8177193619e60bb82e1083e328c20d8a4914ea2f845f58679195d2f86170841f14ea05dc6518a49083604b42db85af0a9a2f8433cc5790cf12f86645862917e529d60bb82e1083629d45f08caf188e327a5f0c13302ee0b8420f8ca3149215e453d4a7582ee0b84524841b013204cc53a8caf06920d7464f4a7585c2107c2d785b70a9a05dc65180990af229d429d8cb294930b8420f817714922f8413c8beb18ed2f86170841f02ee328c2db85af0a9a04cc65a8a76949305dc5248279189e31da524c17705c2107c651841b0b6e16bc2a6813314923c3c5f08a5f18ee3d7c3204be182ee2fb47af8be09e1f181403883ff082a2902524c62914ed29065218a490b16290277dc05504e6026a664c3d50849331e20f8cb78502164265aca830b1629ea63ac3fb084d297e1388a5e85c305e40bb8cb105c205e411c827518ea0d2264dccad06920d7464d4cb398c20d241ae8c5e9947046c65a4c91805601da642c2890cf90b860bc82e1050605dc6584c8386f20f3c1e042e182f205dc65882e11e9930d634b8c35000531d61ae8ca285c30b846514c71883a164262cc2830b21315e13e8590989f311c63a4c39805e016a618c073186230ba619c57907d1306e14486c88e1f1ca438785a297cf0a243414bb182420592569c02f00b129fe297859494fb0d441464a6d84ea0d32120c1a904811aee35186ba94bf01a412d823e946309dc2c8427980da09e212bc91706b1090603682570481286e509833f1751278e144864c93a310d426984a6937f134c5c7498384ea0d224a3c33706a51a6e394869a84c301a405082611871245e36886a884f306bc13c82428c5f1bac31746378c6e1b52485cee509ed21be2e685f28e371cbc371c7290dc51b4638e871a8d3330947b88c0a8cff3d7c7b145a79ee2308a156c6df0dea1cd209cc7290da104be15182c080e704bc2d382ad0d323dc433f8c0b188a2b4c33f8c850c0204f409c8f6b016a04fc5f68bf5006601cc638864a8cff3dc456986070c0216dc2d786030cfe242c4f18a3106d20db418a8309027a04e47b58021032a09ac1378243040208640e9809904fa15142768917128e26fc50d82a310dd251e48b833f1431245e3008a7f14be29f45328a6d14ea13542a88cc692172b4c30385b90b5e0bd417781f518ae080417f8267121519fe56986070b7216bc1a7890b0cfe0bd417781f518ae260a34cc2ad184a245c4a3867f869e1a6433f8a7e928f180c30385a7055a309448b8bb11461))) (q (q (ReplayFast.packedGroup 6 0x3bc43984d4f9a9e375231cc63905b53e8e098806900d6374c6a681471b013e8616d85f50c7318e43914f9f82620c7c778869c98f3172463c4f8b8b021e92083c10702163e3c3ce874d1f161f327cec4d5094d3e6e037806b1f3310fc25d4f97867e208a7cac02b00b6278e4f18c909f27063c1b54f9180d201ac264819102cd3c0e2e982a906663c0a7c7c06900d6043408981609f1b1b7c3984f0b864e3c2a6c1c61306e1353e6c181471a9d34ee0a081431a753e2e0348f8d1f1635be6b781431c0d3e360358de31f170ccc3e2c33b0f89167602380868b2f165c2ce846e84ab1a2412a82c4836306c40d985c09f131b8c37784f69f0f13ec2774f8586f214ec1e24f83834206f27c0c0e905a13dfe2ea86189efb029c04d47fb8aae2bda3f7c5550aa22bca395c72b0e2d1f863f787e1071a1fea3f7c38f07121fba7bdcc2b1d6d1c6e38d84a697f704f400443c3879e2fec1e14629805618a27bcc61d0c293dde60d84269eeb01b413d809a817f02fc7a04f738a1a0dbe2f485c0850f0a1c1b78234846f068c12382369edf14cc1e04f69817604127b2c2af065a0b2a7b1ceeb0d513ce619f8f389eab133c040816a86230c441654f539d76185a7a7c18109ed3c3e2178f0e9e9b13643528f4789ee3c9e36687349e1f1a9422886d30e613c2e14a83709dd303941654edd839e0b2276bc0ed06160b2a768c61f0c293ab621f84b6998f02d409b4cc3870e113a65dc41f0b2532de040826e876b159c29343ab8756004c1da4cb586fa0eb2659c5bd0a5532c626a84f6995f10bc09c844e995b10e42334ca383ba0b3a64fc30b05a1326e0808c958bd611fa646c5eb05dd322e26c84f6990b0c940eb82d098f70a8419d82da98f30c9430a4c77855e0b32634c325059531961d1852a98c31a74775812e98b717ac08082ee98af134425b4c4f832a0daa623c50b004d31162188f0b0dc9310e1ce8418987f1bbc37881390da211442cc85f4986b30d41604c3d8a1614240134c358b3617d2619cf31089d30c62e28614985f17442fa8c2b922e0d52614c0f1059d309e067814c984b0a8c1914c21835208f21b4c29506d1052e0c4814a93a327443728c1f8da217d260ec4310955306613d834c982f01a404f809a982b130c25d4c13808e0212608c3f514ea0df47684c0f82ea05e40bb8dc898170de41e88bfc980b13240b54c0180620f2c5fec3c117f708fc02d4bf9807e02125fbc4e7087e12d25fac0bb026d2fce05f813697db10fc25f84e309692fae09b8f5b018212d25f0c247034631e22d3c5a703d52f7e0ae861497b3098c30a4bcf899a18525e5c165099e021a335c32d0591196e0de866b0cb52ef61c083ac977306845698a4997be07a2518c5b10bfd286e15782c8909f00ac1ea84070e5b016c4f180748e53132c30a46eb834608dc37581be8e4f0dd41df47258166041238ec38107611c5620f870a85070a0c76b46538ca61932389c2a306391c4615f86890d4e0d4a386c2650c291c2e14185928e130354099862c8e0b2f7c34b47038512016a380c37507811bf629183b08df71b142d146f5990a016a1c0c38106fe1702379c28306951bae334867c85e700d41288f6485d70bac2da82f28dcf316c1e046df8e3a1c4236ec71d0df51b5638e86dc8d2b1c7434a465d8e521972315c7150c551af638a87008cd31c5433446538e2a194a312c7250c491abe39286bc8d5b1abc35646a18d5e1a82347c6af0d1d1b3637a86f28d971bd437346c58dea1b7a361c6f50da9198637a86608d6b1c2c37e46338e5a18ca351c6a30e091ac635186ca8d331a8c35846818dd61c0a335c6eb0cd510de38484368cc71c2433146678e4e199a2d1c7130b4518ce38685a2886f1b3421b40098c660022316c62d001118ae31580088c4b1894004467b80da3ba211dc06d04750fc603783f0810f01a404345278b8a149a166c5c905990b3e2e482ce87e701bc1f943f780de0fda0fec05503f9090e0368242847b01b411e44b78c0212da25cc601097112ee30084ba896b180425a410580a60412042c0690109020e03480828a5b171429645298b8a14a2295c5c50a55119e2e384668597172416542d18b920b42164c5c9059117fe2e185fe826f01ac09b413b80d604ea25ec601097919d602a8eac8cab01cc5ec464b80e62ee2320c073177918be0398bce82c714241c2416182c6184c0b043f98656099a1b7c6810cf50d9e362842886bf13b4277843f09750d761b7860d06cd04f635186c2824704f40918c94827b04f41ae812506bd0d760918c9507f204f2091c13d06ba048c09683f9188a1a621fcc17b07f1169e004862f0ce90fe67b8817117f50d767b8807306ba2f3a1afcf7100e60d760bd8bb884bb01cc5e541a5804a0eca0cfc0ff018504f60cf813d00e62ef40918c22833f04f461281711831064e50d8a76827b05dc09e8175181504f60398115179d046e149809a80e704f40cf827f069a0ba4039811b1ebe2fe41ae841b06bd046e12e8073827a069460a819f027a01cc5f581a500d609fc02a8f5d0692180c303834d05be0dc40c9809b083e0ba4602817d191901ce0d2813d033e09fc1a682e904f23d7c1af807306ba107c08d41a5827a067c13f834d05d209e47a78cc71461067e0d2819f04bb04f411c813d050631c20cfc19f034a04f412e82388267) (ReplayFast.packedGroup 6 0x1914333868503820aec53e8dc505ba0ae253ec05314fa087c6db4bb98b8a049c00a801702f605bc7098df51c3a11e423a8bb90b820b4c1a3830b0571337e2e6861697fb03e40288847824e33e4028805302de3392384c081083103e60f383cd0792210c2fb87190e2e1c8409c8ebb0d9a03e4404844f09ee166442383b782e2186a0dcc05300a204aa07cceed17fa108c3ff84cb08963bb40f3884307920f3c0298051090a0484093881703720e8c189830d043e0c143ea87870f4e03e466f82a10f9a0d4466c40f983ce0c143d383130faa0edc42183cd0bee1c8c35687190d120f3c02a805101f233c416b83548373025c0288d2d08ce10e427440f9905a0c4c18683050faa1e1c3d38189054203e416082bf007206e43844ef7905a16143b54eed879a0f3c0288d1f079e1fc40b781270fd5366648585f69a6f0cdc7944d3186f20f8a674c0151e81335e07a812a8cab025c028860109da19523b4c7690bed2ff61e783c900a2345c231854f03ce210c2fb87210d9a014c0288f4f0255194e03a865301a9079e0f385fd17fa12541e380510032002c66b8d191f7639fa66bc3c700a2006400583cf0792366266ace7f1a312ff60f3856b0fe50006003800117f91fc6029805119d20f3467247eb80a233fc1e68cf883cf079c6988097091a13ba0f3c1e7012e025418c8fcf0696126c3fc87f10f8e0cec24684ef1cf11f860c0812a83cf0c5424a861f03ce17fc2f08fd51a621f843f58e868fe3126c3cb47eb80aa34dc72547e189361fc20f3c5630ad61fcc0f3848d018a1f821dec42f1e3d079e2b581e70032002c1de8cd50762157424687e1901220cc40b842f1e3e3bb479043bd83ce014c02887eb0fc6123409587e703023c3217ec7e3019e1d020f3c5630fc200b466b805100a604ac0c7848d09363aa47438dbf079e02b43f1805b0fce1d043f8863d077a033c312877703ce0bf43cb4ea9812e13ba66bc48d012e01542778e4a8fc315ac30f85c3012e014c02880190016335c3f1848d0256063c3a080cf0eee0c9418885b90ace0ec468e8d1709d23bdc3f04cd780a200640058cd71b333eec68b4cd780a20f2468c4cd599aa0f3c1ea8d9899ab014466b83c919a939fe1e783d51cfd34de29b8e8e860717941818dea9a63014469b8ea907ae34c269bc3cf079a34da17ec5e505fa3efa388c2a10e2130061ba8c0097cf2f9c1454fd5812e178c2774fd38676394a7a9cf530dd93f463e8833b10753f3e04a805500a60bac2f28deb06913f3619d8f051f970d4c39bc6ad0e6d3d561978f549f931a241604ec5865a3b127e3c4c50c293f162388eed089d3f0e0ee8fc199660b227dfc05500a60abc1784fbd8a0e15227ddc56707611bee2ed86fb1e3d000e00181ea8e07109438186c89f730df41f84fb7814e0d8427d819c895f12bc7a04fb589860fb45fb4c2b985617da7d9c6d30d513ec62bf89f09f5f2c842c389429f5b15fc58e4aff8afe2bfa7d5c57f116d1a7e34f86cb094d3ea62e785f09f4f17ac2e04edb8c423b6a7d2c1010bd63e823aac5990b361d527d1c4c909f93d9617d8f649f4310fc23f4f9f862a37aa2afc5070abd32d62938525009a32d27cdc2b301c20b3a1d0c4d5094909ae197808104d50e561ca83a1004d3e5e19d83549f173a0c69083cb1d153c0e2f08deb8c3e17fa6eccdd90e993786034806d03ba09b26ecc06900da0a540e782689b13073c1684d8580d201ac0c781609b031b64238455f8abe14926b7c3250591359e1288d669ab301bc03484149aa7024c037806b0b6613bc25e4d4f83360dc269dc5a30d86113a69cc4cf08291d862c3876097db361c6c081431a711da638c8689025d1d963b48764908319bc16047698afe1da2417c1d304d11e96194806900d61e92411c33f1d811ff638c868918cd1e96264819502cd1dce2a785268ec316043fe475f886211423acc68d0d863c823aac4510e7f0b0439ec68f0dad0446034806d04d9041e083801b020a1234422410b86561cfa083c06d0f7a3e3c083875901260244037806b0b221cf43aa810b0ade15c46f0410b80d604446c2810b1bd5044603580691aa6051c6ec81111bd51d563d2833f10811cf600d81050f7a3e3c083875900de01ac098873d10460cfc3ce473d887e11ec25e41078e7a041c3aa82950e991d56309806900da09ac3a6c83d0b021db23a4c29504d51ce6417857d1079041e39e87bd020e1ce43ca473f839e09b239cc61300d201b47c5876104d609b414281b706a61a9c3448c67039e1dca083c73d0c263e3c3de80f700d201b415485d3020e1cfc16d86930d2a1a6c3548eb106a60a14125826b0e71041e04883451f1e1ef400d8105011201bc0348749020e2fb40ce874d021635bc0358de28e9b01a403587551a9d041e083874c8e93174c15480f71f3d1cf669d8117022604347c787bd0e923e8c39e47498f7a006c082875f1a76045c089810d090a3e3c07b8fa30e911d7e08b810d1f1e1ef407b8d591b121cf43e6833f0ebd36263de810d022e34ec0898fa29ab30a7c15482a318d21dca69dc01b020a3e6c3de80f70f3a0aa47cb87cd8ba63e823aacd3b1b1205146ac474d8f7a3e3c3a6879d0ba60aa407b809100d20d143e683331e060b6c69d831f0d361a4a3a4c5d305521d2439f843106660b6c349869b0e1e3ac42b987549de3)) (q (ReplayFast.packedGroup 6 0x34b62be8b8a9a0315f459f4cfd9376162c4e14cfb9e2a114267bc9b50afa26f2678c5d91e7120a62e888288f3f01a43cf4077806a01da677c02f1f051fee2a887fa99d70cb47744ce980663aa2384c4cf0e11338e2f18d5299bb0c9476b4cdb86763c12642c3091909192e00a8f4300a6014432581750c8133661958de099a303947b240038a76000a5fcc1951f452eae1788af58b7a1522578c5bf05e1000e000800294ff012407a4a7d908e2e742c18b20908f15fc2be8b16905310bc23948118bb617442eb8baa8fe30f3c11e47ef95ea1fbc57844af818212ba3cfc051013a0a0a3a9c09d17f119ee21c84b68cd3143c01346558b9a3d1430b437786ee0ff41f141af835e19ea2c7c41b096213b22c6c32b1f85069e0d381fc8853163404c858e8267161c21340f9808e020a058c53b03d500260298051001203e40588133079e049c66c4367899e05aa099c753001210a407c80b1102204cc53e41c18c9a19a40df41338fe20f1c279805300a20064005848f090e0eb40e083fb19b60144029805519ba068401c83671ece04cc7b381eb0a5e1e7c312830d01921952408c3cf19c51fae26584668c77054c04245a78862113a1dcc63b0c2d04ce1dc81ea801303e4214800900a20154093816f19e1002653e80b101f210a44148847078e049c05680510266123c0b78cfb0fd600241bc81c1077633bc01c81a10b4d04ce0588a7d01f210a44148847024e04cc234848502de002231ac6350bed00261e380ad012e02540288cfb0fd60de40e08cef0072068400486bb1f0a0f1453f8d0082671d4c408817d0265204607c8127085202c40288097102211b42778cfc908f10a407c812700a205bc0be817519fa33ac2588ce8827712c409d4829885203e4093816f19ed201e2e28eda8f9f17dc2188d2c8f3f20141dd88068cab1df41dd8784889311242e040f980a601442148ce102fa3bb4214805101620f3402a80531a3a13ec07c81e710521f3c3cf82eb066219523e7c1e7105201440298ce100aa341c16b86558e5620aa214c3cf0163211c2148e7f108e10a405883d71d1102c621480531b7602c432a84fb0d65195621480531b761954359c17d1d0d195621480b100a636ec2a780551c8e13440f3813310521954359833105ae0bac3cf46b39cde060473a83610f9e0d5c48b85f68cab10a41e380b100aa025c0288285044a07042428f868853049c058423d87aa0f5c75040b1908e02c4704823d1c0a0f5c10f8e1e847b29f40588847002a08f409f865514fa211c058823d027e31b432286850116002c3598082847b014c6d480ad18da18fc3338f51005a035422580551bf60f1c04a80190016005c1ea83d719a2387c0e083b11bea144c0d081bf048a091c11e8e00816329f4423802d078e01540298da302de05c46dd8db307aa0f5c7628c6d1b96373c31e863f0c8e17f47b38f510d6210a422580d5000a02c40f487cd091e20a2214c01900160eb41fd84289d8b13cc7624da3802a04fc53e81371b45117e00c800b0986117c1d64da38282014c0b78da29e1b0cdc3954eed94fa03140dc4655826e1952762c4f502653aa60a38074908f01444238d189d3f149470dc5bb08cd1d4e3a984f5104933de0288cf7079233e26ebc0511bae34ac1e98d329baf0f346bfc3c91a5d35ee1e48d1699c7014c02883c919c5333e00a800b091e03d203bc25100ed29f66bd812114fa35fc1e7805100a605f46674d7f94fa375c029817d1afd37c60d081e89baf04846bd4db784663ac26d7c6370bed35ee53e8d7b00a2014c1e78d9b82fa33826bdcd91023a014468c8d7b1c11362e2df85b508fd34b631b844e8e571cac4374bfd8ba631bc77c4a7d97fa29f40288d2d02423472696ca7d0ea62ff402884fb024233cc028805302de33825fec75314fa2ff427d8d2d024235ee02983cf1aa305bc6dd466f8cde04ba696c12119cb0f3c7044cd1879e386a5fec3cf02423a1a3a9c75310492f6638c86891df129f63a9882514fa366c0298d7f09f605bc6c54bb98272115a53ec3cf14f92b4e2f886330e2d29f60288cd314fa049c6684a7d80a2014c0b78cce8ea713cc09946fd8a0e149a329c5c91d89152e3ad81890fb1151e34482c48477152c2d885468383006400586fc8267014c07c81331b7607046c8811d02de38220e0c13301f2014474380531b76108c06281c10c7e1914313868502f639d411d8d710ca604ac7db815302ea3792329c0531b760144062808b001639bc1458245010605d409581531bc908ee0288d19005a005c03a8c91027e051c1228e0904763edc73282491cdd07060288c6d1a3104ce07c805302661d4c6e64133838203e40908097026613bc6cd413383820f1c0f3842301f22ff424e844b024e0f540458015001600b405687531c3a3a7c22c845f0ca635ec099813f028202146f8840d096a04ea099c02d01aa04cc3218c6c8ca7051c329475383823aa232ac6551bae05146ad4655828e05046a844758e9e15f43a942dd8c6e3b8a0e0cbfd07aa03e41e380530032002c090848503820ec416e41c183820f5402982dd9b96049c0b78e1a83830f5c02981c11b9e049c0b78e1e8383195402a8053024e07046d9816f1bf50ae62088bd88383049c29185210b8a144c0298015002e2ee46bf8da91b9a36bc016847908ea068456985c10c7e) (ReplayFast.packedGroup 6 0x15404a90d288ef11f423b85c0a1db0adc0134ebf8b9a3afa1dcc5cd077143ae6df816f1c1943a6519833f13cd2d5e26c8b5690573e6c16782b1004d2086415882109a6206a221c5eb08860adc2e04f338bd63cca873c0811a71439608082eaa1c703941684c9b993612724e5c3370676272a870c3370639437e512833f13b1437619d833713a9436e34a87309ef313247bc40b7816e02e42e050d982ce04740b450d7899e105a86ac4c509691ede3db84d90f691ff63fe886ea1a7014c868c34905d5433e22384b696d3173c5b44ed983a609b2608ced318220fac76c50cd8b9a17445b750cb8b9a174c50f50c99ed20592863c5d516cd43160db82248aa7154c5d350c3a0f217c2860c431085e2d5263cc62118f142fe13a834aa17b42b416450bb929206ec4e050b98bae0ab430b471b8bae137c21a871b0c2d42de04784f0a16b10c421a8b2c924b160c49250b389aa3cda858c3d9045142362f385c10cd31434334450f8a1e4232825d04b004d42be1cb8466855b0ab4238500f8d4a403c3984d819b021c5a856c1c703aa009a855c5e903f2422e2868548973f17ac845493d927a16045cf49438b0a15f44a149458b0a15f44a24f238ba63c8a5c4c73d08a924ce4998b88a153175c21a84df0e36186a7f4cfe9172d429e09681649e8f3d1c30d5057862a415a829d0530b0215f449d4f539ea613da852c4d509b22d52851ccdb1dfa40a2850c38d0b4d427e26984f6a13b023c2774ebf9d7e17d24e8c5d113a1426e20f84e8a13300243f9509783ae14a284ac04702d1424e18c85fe9f3f159c7cf4bb1824e2ec2848c41b07e5423e2f38548a11b07cc2a4508b860a3cca79dc30118b5264e2e98f3b0b4d23d647a8992a11305940b4809f010d4146008802507590dbe2e2850706dd3e762188f9c923f247c828508783b214b2842c29f1fe1420e1cc852aa1032d1c2c0892aa0ff063c1ae407d899e01f41d38418a0fb0a842e982d8a0f7106c27750798b9a174c2e78a16a0ef142c0e4852aa0eb15242a181f70b2141ce04784e8a0e301ac0348168a0df142c0da506d81ce119a835c5690a4941a61be83f292972ebc2c0894aa0cf0e8c7d7cfaf0afe16044905065970216044985063975a2c8e2c089489247248c59150618b02241282fc18106b941060739040a0bb17a40fc85070ac21512816c5e92059416e26f8cde923f16042bf891e9f973fdc19d8fcaa0b304b425550578ac63c0a82ac5ef11d640745d643f786fa0fda829cb9d0b0a250a792cf2505894146587858712692d4e26a8b52a09f0cec352504d841208ea825c5e90a1e17025aec4df09aa2d72824c2a110812d6626f8b589217242c2fa50478a1607242934b1f8b9a173c58f50458bce17024f7c57f13dd40c61429030a08710bc5ab4eab9d5617c2820c18f02d540fe1c6844ea07b162c2ea86169e470a843878f229fdf06247f7503b8b4a16a42a1473f8e7e115a81cc4d90c2d3f3e15085dd0c65311e281858b1f9d2cf62968527074e311a494c9292072161459e50398b0224a6493857d125140de0c483589fc31b1436185d7085e13647f050358bd20bc2819c1b70a4d408e28389b38bd2408a42bc9b30afa215a4d9c9b311bd40ae0dd86518ca23ada42bc58510ad26ce2c088529267160449948fba05623ec2c289b2a06306041ac502f860e17fa816c1f90ce540ae2be858111f140a615082be924715fc2c0892291eb16042bf88f4a04f107404d5021818a3fca591c9450b0e2c8a4c9c8fb0b0e264a80ec0cf1fe51be6150901c8def1bdc37c868f0d8640841615025850a099a811c1f90a913fce3aa8ff29fdf0cec7f7501fa03e2e242c18b0ea043168422a501f8afe15f4586501d836e0afa80dc5b10a493c5678a8454a033074c1334651854219421c1c383018206b453a4eab8e321b8c7554f85864e3e127f1cfe30be9405e7f28ec09e4b3c942fb50158aae22b2809c4f71dcb3b942f84b5389b22d4a808c69d201f173460f500d95f215f45794f4f9e9e2eb2805c18920130ccc7bd500780121fe2802c0090fed1f1e00487c6a0070624800c33b1ef53ffe0968c249ffb10c47fdc081186617da7fcc57d17453de62e18f7888831104013425784ae17d27fbc5d906761862619c4cf0e3204e46194ad38a06173c5694ff5866e21bc7798712836704bc792886e835306cc0d485269fe717d467dc7190d1204e467d4ff18ca217da7f7c68b1df13fb62b38ea89ce317f46794e01852a3802701ce0309ea39c27f5c58b15ed3fa62c58b909fcf162c5a24fe58b1626ea7f1c5470e313d8e0678f629fc3113c1e4846e9fbb10c47ee8c1c9fbf3aec3524fdd9dea113a7edc3310e553d8e0c48ef91ec60d627c1c42f1f053f662d286149e7b10bc79e4fd79e76115a00bc017012a090a768c5c31da13f3e1dd853c9f870cdc52c4fbb8daa11ba7dbc0cf1e413ece361872110dd3e1614a826e9f07033c79e4f658ac2149a7a7c57d17413cf62e88f3c9e8b3ecc7904bd997b23ada79cc3a703be14aa776c8ef019e2d3232ac5370ca93ba60e9852a9daf0c041754bf1866e2fc2762c0090eed3aa60e9852c9c0b074c2934e0183a609ba3f1c0090fc537ee0c481489beb159411d4de19b522b426e7c0cf0312361a6e5c18915a936ce6a988ea9b5315f45634da3852e09ba6a9c57d11c1)))) (q (q (ReplayFast.packedGroup 6 0x20942e585f50e321a6c00483f309b2444c3d643f38f6e17ac1f986250f691ede89f879a8f1f1e3c23543f38bd60fcc19b87b48f1f172c2fa87778e461ab436fc17f06a912462358ec50f1a209426c848b0ef911ae1d085cb012e17d438b8ebb08d611a424885e909de1b7c3e887dd207a1f4a36fc5cb0bea1c8c35680530dbe0d540c090eb05c605bc6e446df80aa014c1988633860a0baa248c4910c661eb479b83370f1d18ce24886330b9617d423587171d761c6409c800900a2336c3fc8493101a3b8c1c3856507bd18ce2f7846b08d217b22cbc285044912461d087d480631c5c36c87190272015402884930f923c842178ee3019211c4237837505ae00c4686446b874211ac24885970b47122c3e3459788d60e8424885cb0bea1c5c75d8009227e336c282c48b0ff112462e585f50e2e3aec3e5879b19b6206a235c5e90bd60fcc40983b90b1620521f9c5eb103506ae0d081aa87430fcc89e849108d620941d085cb0c66141436f85f50e3204e4189809709de01540298dbf1c960b5c79b87768a0b18cc2e585e906021dc41988f371036203441d87c3085e141415186cf0d86168c36c87210b2e14c42f846df8dbe1eb2319c6330926025c277882500a6401c0048f370fd20cc460789d087e70fcc00484930fe51e1634d86248d3b014c0288015060204dc0c780e702550fce1f9812d227a1244235882507421a7436fc5cb0bea1c5c3908ebb0d9a3f54794469d8b96206c406842f0d3a1dc43d685f50e2e1b6407d84708d3b10bc2e583311e9217a441d87c30546189434e86d10daa1b7c2f8853108dd0fce04b913d09de16cc00c84b7097a130c1f947778a0a206a3b8c05500a63b5a3aec0cf1df118ce00484930fcd1896151831e892305f418984910742209475c8719027244f4004914f09b211ac2fcc4930a0b014c028880d1e420314067812b031e1d72248d13d074211ac248879b0bd2204c40d830100aa014c6dd8db10a6e43da248c81b05421f3419f87b6855710bc23740318e321c5c09c8ee30062016c31e862505561414319446b8742209489e877d012e13bc3c684d908d6015472d80531b9a3cdc74382d706021dc2235c825227a1df43c684d9012e13bc1d085ef00aa014c02884911a1a36d42358e5f00aa014c6da80511a1a1df4762913907b20c0472b85ed0a5e3002235c77d08d617bc2a783d10eee1df43c684d9092617e43bc44918b96015432a87850bd21dc4248846b1006153c11d85890771200e0298dd10aca3b1232ac53b0ca9124679b82d71b023ae222fc05305ae36fa1d0d13d104a0e843c5877d03ce13643c643a1a27a124422f8819101610bc41285cb109645346eb881f0742186c7ea86ef0de21b8c36a8f9d02ea11c21d0c42f00a60144397873502721b8c366844f1e423e741d084f7018a033c09683fd03021d6c401812b0652133c5d84dd7904a124422f884b227a453440c880b0b96014c0288dd70c363f5437781391e420314067875b031e1efc095833f06021ea27eac17109ed375e02980510e5e1cd434d81390d9a3c8427b80c5019e0604095875b06020ca426281650f521efc410c12d188117e602885f90e5e04e4881844e8bf3172c02a80530c36185c198858904763b5c2f6445fa27a079c7ea861f0bf2126c40785a50b6620948a7914b08be1fc46eb480f904a208426c84d5101d124689e882500121fdc0f38491229f1f9c26c87f8a297452c25b47f78012124c3fb514d9096136440c514b8c96005430a8329026d45263cd84d90f59451e34d831ca28b13543f45143819e115a8a0c48b200944fe2458796a27b002424587f2a27717a417c8fbea2730154723846d1c9544de0db8f24a26b0a8c31951339a0e14ec68c50f780aa014c6dd82eb0a7643da898c4c10c2944be154833305b144b670d852aa2070e1c1ef41b18362090a700c3271c01435e04090d6a1c70cb487150ab8aca42aa5fcc62117f1433e25f91028dcf131486741ab8a761b9c058405d87aa0172020c041035544ae0e986fc9dbb0cac76e51298a4a411c1ca5127819e04ba892c32b0c29448e5d6857f16490a46137826d0522090a890c4d51e09447e034806f082d4476035806f0975446e08182f085eb0bbc10082f4a23303fc1785117866e1a2a88ac3a30a49444e182847ca2230274043510f8a120e6c2924bf7898a2fda886c52d0a4e14241d6510b82c23da409551098b7a16c417751078a1607240f881b4a20b049c092822aa1e30bc417781f50691431e2e690c6980b0ca40ca8c0497ef2fdc04d4b5d8a16072c29341a98352090a5abcb5d16ae2dda5b4d0f115ad20464088b689ee70abc7b9510389c63ab2487c57f121d440612383529cc30e6c21d84669c4b166c30d4d679cc2359c71250f580de43d287ec60121f943fe19b831ea1fb434c7d350fb8b661522867c135219d3e9e21f8fa6a1f30d7c25c50f786623b0287ac37d004d43ce13d82428d171a2c15f44a18d361c3c250831ea18f2044863507ba0f612ea63dc5d918f543c654283331441435619b8354a16b0fbc2094ce599ca33ca0d6c4c5088e04d40d69091097506b626290d5096e0fcc09a81aca08742d48218b328c73173431c8f12a1d317a486985c0a1bb437487449c7866e271a877c3cd07ae346206ec0dd004d43b615882b3004d434e15a90ec88fb) (q (ReplayFast.packedGroup 6 0x15e62bc854f10720c0c4224af58a6e38fa41cc7390af2153c4228091011201a403687e70c1a3b6414e47db8a9e408a2bcc7390a9e15e42838e050e991eae0488089053915e639c882f0f5615e441a47ab80d201b42a7874d1c0238140e9821d0b6209b430685ff01220d1400e81fd0f561f6c3e0883906661f0a417c739105e1d322bcc0910126165400e81fd19be14dc2bc483187b614b2417c06900da20ba3e2c5b515e9164e037806b0b66338c25f84ba8af3024404985930af11e4618d87af0f8a1e422bcc091003a07f40378d0b00da15e46878533106115e668285791a1d1d26034806d0e9a0c9c3a44369864e0da23b6c76d107a08cc3de4cdf9a6a14d4684456b8ad61f9a637c1cf21c5316626583a31c36319252fc26d04de005e00b8a5e982b008c2228137182931461368c0f81420212153c50b03963192063c2a7018e0b02600c33708be43525f3c20f02552f7e2e285a90b4a170c2b6820b0a992f3e56d8bda97630f3c6284b098a9a15b256dc3cf197913a625884e8959f3bec2a241ed834207b2518c5d318de40a2517cadb019e22aa4f0cbdb13a308645e44837881a0eca40fc5011f9d20561ff87029027033c465480d854608cc19148039c9a370416b8e7a8fef0ccc7588353046240923f9c5c7065e2f3a3f4c56504551f9e2f2902e8fbb133c26484c516110a9615282c08fb3171c30091308fa7135466f42ad8bae0ab430d403f807e44423e3cee3085e3bba18ec33f05520c723c9c41f18b11e3e3e3878f0f251f4626684668f970be450d47c7828e1e4a3e1ce750a6e390a3dfcacf145e0cfc4f0427d84fa090a3dbc2ff0f6307e411347378e6e3e5a3d6cab11f862dba3d0c7a11cb214cc72e47a18a6e14d475347939aae05046a6478f828a374a0e0c03504a2070403b478d883612c47dc45238a4601323c2c1711b4119067ae86408eb70de41e0431f85520c7a3a7c2e905ca0d72143c1a3048e0a1a3a2ce4705ae39d23a0c5071ec91cce07682d083c72f9c02d404d809a078a187c30f03ae1bb4164860d1462149a376c5bd0a4d1b56876802701b20b2a34ec42f1f66114233dcf8d0c350fc620d83f08cab17247b946178d6a1cca2cbc3250b2d17e62c288508b470c0483f42f785ee3c722cbc2f71435141602690f485bb0b7478944918a7614d4744446b8bb23bc4782415f82be2f7a1dfc379077d02ee05d813a88bf1e1435343f3898219ea19ec3290b8e2f3a068c759025d00c6018882508be205c3c68eb90e2e136476286d90ba2124c3bc842f121605bc2384031902e117c04b84ef104a0cf401883f3024e0c1406887ac87e72094182800922921eb43cb87a1077216241f940d180aa014c26c83b901a236d40b78dfc81a3014c29d8e1d02de3732018c45f102e0cf44128eb90e2e3aec004809709de034426c86a5209e0ee42c485d106261f1c0188fd107e701546fa40d188be205c19e8eb90e3204e434d868900121fe4249880d085e3c8406883130fba40a43e18eb11e4615cc12785150dd50cf64128eb90e2e3aec38c81390012025c277833d08d60fcc248446b867a209475c87190272002404b84ef08d612462fc87f888d73ae438b8ebb0012015402984d90d4a0ee47438e4b0662162432a82eb0f4237d43cb433d904a025c277847d08d645243d68793067a3cda235c8251d721c5c75d87190d12174402a805300a20a841f987dd205221040db80c5025606042cb825687e7015426c83f30d4911860db854f0455117e22f85051031117e04b84ef05c6209404a805500a6117c062812108d6079c425878b09221ea417582f1066216fc3528f0f0f7e0d24397880b0d3a1a6c0738461096e18943ad8131103d124609080c50c2e212c78786d505ae44e2235c8250922453222fc09709de20942d1800908be11ac0f3445f824e014c425914d200a124c405845f02de1b5621785d700aa014c02884712172339c6da8dcd0db614ec09c8c011dc5117e22f8dac8b472094029805102560604282914d0b46185e3fb880a8b47212c2eb842f09ee1bc436a845f08e11416412849103cd117e26c84f70dda3aec0bd86a487e7117c72543a18d361a9c86a438f8e6e4352171c5a307420e3c1f9850503ce172c42582e30e82202c217846f0d8a1cd419e861a85c70e3c28281e7200a124c2d1850503ce0e3c1d083f3012e11a427786170e8a0154029884b104a0144405833d1e9a3c3c7298181018a0b8c09547459096025402a87a906963f4a30bc0970b4611a4277850503ce0e3c42583a107e6209404a80530e82202c30b87a906960cec6e4816f1e99185e21785cb0bd220dc29d861721721cd4366816f09ed1d061c7850503ce1fda2d1c38f0a0a079c2d14505871e209428285a30bc612422d1d14110311416282838f104a11a48a64505904a11a4248c00908d7126c8a743f3904a1f640f385e307e50e3e1d0838f08d620942d183f38f9613643ee438f871e11ac4128009101e14142459144871f12441f984c1098a130c2e585f50e3204e41c7901d10110e3e00485b10e8e1d043a2848b0e963b8c1c3838f20d61d3a1f9c5cb092217d438c869b001211ac26883a10b6612dc09683f30f1e1edc3da848b0f611ede19986248f1f11ac24883a10b66134425b812d0f1e0fcc15087b70f9305bc3e647b7904a136419987c287e7) (ReplayFast.packedGroup 6 0x253419d81891ef612344b74891891a3e4c44880cf13a922467f98a6911222a127c9cf97139127564448f9310ed22464ea82a10bb23fbc420889093ab27247f989d49f2f294c52888892006292a7c9c2a1019e224c448833b0f9a05f479b488f949e223c067896c88d70ccc154846b19b53c5e78b8f049f1f29343ae888c9f1b3fe45d74f89941a15f450c4f73978a09e41754f6f841609e41344f65851e0a5c3ca4f35890a3cd26e5cb951b9623ba79ac48d1e693d260a090d49e6b3cd47a4857f065e3d4e82a8b469e9315fc5d6473d870e20aa161c73d05853cd62bf832b13793cae19b8f36954b227c0678aa49e5323844da8b3f203a2e82793c47b17ea3ab23facb43203a23923f6c7ed0fe9315e0968c569e3b0cdc3124a7192d62934446901d14e13bf62da85ad0b7216fc0d84efba02a2382779c175063d02f605e81049de304dc25d4eef867e3c12500c5d30b9a28025c3cb57170d3b6606d80eb004d14fe2ea853e9d5f175c81c4743879a1d0a60ac3ef182906b601081ac9d5316ec87d4ea787ae30e22a1c5e70a85076e19581da9cc7132c8574c6f861a31ba72fc02b00b539762f3908a896717bc259430f8ace0c3a575c5af0b6e1524214404180a20102148c327052106b600781ac95cf130c85a48118c023e9a259c5cd10210e0e259838295bf2b7c57584d915cd069e0d3822c8c77027c31d43af808e0df420683ae95e30d6c1b186148b6716cc5784e5ba1aa245c78944a5894a0f843dc4c33885e30ca34ac69505b1396626c904f1e4e3c4272bc7190d360c7a687c3291a1d0d7e0c4835e99bf15a466f4d819b0217c2729c0c5214d38fe1ce8e3d8ad23aa2715c5691ad9389e2e28ec29c3b0ccc18f81411ef5338e0e48ce29c3704c419b8d689bfb0c9c14a90189beb033c0a44ded970a04c44784de3974e162c5d64cab89860fbc1cc841687cb0f943418caa8a7f140c2c5853e9baf05cc0b8872a91532ab406788a89ba3141c8224dcf83ca0a141134dcd8ace0c0a6d0c27f03f9065e0cb8da09b930aa4387446b88d61cbc34d817521fd36d62b89146938f271c2a24dad866e1a926d0c29b06e135fe2e28f3921f935b61ce852c991315442e78c889ad33ca46b1c72f0d361b8c79a4d4d80e209246b34d35804200948288b3d0761343e1808f92951f0ccc19f8a8e850f0d4418d82869a1b02240ce444183e23cca05cc0b9088119561578655209532ce61e81dd0a5511960ee861308ca32cc16749db9396276a510d0dd1441342e26a8f529a1313547c484a68fdf2d5c5cc45538fde154c2ab85551735154e2a98ba09a0b019c2b2822e99cf0c348714ce3987a14a266fd129208e30f41ca908699af40a477e8ff699470cac87682ce993f0e943f54c61864a327a17bc3250b2e012417b42fb855e0bec07482cc989f0abc17d8c5a98530c1487245438a1a150a5f8c2af05f63cca5f6c5cd17092f2e1958ca296d30cac0e787ca95eb01bc02a8281204d21264248d6d1ac6091c6b44ab389a62dba555cb75214a2e1253ccb9109aa2ea2539c6210652313a415c0cf1e56115a232c39b075211944154a5d8b924492516c32d1851285e266906c85bb0e1c16e49f9836e31924efcbcb02c1273e864812a83b7076c07982ce938f16f42d882ec924b074c3a0436d86520db2424c8491cc60934715484984a2092471347fb864a0bda3f7c7ef0ff62bea41ec04721e91c061e4870090730f447b744e98c8e018216bc41b09d107a616b81e88e4f088482640b187921c9a003c53b0d6e0f941e08007016120de1e78002906b3184312482f81061062413c585124920763c78bec90032a9419b8a4c8f7f1efc53c8333142d1fd65088acb066629ca3f6c7ed13be0cfc51647ed86760cdc4e647e58f7e0cec19b89ce834f069c11747dfa1ba2da23ebcaab114e033c4c347bda1a632323dcc4cf08251ebe3c78d868f43011c2e285c70f411e8e02580f48f430df441b41a58b8a171c00881a48f3b2f3c1e683d717a51e56276810701351e4619d89c68e9b27e4529833315591d2652e8a0106662aca3a1c3cf1afd1cde24c848d09d51c460088025076118760c48f2c8bc703c42f1400d8e721d342a7800d03a614b41ce883d0afe2002006c7f5001a153c2aa912b1069178e19684cd20e1165607290708b27075c3a045799d6e3bcc758410b80d201b408544f189960e8c88f435f8e6e336a083c601012601bc03590f880e701a4036860d04d90036006854f108a0c3c39c401f8b6a16f42a1400d8af2211418c801f001a1d24048806b069601cc3d787df0f2a0cfc6f14073803e153c3a4810700ae01cc2f08af480e7007c2a78057012200740fe822b036e00343de884917e21e2200fc00d0a9e1d24039809300de01ac3f3882f0c1618741af84b90fae01ac40e87bd1092209c26a83371bd900363a487d70f1221242a787490632015c00f800d09e217943f3849915ea182c24d849502263e3c0868d59075a08f43f687431b9e1f92278c0910a9e1d2418c8349012601bc036801d020e2bd42f085e30b2607f42ca84f1045a08ac14281b70f4620e43d087910e223abc251879c8f471ee43d183370e212bd604480690036003403585ff09321254305860d21b2067466b423d8a9e0f4411e482f81220d222bcc579105d20e641c85350a6638f241ccaf51cd9))) (q (q (ReplayFast.packedGroup 6 0x3f432c8f510cce0c6c19887af02621e3c4bd899b1316099461580cd0aae070c6f947af86be0cac193832f10c2218c44f8c2a863736940568dd3018a381c175831b040637fc6f9825f00721ebc06944019cb626a20a5c5f70e32197409c86e30b4e30747ce838708020f844c48999029601c420b46fd93420cdc4a6888289530d7c3e4832b065e2174242895103ce25541938487129e255c0c4885f026210c4684895e86bf12141af43238646225444284a886bf0c9c1af86fd155122562ba8aa6910b135455646fd864e079c197835f019e226c218889510be0a8c44281b70dfa153c2fb87190272169c1c3852b0a0e228c56988a08dfb14b437e8527070e228427f85cf1a75221619381e7065e0d7c067889b112a144c42f85ef18ce1a3434786c30e46169c2fb85f5070e231c2e78885114122561af81e7065e0c9c468844b019e2a9444d843112ba122c44a48d1890a0c9c1af8aa8915f0cdc479488b95fe2d1a1afc48b06bd22162af88d486bf217c15181e7065e1214442888b019e0d7c0c38e5a86bf22bc468843112ba23941af8555124a23a21afc4310bee3fc438c81b70272169c1c3852b0a0e0d7c56988e892bb155c6d7903e91af134464d4897912e30f246ac32f06563ca2463c89f065e22b244fc32f0aaa239c4928efa91172214242885f03ce0cbc44588bd118e224626a8f2a9117217c44284850312396c5a74885890a217c24381e7065e22144458b2f026222fa445c487090a0cbc51781e710be0a8c06788cd0862222c2fb87190272169c7f88387036e1474469852b11ae141c56988d49117155c2aa88d3124a2352442c487065e217c4008885019e236a442c85f090e12144008b3a88bf117c1aa485f890a0cac197888e8f93227c225832706560cbc3e48885090e217c067889112d1217e22581e7065e17bc195888b10be264c2188651070e147479181b714e213fc295489f865e1f2444f84851111227e193832b065e1f244428487090a292c448c18920022242442c88512c2033c2428a248f93079c193832f0f92174c195895d12c6226c43084310ca23c8c2fa81b70a2a13fc38c889f0272330c2954963819e26124aec3270f92121455447c985520ccc3e48f7a929b267426a899a922f01a413448f386aa245c4374873864e260c43948ed8afe2652462ca7b117715fc52248b98046004c07a48a9836e1bf244bc5bd0b76040c061489389122a2234fc13108621a7c18f4883826235a2048c09121a6220a43bc94d10ee033c4e4489192e2224c0678a52910f07140e88026910717ac7b687bc8d530d5435386a90d121b4461a487d9fe6289243dc9611882253a43cc3371c4a43fa439cbc504d12086199831e89cf2a541c48a8a876b062486a41e78916079a1afc8ed203a2d2a183c38d1055079e0f38613065e3c9c41084e709c60d7c2f5843f223a0c9c182847d21e23d9453e832708fa0cbc60a90d31ee601fc0e8826883cf0d7c18284851042079c309832f1e4e13441af85eb1e6a10fc88e832b064e11f487885bd17e60ad415b8f99060e0e1c1be87a30a0a43d46bf85270086153c0958181076a21cc52388b910562c02439c87310f228e480e888690e721cc54848799cb61c3645d901d16050c1e2de882109c61344197835f1e6a10fc309911d06560c9c30886070c1a14ac0db870d03be434c2928cab0a9e0c1c1dac97512c626647868996860f0a7c8428b291626291c45c8a9f0312445a0f3c613065e121421f81e70046142460a8ef10ace32d20f3c32f1042138c26881e70c263c9c1af85eb087e447419383b521a60c1c87843b58c260cbc793882106be17ac21f8327001e077c77883b50b7a43c484885fd074e14b2439d01d112d20861af85eb065e184c7568bf51f4120068088f1c8d5726ac436818912fd11ae4008b42874315f453d435f890a0cbc1958327112221e41af83a106660cdc441874d019e3fcc510848913da20ac1c3838d1fda1fb21d0c487074221e4193832b065e1214448846b0d5621cc4f98821091a2ce2439c32f090a21e41d0846b0d560c9c1958891031221ec246882111891aae59d8189118d11ae1d0835f10f20c9c195832f090a2244235848d0d56033c0c48ff317311aae15188f311061f3475b81751cad11ae1d0835f10f20c9c195832f090a22440c386ab02e611aa355c87d019e3fcc2468a0887430c9c195832f090a22441af82a310f210fc30983550d4e1aac344869b0d9a0b04312812d219e12dc26884f70742033c46d846b10f90e8659d846b13e50d7e43c832706560cbc242889106be257c42e848712ae06242468e5b12b90d7e43c832706560cbc242889106660d7c7bd882110ea062424389b086bf0cac1af848d13890d7e43c832706560cbc24288910552184c2468487135e21cc0c4835f09a23ab409683a121fd21e6193832b10f222a4246898691530cac1938879129e26241978485112220862ec833f0c263cdc2fa84d10e323ab434d882090f30c9c195832f090a2244151848d10f22b5c4f387d721ba22a42688f1691530c9c242832f06561f5c4f382a30c263ab40968f3f063d21e6193832b065e12144488613087e22a443c901d13b122a62e985f50cde1c6438b88a90d363aec19f8c4118ae3c12448c891144a258444280cf091a3fcc5194891890e22444b8885f12d2) (ReplayFast.packedGroup 6 0x4ac05680c51e7900ee029805500760bac19884f30f2e11f43ea848b015e33447df85cb01a6242a057cc2f0ef900ee3ea847d007602bc245873b0f3617d439186ad0f6a054e199835481a7014c767877e815f00ec3ea879708fa06040c4848b015b014c028877d0e96022e072812a8077014c0288eb9085e1c6409c8451018a1f842178eb90e3204e42288ee30076031423484f30f2e022c02980510f921ebc02e863f1ea204ac0ce813f109e034c05680af1a82054c6cf446180aa014c02882eb05e20cc414f868b08c230aa3e4c73b12151ebe029805119c211b468c479788fa1e1624582bb092e00c23c0c05500a616cc64a477f82fa36923a2c0f1065a1f442df82ca88fb11f43bd900500121e5c3ea809500aa01441a587f906763afc3a28d15106e390a3a2c05500a61d123bdc49b21311d163a28dc48e87012c84a473d890a00c2386c31319ba31846ec848305661c3477b90ac8e7717442e9879a8e5324ec2c38b168e1b33742df8e6314f9065e18981968dfb0c8c74e427b84f63bf2369c7f10e8634ca354c0ed0d1b0c2c241466f8746132c74f45298b6214a2132c2b704c919861ff8c908cbf09e4133465b80d6026a32ccd75028e383a32bc6090c220dc22cdcf4102c116661238d608aeb450c06782c28a8b174450044479d6a119a222c447088a009a273cfab11d5117622e8ed489af29fc3d1852a8957175468541998822304a054c065033202a2248c491151912a65378ac71a6e2e8a248cafb15fa26347fa8a34891312240ba816f02f63752244c48902da05dc6d344898f0a3672241c32b1b1112067f48b9288bf111c061445593d228141dd89fa882f2d645c7441389aa134c57244038b8e1ca2200ceb71d7a3fda1afce9309223932191cde317650c6e2da85bd0a890c1e20a80f90825079e4a2893c83870cbc477414d836e319a0a4c12d08bd03f615b819e80e3123419780cd11de121c06681e7091a01c40a681c314d203f45bb8131019e449c343868d17c619840a441c38386033424681e71705070e0e180cd091a04c454042a5819e1d7a0e1c14d0386033c0388189019a079c2468df50cbe3bac369875f224e298a0e1c071031203340f3848d090a2ccc5288131019a12340388a51029a30045a84071829a033424381e7065e0c9c30981c314562ad444e8ac30262120c5518489224e033c21886870d1a1b8433086c3183a309c22a83e100e20e1c20b84e68387079c193832f029a03340e18abb113628a42418aa1054a2adc1838892854b070c0f38327065e033455d8483154228a444d814d0e7a3fb20e1c0cd064e2b5419381c309062aa20e1c0cd065e0cac19381c3091a28cc09888a683871234218844b0fae1d7c36786e109ae129a0a6c48d065603344e041499e3a37ec5cc40fd890a2ce2066c1c3029a03f40a480cd0ed215542ab82a5064e2b32152c327124a2b1a0e1c32f03ce033407e814903860a94097868717c61b84243866f0b322fb40988c25095615d45c942a5825e1a3c391868d0cc23c4c6f68dfa838703f40668149025e1a3c391814d0bde0cbc2428ff30bee3cbc2ab88c1124a23520a6c48501fa03340a481c3025e1a34330814d03ce0cbc18d861d05490c6e06680fd065e3fcc46142a59fe604bc34486a7117a0ed459a41c383ce0c9c197814d01fa052406684851fe604bc3438be30dc20a8c550889902620c8a0a6c14d090e0c9c560414d81fa052415180cd03ce05340e181310549070e07e80cd029204bc34686c30386121c0f3832f1156233424088bf086211541c38e3c829b03f40668149025e1a1c5f18487065e3c7418d814d11b50c6e07e80cd02920a8c0f382a597da2102132c101060a32320a6c0fd019a0524097868717c63c7434686610dc2070c243814d00e22bbc24082650806307459d426581fa03340a4812f0d0e2f8c78e832f09021c343098c42838703f40a480cd090e079c197832703862af44698b73026204bc3438be31e3a2e3a0e1c57d090e2e4a0a4c48714ce070c24280cd01fa0cbc7f981491111070e24280fd019a0c9c43e4149831205241ac82570d4e166c7e44149838605247f185cd150505260c486a90a3209942fa859b05821a34330814884cb1c6432e8689029e0a9420481c08387062435485f70e3219740a4c1770291052e3c88a3681fb033424381e706560c9c07e814b12d225844b381c3090a25920e1c189187e32c44b8414b8656121c4d680fd03ce0cac193814b12f60624200414b81fa121c0f3832b064e0334098814b0312070c24289770ebe3bd478341c3831213544c4414b9e5a197c369875f029612144bb414b890a1bf207ec32b065e21c2066c485090e079c195832f06be0c9c42f8613019a00343c0877f0ef61cec098814a819b12a4080832b06be079c197885f0f9211a419383051eb603340c08125038603f4098840112f503f66cf8ced015a03f4016865683870d7c195848703ce0cbc42f832710c221ac434889110e9033619781e709520c147ad810106be0cac2458ec5090a1f2406284690256018c06681c310ce218c434843112ba227c43685f703a61c6409c85a7070e225c29541c3848a1e3c0a0825f04ca367c6ef8ddb015a03f401c81a30cb503362548101018a0c14095832f03ce3d6c195848506be0c9c42f87c908d209146d28dd3015a)) (q (ReplayFast.packedGroup 6 0x10d417682f1066203dc15648058bd209d413b89c690030adc88c44a9895217bc3ffc553092e0532298cf5514f912a65d18b610ba20534006854f19a226d4254832905fe18840ca836b06e229bc198834305360a8c04d83b916f210d426f867b09fe26ca254cb611d721c5c75d84a90a622de2254cebb1746137c254453199a226d40fc814d0992153c7548ac7174629bc2548c5710010ee62728bf8829b2e2c0a68cd10771117e09a845e877326d42f783b90aa62e6c298848b16c114c62e785f50e2e1b645378493167e10bc89a842f0b9e14c4414817d08dd0ee60fc854f060a0ee45b087c51e650ee618281f90a9e2e8c2f484d907723cdc2c48331138d1ede3cb9052829b05346a988de829b17bc0a685530f6e1ffa0a6c14d14de2e2c56381891cb62e8a3ffc4930efd1ede5b49052829b153c5378ba31e26414c38c8b69052a1a244da814d0f6d0b0e21780cf058611423fdc1d505f51fe626c83b88eff238459f901d136902e605c80d90efd1fc618987c88fc70cfc89084d50262358a3ebcadf09aa137c57047d5865e0fce04084cf02cd0c7e19f8ebb17c63c14268831f025a0fca1b6c621032a0db23e4c6211a9d1ef6804817319e11e462638a5c81bb133c06e414b8296275c0a58a8f1445052e0a583330f2227b23ddc31306d11c36076870c8f6b0a3c14b809a8f6702340ce47af836e1e6a3d4d0291df206dc3d3c0c50f373d5481884608f330494112408b865e022a223c21b139d046e14d811a80130024223465b8012196a222c00908891e5e00488868f2b002476c4091801202423c5c0091ee9119600484648f0f00246514785801232ca3c0c0091a6902e600480b88cd30024334477f8012423232ac0090ca91df6004883c8a0b0024282477b80121ef23bcc00921d11dc60048c3c8ed700243ca411b8012046a36ac0090da91d1e0048cde8e7b00245fb473b801243d2378c00921d91a2e00490d28c97002459e439580120e522a5c0091ef913b60048c168507002414144b980123b2204dc0090135009e004802686b7002475a4345a13e1bc42e88c1e85fb10bc2ed85011a750b8e5f584b883730d4c118828504d50376197808121ae05a41f09058815b0c9c14a8483023a0dc204bcaf30b0a2472045c08104d901562be8af880a7028414e4051801242f201dc31306b900c60048ce28033002407780dc802b00847a040098ef60022005c3750355002600a913d001202b401d8215001600c43a38808801702b40048215002a44f4421854f00161c6409c803b00320314018cc6100610056004854f108644f4345800b0a96031424b848f0fc61c6409c8018801721bc2f885d11035002642180092132122c01d830b09260154028822b0016031400a913b0116014c38c408b8e7617d200ac01500a61c644378fa91075014e09c880900333c8440b400b80760c2c02a80510456075c249808b092e20942458325012e014c00c800b0ff604ac165873b030216fc3e28bf3037213dc7c3880f07be12dc26183b283733b9400ac0150aa220ca04ac30b064a18840cd836a802b075c416400980760b8c34580150c42152c0cd8ccf1f4629cc26883310011005639e82e30d1602b401d864b00a6014400a800b093a02543b8834509da0d841ad836302563f1c07a400980120bf204ac7e3012a3fcc3c34095904a1a2c04b809500aa164411d907903710b8e24b82e28eaf0774137474b898e31e2056c74b00760154028830b044a00ec18580ac8e971e1c42190990e9600ec02a80510f4e0bfc11682250ad215940db882d0f7620cc1518c888e97210c2e985f50e321a2415082bf036e00ec02a8051062608923a3c0ed006102b605681d71ded1a2e189803a8a9700ec0298051033604aa23ac62106522f9217ecf370ff106e6004803b018a06e40c0818f12160bf42688ec508ea31a2276c09709da1e02260c0f1145a16fc3e8447d9be613d4717447580a6362a1abc5d9067e3d1a1a2c05500a616b42d282f0811700ec0298051031e022a056c03b00aa014414a80ac82a710bc69d40d3898232b2057c33322023ac201dc03b060a42640578493101102be3d3805500a2034c0a98285068a0d5c05782290ad21e1c416902b0b061dac3ff8461865e32da1abc03b061a06dc3c383450ca21e9a1a2c03b0632210a171c48b0061054e01d831910861e9c0a98497104a1f5475c87230d5a0ce40c3835682a7122c40b40d382a61f5406987a71d6e1c8c3568497104a40dc3ab415380760c3414287a701a601540288153045206dc328878682a715a43c3901d08e9034e01d831900760c343c2878a815f0c3401d40ad839e089201dc03b0faa02bc0568825068a11f44028eb90e421b340a987470312034c788415380a601440a9812b01ca00c20a9c8051d721c8c356818105c61de4668879902a61eca171c8051d721c8c356805500a20aec1ac82e3050a11843cc90c50ca111f6245847c868b124c23e40af807611f43bd8493101500ee23e84970faa1dec01d87970f1602bc23e809500a60144412854b19a20394095818109160d1440c8db91cea0d542368f088a971dec41287d5007602bc23e805300a23b3c2a5848b02560d5440c80c51e8902be02a805306620bac3d4833b109500ee01d8825015b125c23e403b8faa1e5c23e805300a200ec0c081890916) (ReplayFast.packedGroup 6 0x1f6c2c088588fb742042c080cf17b224123dec7bd13e91f3619382950fe11efe860844e8f7b40744404773960e15fc5b54519829a17bc67b8f290a3215f43288a18882f2d4c20b465f8cea099a2c4c65f045115563f287be865b215c494901d11f5037e2dd80df0ee10ab65f98cc7059503be328897c803303bc0ea81c7003103be196866b05a203bc3784019865a006437882ca84af0c4c68240418bde00342a7804104ae154c15687730ba61f345ae8e051d9616f42848387179603140708fd715b90ab602085ef0aa6095c0a6800d0a9e155450987bd16ba381476585bd0a120e1c5e58eb7018a038438c8bb91689095e020854f04ae162480682ad03a620dc29642ad8b12210a12bc0410a9e1f342c4900d0fb62b740e9852d070e2104456883b050a0a545468041201a074c2a7852d070e210445687730ba6095c5ec8181018a3d54156483b865e20ea420c773054221022c4c0410aaa16244dd4841819e1cfa2c4c14d1426217c2c48ba890771184137807b22191f3642187bd8aaa01044164773829a27aa0f2c83b16890106020892503ca403225cc1cd06b510f621e84b885bb283416e8ba2863726f447e8985063625b2020cfaf0a9e010482987598a0e44520f2c1e5124a153c0f280410a0e44547d746f983ae339a32ac1d70e6507962ab852f029a2834829824503ca2b1c32a8a6e8d531e6c53e46579d6e1c8c35683391e01195675b87230d5a1c5c34885d3066615e489783531dbe2df20f2c0410aae0a540a68a0d0ba61aa44da85f505421c6438b86890d221be4189854f045e089c0f282d9066204941ae45898ba617d438c869b05420cfc77987cc847b08f41e683d31a55010602089250b1206dc020814d1d6618e63288603a0c228622c4c773008115462d389a68953033c3ac404180820534806855717462d8459f8a0d20a612a430142dd86760b7479b44a9a01a0c9c14a85510fe22e2a18dc2330af1033615085d31d6e407432888410e4623840db80c50d5a1e6c4234041819a12a40209053029a28340e78eb70e2e1a440a68a0d0b9a153c53782a9067e3afc16c858903ca0c6c77087bd158d010602080cd8caa2e8a020d0530952010406686039e261c5c75d8ac719b60b760b99000819b05345064041819a179c0a6800d0a9e0c4c14a87c9171626d45068b3f05423c4c38b901d1d761a44470818f06ba195c1b883310c063afc83e8639224216240f280f716f2150c18d822d044e0b7421f804090bf29dc2aa8a34909f0cbc618484b89fa3e8c309819904d920f647689bc85bf08bc16f8228906f0e8c156c7f90aaa0ab23fccfad17491f6e4c685551375117e71e8fae855b213c57c414d855a124c0a64443887a20f20a6c443029a155457e8af90b162b8c15687f9091e2bb20a6c7db055a05345d2845f07463eb222fc7db029a20dc0e9882c88871214156439d8b0223f216ec0d708bd0ab63ed8443029a153c15682dd168a155456e839d11150b7616e8ba90aaa125c57e42dd9096125c16e439d873a019c1ef42dd8aaa2b8c16e8af8909f15fc56c42dd829a153c2c082dd1239212e5b2814d0a9e20b416ec1d305ba14b2156c7db08860ab459b8b4f168e3f9c42542ad8fb605341568ba9175e155457e894b0afe38fc59342ad860a110c3ed90cd029a00342a7884f10be019c4308faf0e8e03fc1568e0506624422156c86316d60ab45c948638b163afa430c067029a153c1ce83de90bf15545768ae315f2162c3fc484f888643340a6854f174a2d945c884d9105a15fc0e98b1d0a5a35b41c38af7079a1f1a3edc7db0299212e3fc8b2a8f97075c3e5483ba03a239a221c48b029a20ec0e98443105a1554421caf90b02247241dc48b060a04040a6854f0a4e44241988443090e16f42db852d0bd6171441d8bbd1086212c2aa8aed15fa42cc574484b97522dfc53c8f36908705342a785270b7a2e7c0fa8305020244242db85c5001a130c7da809b00ca08bc57889829077153c2968063009608bc7af812a888717142a7850703f2417472e8aeb088620ea41ec1d90392009a41dc00d0a9e1d0482381d9004d20de2a7852c9067142428580e0905b2e942c08940904b2ebc2bf8b268ee7141c3b9481b83ea026a06fc0df0fa120661cc85248c9714b41cc864a902f1364788480f801a153c337d10f074619bc292850b0f29202e047819c901324fc2c38b1a8fc310bc89a42ad89b210bc1568f0f1e8e031407b87e0897f12fc30a480591f2407449347ff8652410220bc41716e51fee2e3835b0ef11ede657872e8e370e1c77140f380e209b2070c0f301c119562ab8afc8aa33c4c7f0872083f7122c2a9414d829a155c806848b03f5145e2be8b468953155c80641fb829a15440fd85ef0aa62d942a88eb90e3204e42548493168907ee0a6855703f64032254c5171dc508ee2be8b6a83f717a40fc830510020034855854f00ce1edc115414d829a121c2f781fb0ffd0386070802683f719540a68301033629bc2a781fb0bd22d8425488e1174607e4400823b100a2de409888090ff61c6a402c4bf1d523bc211dcc71047519565638b61095223845d1865516f2137c70d8a6e8cab2d840fc84a911c20534006854f0c023aa432a89b51f06123c59f41fb868607ec402835c8ff7162418d46558bd207e418288010b921fec32a480989be))))) (q (q (q (ReplayFast.packedGroup 6 0x16f479c40ef90fa03340208485094a0334069804101de020426780710322059c0968367018a174c2f987190d3621d4624887b131103be2f780cd01a636a42428041155203bc26780710c02188c61840ef9ffa2ae2069cfaf09723adc39186ad0e321a6c066807101a6211c0ee82da81a723b402080cd097201c475b87230d5a1c6434d8a31036e0b6a066c0cd039a034c2e980ef008217cc38c81390d361604840892f10b23c8470e890c81e3387479040cd81a6033407781e10ba6010407841e181de15f416e40f18be61c8c356871902721a6c19581dd0fee293c52c81dd01e1073606686f90399076e15982b10a560e641d38026839b0334637905281e310f477140d3891e033407680d301e21e0427884cb074607340f0800881e303bc06680d301e203b40ed85810afe247c426900b120d03c607681db20ce03c2069c0cd1126414a066c2d5073a03340f282d501a62494020899f092e0ce216ac31b019a079406980ef008228c40db8401092e42043a0901d05a91006200901d092e249416ac5d30be61c5c36c871f0d6a232c45682d511cd100649284008673174c2f987170db21c7c35a89a3131a0b544dd41e581de010418d81e50ba617cc39086cd10e226b44d184db1e21079618d80d3019a03bc02087db0ba617cc38b892503ca140c7e78339203a1fc219cc8c30cae2cda18dc33901a6010421c831b1346267c2178ffa88730ce406985d301de01042f987230d5a1c6434487a90ba601042f987190d3616048408819121a10bc2bc85731e450ce6069833911da15fc445901d116d0ce67d7832f019a174c07780410be61c8c35687190d36074c16dc7f71175034e24782db019a174c07780410be61c8436687190cba23b426583a3067221c44d689a31e22134c4d3843901a60314196433991da0e8c27880e7142e31644358442865b3c4462b8dfa85b7174c07780410be61c643448ef9018a033451881b718b201042e985f30e2e1a4415080fb0ee5033619c82db0afa0334196433999ee174c07780410be61c8c35687190d1228c477c81b7018a1aa482942db891e414c67b80ef00821bc469686571aa503ee19c80fb05b51bc62e985f30e321a2439186ad0f52211a21ecf21070e0314378852a81df21f45588de101de174c02085f10e3210f409c8aa91e4203143ba46f18b7a2f2a21ec0ed087911961d180d2887b076c2c088830ec60ea61d1878110d610f43f541db88ca33640ee81db179639841d486f0912703b43bac30d090503be07780411b5212944c285d30be21c643448ef9205203140db8c59097112964c285d30be61c6434488a50eba2aa2077cda90df203ba229c3990de103be0778da90082129424b845310fa06447aa84b888a7174c2f887170db21c7c35a871902721a2406280e301ae3be44bc877512e610bc3b88453070e0b542928561130112962478aa881df01040778aa909722ac42178ffb10f9038607082ca81df36a407384a509720e8c62c80f1036e03ba252c0410ba617c438c86e301ce12e41d18c59142e03c406981b7085a19444bd897909a61292448c57d13dd21d6150887491130e6457348878e121cec87348858a063722170c37505c1220e2c0890e88032d3c2008b4490c7218c7fb89c290fb160448c487585522582414c67504490b5621785d305a915062b481d71ad909ce13981fc85ab140c56983bb0a820b5441448338afe2a4a40cc92f1b6e29623c0cc6509e220cc62c41db86563e6c3ac852b0b7a076a070c5bf01c10e562b483948cab00743c04509864a1952078c5e301e111761bf845c85cf142440c40bd85ce02f2435c43b1cc50b861e782e090d30a146a6478180221e023c2c3d715b5119666c84648eb333643c2470d8ac21d6232ac3090caa1c3238dc1390e350fe628c886902330c3476e8483039e0a541fc827904f6089408c835c90d314645b4892510cf01047c68de11f12375c800483b80f2368a3e8c5e70b7a15323dfc26f0e8e09b23cdc08b08c21d1e14782428b2707dc14782268a33164c82943eb83aa012c16840e18562038464f86f080a30c343788050835b0fac83a4197835a133c0cb40dd870e0372066cb9d158e2cfc06689b4835b0ca4189818f139d065e0c78329221604ac0438f69032e182c8444041829a06b47c4814d035a2864020857f0b0227c471f8904835b14640d6905318de33dc8298a7d0102174c2fa865120921c8c0db80c50d5a3e143cd8de0835b010428c85d30a9e06b46b681b70ca23aca0d6c041001a1d1c01184931076222c0d685f5070e1c6409c848b0f7d19e614a8fae8a33146433c40518daa00840284589864a414c0e782950b1114662a7800d00820e5428c44c18c1a099a25cc57f15390e560eb8395061a0b3406c874681e303c426087d103c212e2200c58b0801218e67e89bc872b16f415882b3072a425a430cd01168d19e628c804100ce0c34006854f14fa414c1958edd09060ac407486790da9217e0ea80e918c1210e585857f17011f964928fae8a33010428c87e510860e7c2a784cb08320f7c71f8c0c9087146402087e5073e20ee22f80408fcb1464020854f0fca20ec7598d6c907720f43f2c519008220ec71f87e490833b8c465483b829a20dc5ec888b019e139a41bc9f10afe286228cc041092614623f8c42f11951f960a68f530fb7) (q (ReplayFast.packedGroup 6 0xb441638439052615b40d34097812e073c28c4097812a179c184832505a235bc2df82b3023a03a40e381f70526025c5ff801e83ef08941ae81f70699025e149820b17fe0c42024c095091a012404a85eb055e0bdc19285c90f962da40fe856d0a122ef404b41fd812a07e45f840498092123404a40498cf201220e3c10d08fd069e6b7822b056207f2024c3090a1201240d38c85201a0eac2b68396834f0c2416381d70ada069c116827f038d0b1e1848d6f044a0ac46d081c7823a0d72024c5090612012464280b987560b2480640499bb202542e483a900920b1c0e380b887530c2411281f7023a0f941ae43118bce19a42a6419983320f5418841999a460f3c74a40bd80460ec204ac0bd03320c2405e8095075211d410990e287cb165c1a640e18bc603843a240bd812a0f9430f80bc87cb02541d4862101790ea6284849c817b063c07280bc86230f2469240958a120252185c30b1a0d0a6614c8af8847b08f429a85371d1508f672385331c9d025e11e809686170f3c72341cd80960ec205ec30b064a02f41b54095812a06640e687cd0752418a0e6c095093a0666185832507ca37ac08f85b5062102b61879052812b02b41848199093202543e684010b2e3b8411582b1039a3682200c0ad03ae16220e6c3f920c5066624e80ad061e1622056c309064a06646ec885f00a202b43e681cd08723eba0e6c401082506661a782bb0332075c20081cc88270aec0cc834f0399077622b9080833307740cc83a986160c941d4830b0bde0c94109843c83330c2c0ee8325082635bc50d82b103320fe4117822b052607f221ec7c9093910e61cc8fc083330774200830b064a104c6b785b9087218843e4874b03323eba21cc5ef0939104e0eb81dd0b1210062f783f90ad906c616880e90b9203bc3ab8267010a02340d842cb8fae2b7c2098aee817b0b2c05e812a847b08f436943e5864a086c1d4c11f05a10e5e1b383d707a6345a1b3cd1f07aa3a021a9cb6d1706137c5d942dda1de0b72164c2c919a90386231839701c10d160d083e503d50b7668f83cf1d110b5616a82dc867316f41c243338bae311a14ccfeb15f907760ee80ac83cb154c2b68e9283bb1264192830b0f92066c47781e5023e09742be8ba10c420c9418587c91646066618583250b1a07740778299186206648288290815b02b424e432d88462c9218dc4d911e10b765ad8b9709be2aaa16ad0a515662aaa164ce7f1af50ab6277826181320d320e6c9bd039a2b42125d06301de448a0f2c2d1055a098440e41cd975a02b6187830b0c3e02b482940f19ce233fa06fc601098a30c206cc4f10746037a022c04518b1020e5438c471531011627883a30996398420c804500120a9c041808f14ea3b9a069cc150d15033678e8f49025d02be0578a1901e203340f28867015e0104830832b1f6207342a280d901d217cc3ac8719070e04e44fa8ee313f9033605781e5019a22044fa89fd1f06256a066c0d3019a07940578191008241847aa80c513ea287c34e89fc83cb123c06940f1890e034a06dc4f118b2319406d80eb0ee103be19581cd19b207742c682c901d2114a069c0af00820334069886720c20c6c19581cd018a03640748759070e17dc38c813908ae27d2069c0f1015e256c02080af019a034c4f287bd0bee1c8c35687190d1227d4077895a81e302bc83040ef9ff63fcc2d080c50f5e0afa069c0af019a219c27883a3099601042c080d312ae240415380ef018a036c0758f250ee227e2069c0af10ce418402080af0bee1c8436687190cba033427883a3090a132c15380d301e203bc06280db01d607943b88953226e3192077c0ef225907962e884f10996031406d80eb08b61dc463281b71fc621740c4832d068a2552078c0af13c9034e1d18708819b3ec4057c0cd03ca0b7412580af01a60ccc16a831b090e174c02085f30e3204e434d908111d629ec0788b6a866707947d7424b83ca033416a85d30082034c2f987190e461a6c356833314ca092c49a433391d606248048a7a863713c407683a885ab02bc37c82dc815f03344de804105ba144c5688a7b0ba617cc38c868920521c8c356869b015e0b52125c3331d62092c1a942dda0a607962e980cd03ca0cac06980410be61c8c35687190d3629ec0e787f685ab174c2f987190d3628c41508c4900721bac75841e5819a26f415081e50ba601045688c4905aa23ac0678b4685ab23ac247865717250b3e5c9842315f1079663780cd01a6174c02085f30e321c8c356869b065e26f451881b70fee29ea0f0cc5907460a9c077c1df0011034e56880cd819a03bc2e980410be61c642c082cf1219033606980cd00e207940f08041019a03bc0f2848505aa174c2f987171d760c6c16e892510c50b762e985f30e2e1a4438c86890eba0b74478431b8ba617cc38b8691169e267c16ec33b11e605bc63d42d583ca033403880d305aa03940e642d581de034c06681e5090a0b542438071099e180461882db8bde188a16ac0410ba617cc39186ad0e321a243d482d5133d03763af85a7018a037216acffd134d07962e980ef008217cc38b8ebb0e321a6c2be8f8d03ca29ba167c69b104205b480441e59d6215c47fb40ef90fa033406980ef00e236a40f0ccd9039a03a406c8759073201420e6c1dd059e07342de9082839b077466c82cf0f0e) (ReplayFast.packedGroup 6 0x188c2fb87171d763ebc3fc80710fb22c9c590858b16221f4c58542cd85f615fc167408385a2020c16682f9061236b406688b2861328f45208eae85a32a6c45a8b0f076a290a166c2d1116203344c740838afe020c16642fb891e0b1e00c8041058d0be64c8881710c90b4651d857f14ad0b364198aae859710d489a42c7911620f412584e68577063c1b842b191163b8c3b942af835209f433c856905fe20c411741ad899a1ffa0d4c67904fa06a415885610f6106a613e804103520abc19484cd1f5e099c11882ff08ea121407385a3031e0594198812d096617c438c869b064206b20d4c27d055e0ca47d782670b460d0c0d441b1823e06c2158c2ff04f90abe13e8faf064e099c13782790ea60bfc112427f85fe08943a7812a821f0c041ae810f1dad09f641b80411f5e02bc6fe82310ba617cc38c869b118a0c7441241a98352090c2b4905120ed08e614a823884e7222c2d3884284db15444cf424b819e1d5467d85f083bb033c5c4875c83b7278c318414b80a2052c1dd855483af0f6424e41d5968a2cac1dd8adc838306840e041ad948a299c2118a3482d718540b581910c45069e3108308823317446c0410986f22fec69840ad920a161c4f8404b809627fc2ed8a14809717742ef8b66808b11940224019809600645b480ac809700645b4804b03ce0c34025824a81d3080c175404b8232012c5b480ae80970fe482981d702320e5417c87cb055e31dc3098faf009614ac88f85b101d207d41a482ef01660bec3b8404ba0a6075c7d78781072a0be463b804b0732069c17c8101012204220d3c387018a053425985f10e3204e40ee4199821a0baa085c3810891042608c8349189d03b6413880881d30abc176811918ee260c1788109044903962e885cf16bd0066186801881c3411c083401b91920eec46e401982320064195801b09360c92012c9330b0a24da00fc3db020d006e00d8499003d006e00c832b034e0064309801b1ab2009416685bd03b60392012c02501da0384072c0190656414a070c30f09390096246801f8232006419583248037006419583110232006419580af1245006600f830f01d2006400d801f0b723de200fc01f08520464057834705a1007e00d8ceb0032007c00d84c9004a0394871819102ca3da409582030f89009600f801b0032132407290e30322111a00fc4870033006c00f80190b2a133c085401f804a006c0cc80e1003e0b9c829401f8332006c01280e1003e1504829401f8036066401280e1003e02b40d641cf969e3f9c5a340e1839e1e6a00fc0e103aa006c00f8cea83ab046400d81990ac6188c1a381230ca5071e2df8338835b1be42b6410b82160f92070c1ad0332006c0e3830f01c21ee41f581d5003606640d681c70852158c2f087b907d6143c1878023110e414a0eac49b0761071e08c83470246006c0cc86230ca506b60cc801b023201bc00c80af083a16442148281038e158c2f081ac838f04641a387df0c46194c2dc8aeb0c5e086c33541bd805e302a0d8c03f024a05aa0ccc01b18de1be40e3405180a21d22077c5d90c321a54398405193b60cfc4e58a26803709cc00d81d5039e03bc13e8edd056216d42dc85bf0e8e06c200dc2731dba06f413f842903aa29f4085805109060ac40e7849900361ccc41d849b053e16e408c8347091a047c39b81070bf629741368397053e09b4214834703320df4208842114bd09fe0ea827314fa120c76e82b1037a126400d811909360d1c2b1848d023e1cdc15d827f059639e213fc34705aa09fa15dc2dd029509fe69383cf1d3109b63f684010296155428082d50f5a430437d41bd84e6073c399826d1dba16e40de879103aa01cc0288119182a02bc3ef848706a609fa0dec26d092e09cc24180c5039e1ccc08c83470756403420980af071606f42b68553064610a475241bd9dba0ac40e781d5057614bc1638e35048a0a3c60782431aee39a401a81a3037a19943338f670c7e2df43188e510412348a163c26f0ea6066213ecc5104cd09b60ea827314fa042c0288edd056216f42dc85bf039e091408c83470576188c52e827d078e019c1c980af04da1f7c16383231c6e3a5c694803d075109f61398edd0b7229f408c862314ba075408580510562073c3998483018a0d1c8068413015e127413e84110f7d09f615885bd0b7e073c136827d0ada154c37e427d8b7a16fc0e785430fa20e142078f6e84db09f4136840f0709104e3f687df0802155c1c684570d861c8486585f08753017c31f8667037a33bc0d18e550cea39aa1c5c38b07522d02200c74d21be0cdc19d89c883ab07547c0439785960a6474d4273815a0e5a0d6c50d0359041e11782730455006e0838c1500361b521f2c7610ec90ea61c4838d16310e2e1c5838d160108ce3b782330f810e5e8318395823202ba192c0af20c50c4618781c68613180425f42f7815e0b463ef83231cf9041e60a84c3020e009a08cc119009237641ca9052858f159400f42b3937e2dea13fcb4d143a23bc5c1869f150107f61ed83d9045907de83d84b6838f1ca42c18585124102565ab87ef170e134c5b84049812a012408f8c84812b414c024811f0d190126184825d012a12340248b6900920c943e5905281d33b7482940978ada0b72024c0491bb2025c42f832500a203a40e781a783ae414a074c309064a))) (q (q (ReplayFast.packedGroup 6 0x416169816f03de021c67082e91a0d003e23d800e81c700c423a83131a36021e0338054806311d418982950536015c043803102e205b40718de71cee01ac1418e8d08f63a14001800f05d23922071c0610c86198c1a7813f0062062c27981710c7a1abc7b38f61010e0a540718379077e11a4275849f1a6215fc1f440e380ae0c4c23d800f05a639d417481511c8e1a5c73240318626063c23a8e0b0626063c030863f0c4e04fc314803101c6107c08d80691aad038e0c783131c2100c6189818f1c12018431e8f61031e0c4c1bc8003107237dc1058e0e801f0414392800f0061021e0c7831300ae04ac23a813f0536018431e863f1ec2189c1dc8491010e01ac0ab828308fe382c3148d5b06f2000c41c8d5504163572043c49100c218fc3138475031e04fc04380e3094a05d424144a58c52352a071c18f0626382a043c2950626015c0c7812b01c60a6c04380610c8e1ac463a4491862605bc0b68d9f00c204fc0b783b90c7e189c31e8f61031e0c4c02b812b08ea0a6c0358157050636f43148d491a8a0de400188391a7e082c6a343b980c218fc313863d1ec20c4c02b818f025611d4194813f05360a4c539836b0c161dac20f848902ae0ee40b781711a8618a46e343b988fe0ee40bd8dab090718a469e43b980ae385470983b906f220e41058e1688ff38843148d5e88eb01bc20d811a856f28741358a0c83bf127c27541b38ada154c6c94187836e373a02ac055030e010457d405595fa40340ef8a8d009226340c38afb10de1c643448055036e0ada02ac1df151a01244c68055115a0ca40c38afb10de1c6434d80d7099e28d40d980c5031e3d540b2891d025a203457c41df830e2bec43787190d12403400c898d03be0ade6338a3483bf0d3c0c38afb10de1c8c3568055115a06dc06b8a350922251c11882470116247202ac1df030e2bec02a82af15b2160c2c38af303a6247202ac18715f6015456e824b030e2bec02a814d056e27aa02ac18715f6010409f805515e6061c57d8045018a3c940db80da856f2b74067818717b22bea0c3d00d056e061c198848d15c611d454680490c3e343c24a898d115a2b7406780d1146911d657e8187066e28d20c3c48d056e061c6e68a8c830f2bf424c8aed15c6061c7a642b783be11d457e89eb146a0cfc15b8a8d0552126423f8aed15ee13642ae88a921450ade57e89eb146a0cfc15483190c3e123415b8ae315ee11fe57e85d9092a126456e8aed085e136435282d90cf61cc429c8fba88eb123457142b78bc20ada16cc5d905b2436c782438f871e36b20efc01913190336356868f0d4203320e5c1df0396009a20bcac711c206245c542b39a3634742518cec812b025413582b3082e2d8a232c3cf1ce9117e1fe8cc888b70f2421342b3882e0aca05ec00f0179114e715807a88930e8c296444798b201ea221c60b1b050b9e0a68ec0846708cc41f42b78aba17fa148c01103be01fc148409183a601c404887bf00fe1dc48418026856b074c14a8e0100fe110c15b8225056a1dc417344439bfa07c40fa824288832ecc5c18ba71b9612aa15bc5eb056d0b9e031802705ce0e6410d852a887b175c81e8617188d0b460678c4505a110e606d80d6820715848114091801e008c08180910ef5105643e8ad0816f105426b8605016d108e2118b1687f323941fc89b888270e641d3868a87f3033c5a142b7856e446a1cbc29503cd0b8e27283ed05c5065e03380190bd20e5c0cb85650a1e01341ef43eb8f6e3aba1f2c42f0bb634ea1dcccf51bf2384c0018e18865b2e541968afa87533d6c07e422b8456045417543a583f240d215ac2b508810e7e7f289bc812302441a443978bd207e440090ab0f2e065a054c079052e02a2027c063009d0e56879827905d90e4e04d87b500f202a2075c5131bc1013e03f80eb074a013a1c5c06d122d0e16133838184f208921a1cc1b00c10ce602183b086571a2434d8308864b09ac0574321824a047c7aa430f9a3e076c6ba411989b2046201dc295061e00ea188cf5906d509ae163818f058e0bec4a1831118320a541354311928600ee14a803a861f3064135430d8b5e3f6215dc32906260aea184c12f1ca6189217dc51314f90be62c2890885a304c47ce42c7815e010416382cf8a263e32166c5131b6640745a342c78afa00644a1886f0e321a2428989bd11d60b1c7c4875d168e17345c98485052a0c4c5b584d9201e404c198905e858f1f344a142578626019c14a832704ce095c41442b1866218d212ac0cf058a147478a414f84aa053a0cbc1f9032d0abe06b8a7c84fb037c4da419780ce1fa200ec011003900c61898196803b00740184273840a3dba0cfc583164d056e3d283b90135037e2c1899481af1f9403d40838b6220043b8407b81ae020c15785ef0c4601ec7d787f312b2048a03dc5ef01ae0abc02080190106188c7d7832f01be17dc38c8139022209f441e888b1fe609cc06283870a5601ec2dd85b70b7a142c0cf884f02b61efa06bc48f01063ebc197827d03223e44158852b0a5a01ec2de85b1060a035c07f8be705e101ee197807a8563121c25980410be61c6409c8387056101ee295850b0ee201ec3df4083858e020c1cf845e81070bec00c82af00820b1c16682cf164e2c7c2fb87230d5a1c8436687171d761c7c35a87190d361a2404142cf8bde) (ReplayFast.packedGroup 6 0x268a01ec071070e2e9c5408b4d13822db415183e48063074c00b852d0b8a048c30a84110209009e193829501e5005e00b804b03a600c42b38925174e005c29085b10b7a13fc2a78e3f02460fec12285c50a260c8c214803d098618540388afb1766431c01386190e621b7429e83bb16d9009e19887df0ce60b4c1828279004d00f62b38925002e10a4018832303a62e9c290854f1c7e091428980790c2601c420c8bb304be2bec5b683bb1d4638e4736803d0dd60d4c21e40798062048c7138567124a00541918441172900c600b850b03a600c40388111009602bc18280908097142c6fe90f30f7500c60e980db124a38fc00b85210a1616c42de856703a6048c1fd82450b8a144c24e84c71d861f3488f80af05a60c141ca8429004e0a64018820f059100c62d885bd0ce6020c03f8872804f3a0c7338e331d16068c01e8375037e19943368f670d321a5c1c88e4f041e3e2a00bc5671c7e074c00a89250246171479c8c650a560e6405b838b01e60c9c085801704be00c4057868b220e009c05580f3064e02bc03c840d04be01c41c5854f07f6075c2fb830501fe1c5c36c804b10961344054820f023e16cc17583a906621e7c24f872b016638cc7458e8d1b2a399c0d18039021102ce14c81cf17520ef45b740a9860a0e2c11281f50725012e182812510360892018c1d3002e01e405b8e3f021624941c5856700960494093822501360a04191803115f5012e2e2812303a614ac05b80f30ace24946328e3f002a0064025822303862e9c0388387023e2bec05483bb02923642025c5c50246074c29580b701e6159c4928ba718ca38fc00a801900961e8c0598121038601c41c38afb19ca02a41dd8d508097171409181d30a5602dc0798567038624945d3801700f2103412f8c651c7e042c038861307160e1c00c8015028a075c42584d102a205dc112812b01ee026c0fa804b02b61b6c23880a882ef184c038815103862e9c00c830500962bec0ad86db1e3e02a20adc139089e2d244fb888514a1054621684bb208502a60548b2c828b075c5fa884b095e2fcc09585c1060a17b2054ca5b1056269200bc92503a602dc13480170b8a048c29580f30cea0c9c2b383fb0a2602bc21483470fbe0c8c71b8e731af2070472a4017802e074c05b826902160c140548145041e04543c582ea828b0c141c0401783a614ac2e28123016e03cc0388c65002d042e2e2812303a614ac05b80f300e2184c6328567002a249404c814504d209cc0a88efd03ae03cc04c826904860084038861305c617b4085415183ae0b8c60883050f3213f20a2c1d30a5610342e28123016e03cc12f8c65124a01c419386130ace00540eb82e3085205120a4ceed1381051600a8f5b1c7e159c04c81d3124a108427d8349028a045c2444145828a083c08a82eb05ed05160a281491cfa119414c414982e205dc6e941459a26344468a8d0319da0a1c67940f38c2a104413740b783a614ac63285670032048c00a85c5052a0a3c110821f052e05140a4815102b6067415c81d701e63bf423b812b084211e405b415b8246171476982631d8505460e987b50222184c6ac4149924a10a20a2c20b043e159c4928145083a3b320a2c5c50246074c295840b0c2a0964038892500de0a3c14a83991e7205142da906f004e17b407f90d0828b171409181d30a56102c30a8259052a2494295840d10e614ac206806f1e72051420982f6828b01c4037852b0b8a170483782ed088a0e0c057845d06461f7c0e18d971bde05146bc4123924a10a4091823912b1005e2b381d6802b005419783f300d6074c230801721ce0fb43da4017865e00541f98f55016a3d0200ac18d023a074c19784cf010205a469c808b08c2005c1f680150f7d04165ae87be81c706dc35687a68187030c062812f0d0e1a245f186a703721c4a061c4cf01020cbc7aa816903020522060c4b107e102fe2dd85bd0185021e1ce89bc804711641d8400f831e0c4c0078023010e088467240878046063c1898e0f0626063c0078023010e0ca407180c1017e0daa071c3cd07ae33e205fc61f0c16003c1e3802301c6021c194829504261c9c05f81b10c96154a071c18f06260034707408785262ffa011c29317fe0a6c14a8313001e063c1e3808700c60884104872702a2038c1098329022a008c05f864b01820dac115861f0aa6200c15b40c1801e0a6c1e380630442038c14a8475020a054405f83631e860a6c1498f4102b61cf413087e7067a127205fc2950626003c1e380630442084c393829b041205440118135022a02fc11587370182010483140c19006180a05fc4cf06520d8c186880114d9008e08f818f065206c401f86050c1e133426484ad221a02fc2cd80210046030428885c108f213aa0a8c18f0652047c4ef41058236038e08f8d84810f021c3c983130536003c1e382dd042a0b2414a8031020a16740d680e2820b003c18983c705ba2f7c043825d099e2bc2071c3ab0ace1d040d48322810f05c4043831308ca003a043c31302e23452018cd21079e3a2a007c00f0062063c189808719e5003e0188313001e021c68c400f81c600c4189829306f22ffc082800f02e2021c68a4105820a08841048213047a38c472681ab1d25041669085330a76347c1058d06801f0c4c0718031052a1d6c35c8f4b020a05bc043800f19c1)) (q (ReplayFast.packedGroup 6 0x62e254875c830b233c0c1d01d166105de0e980f281b3074c21c409f81ae01f603e80d9013d056e6b38869049a38a2056c6510159054674785371d0d051e0408c04809703140254145830a137427b41438032037a0a0c7190d1204fe16280de82770afc06f40e9842e03a2090ce6f1cea0d44704411d9e9e448c00a90628217319c53341058c4a050409740fb8992213a011c37f004503ce3a08452816313c405840e389e219ba00ec0210039037e04589c081bb3dac33f85b91ee2181c56287bf0b5e0bd206ac5df01f5034e0a685f68183319c09780bb836e03143a08446802f074c00b80d6816f092c59b408382721b8c04140b59cb6299a059c33f215102c626581e081572ecc19b8ad4814f0c14652409f98ca035a04ecf850c45024643b82c4811f08f41af408d8b8a3742045c0871386022c04683870121022e4e1804110de1c5c75d808b134e1f4c82d808f135902364e1804110de1c6409c89bd19ee02144cf808b073e157c4c6826d0712265400a856f0119024604580851e2618dc1364031802a00c2046c9c30b9a25b404589a7010a267c4388131183a1b9437486d10d4217cc620808c811f121c4d1408b99ee022c04780d6811725b4045895b055201044de89c310de0cfc38c8db51d81022e4e18091135a26f44b680410bee022c438839d0e461ab439086cd19ee1e241da89850522034c04e8331030a322c79d89a2813b01042fb87171d7626f43008cf70d4a405c4d1843f06dd02464de896d0082022c438839d098633dc30085c51db626144e18183115d023e0e988f4810b021447a808f136a0214018408f81be021667b808b091e01144de8085135a1e242c088fd054e023c4d388890f29023e2e880411d560f84773408d829a256a045c9bd19ee00541ce4085890a268a01dc18f0075020e21880dc8097133c19780810096022a03fc237005e1bd203dd1331a4101e60988c4080eb0cdc173406f898e0aba02ec7051cbd00de3e18e7a8067023413b8ace800b00cc6fb81130122341c002830b011e36340168f7700b500166d883fb000a39240198df707fe0ff46b28e45008e18ec03a403382e600cc041830a8067392c02a8037092e038c0194037878e00147248e4706f2023c6c6803707b60f646838e4d005a016c006863d1ec20f0411e828302e2390a019ce45000a392401983dd1a0e017431e86af03be0dda019ce45000a39241fe8e471c9a116c36486c70d6e1afc3808377047a127c84d4005800a35940378df7011e36340a38032800b391c0378df7013e001403d806f1bee103c62e8c5f00f2056430a84f901c60b5a03cc00500de37dc05d80b4800b01ec0028e45079201bc6fb83fb1c9613d421286c906861adc03c8d0680f701bc6fb807b0836027203dc07b00de37dc0b68ddd09620fd203dc06f013a37da03cc07f016101be03c806f02fa392c27d82d700eb05d46ee406f800a3914037863d00ba029a037c469000a39147b080b11c8d001600280751ac900161be840d008e00140378493076501be00283d9006e10342ce8b5d0efa01bc0238037081a021420d86e707ed01be2069068800b00dc206859d008e02141be83ad075e144c225808f1b1a01ec683802d027e391c122806f079e016c31f8f510cce03540558005039606fc711407b808e00dc206859d06fa0f6c1d683af091e125449281d300f60cb2019c0911a0e023c6c6803306161024396407580ea02446834075816601d405b8df680eb023c6c6814700e902de1be80b3011e3634019805b0c8e1ac403c817502fa37747258c75018102ce1858091824a024203fc46d00fd02a61e68054814f049468340a380ba306c22f409f82da377203ac075013b05cc72540758056397c31f862700ea18a40b683fb0209023e08e8df7021a02d2044c04103cd01e60898db0806f029c723809d1aca02240518df7011e3914203803708b61b2436386b70d7e189c058807908d2127c85b408f81120f6c0548054811302746b28d070166029c04e8d65080e3914044808f011a391c04f8df70a9602a40fe8054813f3594683802b015202dc071864d0d821b2404f8e4501e610940b683fb07fe04166ee878d1c9103ce2799073093e102403ccce900ea34c403c409f880e109a04ec0a9013a341c03080a7013e37dc07180a9011e191c358842b09e613ba071c47b016b05bc6d840a7816a029c72340b381523ddc72f40a7811a023c72584f51bee13b46b280e31c9203cc046808f09ea37dc2768d65014e3904059808d011e13d46fb84ed1aca028c68380a91f29038e27a8df7014e3904046808f09da35940518d0701520de41ff80e30cc2193432486b70d5e0efc26983e281c7023405940b59c96038c6b281731bee028c08280b51c9104160518d07005602a438180f3811e0fec20380f2816f02a405b40e381c6392a079d0691c89038e04f81731bed02de1448e5e816b341c01580a9102902ce12282510492388c6108e3a80f3363403c8e4881530c2c05180919bee020e0b7807f822a36c203cc13f0286377405a813a809705a41188ffe807b0a8c2fb87691fe2038c391403183a6035a013c14d0e55005e0e980170a5a249471f803100e217140918027070e38142d884ff0892005400c9093007a010405783050bee3a2438c813900aa075402588cb0776239a025cee32286) (ReplayFast.packedGroup 6 0x45e883fd17aa0154245849705ae05b45dd400180022efc0018007045a045c0b78bb6800f00d45df80550aca2f4c01a8001178605cc5eb804d17a2116c0b886c9179a001c38a8bdc809b01344e885c50b862f6c0208f4e809b000401a8055000642c201ac0330002000c2e285a50b86171c1e3804d1786014c5e883ab07f6016c1148225178215b40d0852f03d60d143388677176a1afc35d87a117a606345ea83791a620f142708bd70f26045c01a405b809a2f4c1e689e080a701341e48bd2809b00041e78c63079e01343c28219193101361e38001000617142e182290ada2ec42978f5718fd00ce0018c81022e049c601816f186d0006000805300b600cc0268245041a17142e180890006323c62a824718f900ce02d80010066013618286748067016c106805300061844133805d179e016c10680030c22014c133805d009a00ca02ec5c300822522026c003191e013462a405b8006014c0008033045e17142e1856d078e000c6408c4d04a600bc00181e31901014e0008201040a329402085c303b500ce0198201179100ce000803317b601042e185c500062e842e48611045e2f0485d82670cea0b7c1728035979a05ec5db400180a600d404c80030002014c2978611197a2f3c0368ca50402017a026c02f04a6078a000c003012a07cc02e80530a5e17142e48099197a2f3c036804d00023154017805b0c7a18fc7b086670eb633043d081af18fa212403f857d037d02662b2820d04be015204ac053006901b65e783df00a9017e1378c550f4200bc02d8cc1047e320a02ec0530006323c5e38c87079e159402a405380ba000c0298201190101760018053178e0f5c2978c4b1d4e19140fc868100bd014e2978053001607e41e3805d00bf156c192855880bb1a8c274405380a601541e68bd280a707e429785c5078e014c86583250ab228345d186bd0bea1a0c38b87231d7606c41464053878e000c2e286110b8617242ad8ba10dfe3d845e482011782014c85d826f17a61e843ad8bd480a72f0428d8bd0806b2f6c019c20d179100361e7805480170f5c02a400380060154006800b0f39003610e8c99043a08840018055079a3292005c00b043e3262005c00300aa0f3c005809517b60874652400b8152000e3088003001a002c0198271022100ce005800300da1db4639400b800601b4308800d00d20f1c2e285c3040e087410f821118d62f6c63e8bef18aa0444119824d00ba1d9c16983248007014c105800b006a014c1e380330c2218242e185c700be019c10f836b092e046c0eb8bc91876001464b8c99000632a438a841d1942327427a80a280bf1594029400b80a608541058067043e00d41e380330b86171c24b81d700be002c61d81711925002e0028c4d192e326400586f31951017e1698005179209046264035806a014c1e3821f00ce082c10a8bc9000a31340d0802f00be18f47b38099192607a40898c06813342fc1698df0806b066c2d2836106ca014c1e380330c1e16b42d58c9307ba2f2410582150ce6001462681a1005e017c31e8f6703d2301c7b481f709d600d46504095843e08845e4405380a602540578041014d02562e285c31e9d014e08d84970626329403385c50b86014c0cb814d174e326429984291951014e14d829500a62f241e380610c8e1ac41ef809518ea069204ac5c50b92013408340538066183c2d485a50b5614bc2a4903b03fe107c57a84b5006a2f5c6628cb918a606f465f40358b8a170c04a40338066081c1058ca5006a2f2464c83d109160152019c5a900a608ac02a803500660c4c131403584d2014a019c0530066159402a8221043e098a019c1fb0f56014c29784690b5200cc14e80a50142423c10381ff17922fa46268c99006a0f0a019c5a90b4a026401941fb84da07ec147834a84db09b402985a90b4a087c103854884e30854652426d83f6324c2e180af0fbd09a62d485a5041208842a4425b87f633a20fdc0530b5a07e45cf41db88520c8c654405380a6170c2e28221043e08542b68469189a2f2401783d919320b8464b40538b8a170c0298397090e170c2e281fb0b86171c02982850b8a172465281db167e26dc5c68ac9060a283c7b188e30b8604720edcca5043a2f6c13485c30b8e014c14285c9169a037c85d8b9515aa160c2c28b2503b60c145f78a1d01023d8c47742418342292461c40538b8a17240208429199609b4120827118aa09cc13b832505a632942c1857d137a06ec10382ff043a31ac5ed8df10ce2189c6488bef04b6014a13bcb9d0b162e8a139c5c5173615f45d2426d808210a4665804118fa15c42e28b9d00823294182832484d331541088ca484c72f2412fc3cf1931035634980d4817728c405d8bfc84a322bc0c08337061103ee310812301f5092602080190496022a121c9ad016e234a11ec019011508e67c78876815b02b447a41ab835624320adcd6702b616646b54237844608841ae422b8aca423a10bc8e10116092c59f41ef836e07ba007c00f057507be13e865103dd07f602082af036e28c40f7c891141507860db8019039507562c088ea839717bc31c80de8387176c3f04093812613ba0e0c0d32185042e08589ac8373036c24e41b199b60cec356817306a906b6198830882c710ec0b141ab8b0229ea0d4c4c70246201a0d1c2f9149906362d485c51611)))) (q (q (ReplayFast.packedGroup 6 0x326c2688fdb04c900e682981e1007100d64a5804120a608f401a8039036e1ff40d54035835600d417f894b008221bc38c8689210208f46339127036e01bc065869b0d120ca40ca81ad14e500d64a5804110de1c64344823d082a06ac03a8ff50546319c2b880348197075442c403981e600e2060cff3047901b60bb806c812340a46338090816f030406f40a79082230a051c49300bd02766458b04812f034c38b86d907763c7c0be847281070bec041832501a61c6411e869b0d12250c289857d14f6012c6d94083864a08f416780d3010615f439086cd0e46250c53d80cd01d60c9c05381451725020e11e832501a61c643448717000e0e8463380830a2a025a041c083090a08ea041c32501a61c6400381390106015485085168133132c88f8008810715f40418493059a08f2041c325128617bc267832f0102020c7aa8169031e037405140839286124c11e832501a61c64040832f0e461ab409c85130bde03142a381b708c20a1404180cb0132125c04e4083830206440c7808306b22ac47908aa8816b12d400340978ba20b2a041c08301a61c6434481010bde025c18283a503f20a7c8728f5f024a07e400c8225036e04ea04bc033012e1ecc05b8349016a01c4041814d01da0abc41d819c81db099409b8101060a08146e081751bd102de04b80330f660d246148082812f020c2f78301091601540928096816b0064242808301a61c6432e8033030202d42688fa5000e03b405b80fb09aa26b459b88d3019e053a07dc7f5137103b606987190272161407684d510b623fc152892c81db1614069871902721a244d68b3704aa214205ac1810066020c24280b4816f201442940b5829a36644d680b70bf2090a019c0330107122c0244033810633440c889ad14ce121459b803301a61c6409c869b0d1205340c7818101da16142c180fb016a169c02587dd152a094458a40fb8d12147408540ed8322020c0c0818f01f5020e0c08191090a063c07680d30e461ab40a68d990106042436f8aca8213060406987210d9a05346cc84d10211020e06987210d9a06040a68d9909a2020c084ccb11f4a001a041c18f029a034c0c08d990b0a1c8c35680830dbe246a041c485032205340c08d9909a217bc041843f0916326a041c0d30e32001c041819e81db2aa459b814d1b321ddc069403399a205340c78191090a0604309807102ba05540848585016a03b448888f7034600cc49640b5927202d448940ed81a61c6409c814d01d9042606987230d5a042406987190272053407d80ed9b321344756800709aa169c79880ec82132aa4235835481f72af405a8b8e819718143df8ac502cd018607d806114f90326067883480fb131c03e40c781a600e205fc0bf0ee102ee2c28b3e815b23f4067892a8097319c09781b70095000600082b8814f00040d340a3800205aa050c0010ef102660008ec6812b00040af408b80021c72044c001177901fe000881080fb000476d407980021852036c1d30071017e024806d00be011424285ef003200e40db80c50a8a203c0a085f080db012401c81b70032074c056405f809200c47d78049007206dc00c8015039500e602480d7007201f402480d70072133c00a8041003217bc2fb87192102017c81080de80bf1a6c05783290bde037c0e5894b0356063c0b2832b025a0cfc6129061049e240a01cc0490872015400c804900821d0401c85ef03821c5c75d871f0d6a1c6434481cf20f2037c5a38b4511862d3c4fa8503066614fc06390291df2032c791853d165606841bd862d090e10dc3e98b3680730064024804101ae0fec3a090790be21c7c35a87190e0e17bc06f824b11d6220447388f1054228c45fe85030b1614fc5698039019214f441181a1086610c431581090cfa160411a857a80bb130c0034049815e414c024806d00ba09ac3bf405d84d601745c5805f00fe01e4003407f80be09ac7c48f130e2e0c7c53740799e261c8436687171d76173426a83b7196101b601d805d00aa09ac2118b8a80bb0174020805f09920654310829506da0cc439584d109f9018600081950c42051c7638c090fa9017e1358ba280bb017413580490082017c50882a10ba6312424783f880bf0004020832700ba09ac024805f034e001c030886f17fa1c64344869b00f2123c11c40618002017402f832700c2069c00384c71db63d741358041139a04c43208c2d0446308a030c26b03f9017e020826b10fe237c150886f0e321c5c75d80010d36173419381a7111a001c4118eef067e0c742bb84a080bb012413589b480b7189c12d40538bca17fa013c2c900a9001e0038b79004e014c49880151085014e1229064806721bc38b8ebb0e321a6c78e81791a6d009e0198027170501361c68054804f233c0138249166100d639186ad0e321a6c4a38be121c1009e2478b75009a13cc16a803500662e0c5c2802706822982026c033170600640458485006606145c140338032269c246803316aa298406880cf119d00d601a804d17060b1c5bc404d806a2e0c0268a03119e010405d8182809b00644d340358032269c246803316aa280c0c588ce8067125459840078afa2e02000c00702520002003c001024a045461d816f180d000e0ab88b8800300cc01a800100c21914342828b0c8e1ac409940018002049c5e44001809a00d45df817317ae) (q (ReplayFast.packedGroup 6 0x36c10d807a802f123c000c02f0002006a003c04b00be019c0618073071d00060a18035002e018401e8007009604c400080c8800f03440198071024600d400b805d1862012c0558061007a000431180c9015e001a01ac033009e048c03e805f0032037c00b8061007a01fc06880390106012c148912705a21a1c02e80ab1d760234040806d207a3dfc2688331016a02dc01a408d8156141c04680a1082602dc0e34083924a013c00b8019010610a403681d31bfa0a5433a8313044a047c6ca40d18096005c034803d0032037c04180d081d70acc0068e871bca128c74240d98152003468f408d8156023203dc081085201bc10280d900f5039e06687c68187012c000801900ce030c06f40318e1a00c2009c30700260df441740d99d060364745400f8932003a072c04d05f9003e247800f0032020a007c6210992065427e8621001d037606e800d015233fa06eccf90016387a003c12d000d01561e4805481b30f2c02a40d787aa0152069c3d300a903361dd80548197127c7a04007896e001a063c4bb000d031625e800681830fb400340b787de001a057c4e3000d02ae21f800681471804003409f8736058a04ec4a70dd21b2c350873510f102662fe8e08812f13541ab4085826a001a000c0010155020e0008148810300045d3407f8002211203ac001124501ce0008dca80df0004191406d8002378a034c00116d9019e0008ad480c30004477405f80022e52027c0011765012e0008a808083000450e403d80022d3201cc001175900d63458f3a8067000483140318002079a017c0012245006e0008f4e802f000408e4009865a000600b803900be000400d80170872002200dc009002e0e8c83b80d30e321a2400c85ef036e076404c80c5027d00060008fae8013414c000c001055e074c53e40018012005c24780310146124c242800103a6071418281d1036e034c38c868900aa0064085802f10d6006c3458bf5074a020c07280d30e321a240a6803318ce0afc52a8a6b0b42025a019c035010600c400c897f0d5625ac19a8c2a805f005c05180d30e321a2432e8031006a006404180c50f2a0b1460a897f10da25ac30e8006803700040e881c5002e00241ad80a310d603f43cb4009802e123c05183050002074c0db80d30e321a2401880350032020c03580690ea21e0c1628d0d0f1d000600b84cb1ab200040048209041600f2004c017014600d40178083091e0c142498031008205342f7856d045e049420b8e0e8003005c0518305008200bc24985ef000215b41134001802e028c1828493006212140208033005e053402a80830bde15b465380091d1244142318001003619640d94041802e00bc05180d30e321a240a680350032020c0fc873900820a7c025868b10d60c14062810d023e089416082eb050a0ac44bf404b809e005a020c017009e005c05184cb006607e42f48035060a40b481a88011ab2043408a866912b221ac11287fb036a0964201403d802e028c249803b80aa0c1416e4033807600d416d4009802e028c0a6849300aa132c182804f06ce047c08a8467001207c42d9403180c216040208031002e00e402f80d30e321a6c34480350032020c019803d12fe012c48a403d808200cc82980390062005c02f814d003200f40424033808200ca030c04101062e72024c2771735010600b8031013e07640e483a301ce0262018ca7d00623eba01cc493002d00d601c80d30e321a2401a8017003217bc0d580b720a500ee2478016806b00d401cc0a3002d00d6193829501a60bfc38c869b007206dc11e8267070a08c413c810f06621c4c01a403981a61c643448017003200d46338084806b00bc019c08314dd00be06c8017806a17bc01781d3002e01b406b8073060a00cc15a84870c4500ce01a802f0072010411e824b00623fcc4658035005e249425981d302ee031c38c8139007208f402a806d060a10bc77183871dd213fc38782bd079238b2017c039006a08f4041806f0076034c38c86890d360304062802f01023d54025803318662952017c0390076034c38c813901060124245802f1dc62d82017c075007600bc024803901820314030830500ce04ac041901f01ee1134245814d080a0464582407581062e8a030c03b0092122c01780d30e421b340c0840501062c6c04e8b0c809300bc02a80831716020c211402f80de00ec06987190d1200d411e8191005e0b140628530805f01bc01d83050072064401a8061029a09140db8049005e0fec04084611eaa0c3c4c1820b033100be1828497029a0b4c2f783ab00ea3a0468b856d005e016429781f90c7a00147b381ec80eb034c38c8689092e015401a832f0992018434d814d047a020c1c48b1b152e094451f404980de00d41908a7c807702bc024806f006a0064041803b03de095a037c0410032020c10b4039806a17bc037803903a6005c03680d700e60c1403a81a9056a127203acb4f006a00e4036892500ea073c173407595520cdc527406f806a020c0bb8b3e8073020c59f4035808200e40698719006a06dc344823d18ce06aa01ac94b20a600d42f780f300de14ac2dd85bd00ea0c1462d833111ae1caa03ad05301ae03cc01a85ef037101be82980f301ae00d42f781b920a6035c01a80f321020e1c3e780070986034c38c8139089e10b488e8413074e252c2f7807f0ee2) (ReplayFast.packedGroup 6 0x2d6c0268caf01a9017e02f8ba881033c6465d407f80e20baa03ec2030412197a00ec01d1dfd00062a7807d001a000200ec4d309be2e5a005c05103920072004c00b0011000604c800080fb03c4000405380a6000203dc00b082901d6005880a80e7002c6f0407180160d22037c00b1e3501b62f2800080d71784000406980162afa032c00b156101860058aa880b7002c563405580162af2025c00b130900fe0058acc807b17fc00040398016277201ac00b158100862fd8000801f003c461401386320002008c001005a159c02c83ab00b618fa007c00109322d3c0058aa9166e0624007838f149d003e0188b2a8017000418a800109360004022801b001e2cdc0058181091a004c4fa8b2b169e3d3419f8a4e801f00040078f9f0b62159c005803f002206042468013008a00e4010803511b2281c1509033058500d626c84f70dde1c6c292402180023e7c2d885670a26004c01f8039119627f41508021070e0152007c001091a003c012c23b16c1003e008800b030200fc01c842f001e136427b86ef02723b8c7db804d11c1003e0098045007a00e40078b8b140e2e44228881f0d9d00460008011091a004c01e8039143e2ea45d18b6f05421774026850102a500460008013007e00e42b38f9f0b62012c1c388f100ca287a005c001091a002c1c38011009a008601f80130072012c4708a0d03162d82008c0010036002c1c3861f1e1624ac2c2804b167d002e000801b0016187c785908080170004012848d007a00fc00580111bd6172c01088e7119600d447840218002009400580111bd6172c2468013007a00e42ba82a1143e284c01a89fc8023000400980390a9e159c00880cf0aea1bdc2cf82a10a3e2832008c001091a006c01e803f0042239a005c001004a187c785848d003600f401f80190022002c2b388550043029c36786d9119610bc2ed80cd063611ba005c1b7002600f400d8021001500460db802100d201840084069800200e4067873f0b42450c36b868f0eba1b3c30f8f0b002600f42b3806914190046009803d007e04ac008810680c30454009803d0036002e083865500150096000861f1e161234009801b008a00f401f8039001e2cdc46c80250ace3e7c2e5802100d6115c36786d900da04ac07b806f0aea06dc083865500c101be0098045007a00e42d082a113f61154239406d8002003c00d8045166e123430f8f0b004a159c010806b08ae1b3c36c80131f3e172c01f88d9007a00e4008810701ba06dc2ba85a1054227ec22a816f08e501ae1c3800a804b011401240658542015681985748043000430f8f0b091a00fc02a80651bd616c4035835d0426149c010885680d70004246805500ca00fc30f8f0b181a004c01e8019003601ac33a82090406056c056885880d70cc4009806b05260d32035c00f002600fc01c80190036089c0db809100d601b47ef868680cb0004007803f0c3e3c2c60680130036011401c8019069e088411b821b00d601b419884d91e9a1a9439782ad111e1a2434d8e0308fa35cc08282f280ab045408f8d8702de35f2009c0010026003c6e6861f003600fc035806d09b201941c38055030213dc7a686ef066204e41b48ee312510156000806f007e004c30f856b00aa373400d8065017a04dc388830300323c2c291827f053603e43c7885680cb000430f856b004e01560008dcd0c3e0494785905280270004037861f0ad6004c6c780551b21004e000861f0ad601bc6e68303007e006c1d58033024a088403283391e16110c009406f8002187c2b58dcd007e006400d88b9039a000424d811f004d01b601f803900362d3c06788f080d7000400d848d0072232c0678b2a801f003c01f803900362cdc06788d88023006400d8010804300e400c801b019e02ec05640118022008407a40698376250440f8904807f063c01f40678baa175c5b2405f89b22e42028c567000100fe00083290c3e0dc401f804f04260854017403f80020ca430f8371052a0004028861f06520dac1b8827500be00fc052811f02c20884035809b06060982030c0010a5237aa02fc001009e006c82b805f0ace3734083801d8caa007202fc04f00a2006c05c40518002187c028832906210146000861f06520dc4267830304420974768404f8936000201ed057000100e600090570032006c4cf803d070e00e400c89b5009700047cf8567203500f600c8045007a26b2022c499000100f601e80418032270a01ec031003200f41f589a2807b00641cf40398002126c0008019062e12644d6801b133e013401c85630002006424c89ad0036267c0268031134626ec2ed80cd09b61f1a01cc001003600644cf80311346187c78185ff138626ec2e5803589b2039a019ccd3001a3642018c48d0001002e018800b01a602a46954031806234bc02a8d328063035c0068ea0805f036468c80d900163a2200dc4950001005e00085e10aba3ef2004c0510802052c3e340078ac6000600b802f001200cc0278001090a001c03440098002123c000848500d2013c025803d003600e4018805f00821f8c04b80b30012060409687d500c1006e0008493006601fc004801b0002005405882a7006a02dc3ca40358002132c6ac8045013e1e52018c035000200c403a403d8926000201cc0350206006a01ac313000210a40378493005e079400083a301c6))) (q (q (ReplayFast.packedGroup 5 0x454022801500160024018810d02263da4007832f02ca133c53e400f80120434018801b009e005400c800f002e013400f801d135a2d6c46c8a07085e077200fc019138623c40678032803b006c0078031001203dc00c801d003e204c4d1401f8bae10bc26c8fc4803b00240868032802f01cc5c540158012045400581d30e820144070400b80160144829400b809e002408a802e8013013c01280510016002400b8203005d002e00580250012080c0288015003a007c0bf8036803f00d4022805e803b0054004800b040600d4022802500a20984385808f00bd005601a8469004a01440228015055a3a3c0548e86802b0094004800b024a080c109803508d2014402280150102023c01f8193024202a473d40158012002c1018005004a014473c81510325002e0128051005d002600d802500a214b41c3852709fe1d0401a801900122d3c4e18a1f01322ea2004c0250e8201448238107023e149c2968043008a16c401e860b003e1bb42db801b0112356405f812d0c1a0e1c2dd803508d2175c005801500fa003c1138ee30d9e3aec370801d0f6a030405a84d10012186a005c0250e8201448238107023e149c29680430b6200f4305801f0dda16dc00d80891ab202fc0968771070e13fc00580350072021426f84352152027419d89d2807300640078ee30d9e021c41681c30355002e005801f804a1d040289047003e14b2005c02500a21d0401a80450036002c0308107023e018c293852d221a16ec2d88387007a3b8c305860d0d9e356437080bf025a007401f80cd0bb601ec3e387bf09a2103405a403580ca00c401a802500a2011400c89fd13462d6c26e806a806b00d40128925129500d601a803116c900d60418031004a014400c89fd134600d42c58b6a806b0a8419d8fcb19ae061c0774025806200940228041011a00d40188067009e006401c89ad1722281c15080e5171500e601c84d9009603343e382ab009a1b145068735209d012e5cd804d1dc61b3c36b8091142500e601c803f09b2033404b805a807301a402a804b0071026615083e4812f01343e340919d7606c2046c01b10c10106020808380622dba020c01b143e2d3c02082a1009e020c0728ba2810700d45d4406580620192025c42f003214040268ee300963f3c3674035809e00d2035c2a10676428c7e6818705b100d653e801b006a414c0358007007a1834305870921ce0e1c38880bd07c21414443859310761d0c32d812d01823f744304073811a016a01ac035006201cc041808d91c228345b08e591745020e6d980311f123e342be8e5916d500d6022804f0036281c0188019135a2cdc15080351716) (ReplayFast.packedGroup 4 0x1cec0198d710006031a008c0050012013c02b803b00a20004005800f03be006c1d583fb001a36ec02c81750c7a3794357858f1d0a0f9c2be8048801f013c00686b31b75002e0278057004d00060028057009e009c002804f001a044c086800901fe015c01d805100360eac000803307f631b4008863d1ae21abc023840d0762008c742837307c6077c0054005801201b400d804f000a077c78c80a3001e106c00a803b1a32009c68d802100a20eac1fd805d1a6204f43278017021a044c6698cf302da33a46768ccd008e022c03c815917e5005e02780090076014400d83ab07f6008400b807500fe0254102820b199a340c03b8d12802f33840b78cf2802b00140378115001218cc0748209041e014c00b84c10029003e84e80931e32026a002c429000a007c08a821b040604940478b65001e05cc0b78dbe800b00240278005005e00ec68e820b003a0094004402f80120454104802585d609d40384005800a3484748811502fa370a002c005003f34746cd801d822605cc6794005800a045400bc00900da09e4178827b05d5001600a8245024a002416984c100a6083c002848108fa380c76f8df0802b414c004806d009e014401d86ed044e04540fa807105dd002e0058bf50196133c05a400f9c1238342368da4801703ac06240098012)) (q (ReplayFast.packedGroup 1 0x6018804f000a003400084291d150006004804f000a015c01d80510036000400580bd07561c440068019001e077c02e8011005200b401583b10046) (ReplayFast.packedGroup 0 0x4c02280090002000c02780070075000e0008115001201b40fc80071755))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25272 : (runProg 6 (evenMask 217) (s25272,get4 s25272 0) p25272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h3 h15 h23 h28 h30 h40 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s25272 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4544 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),(R Z5480 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u54 Z1930 54),Z6188,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7427 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4963 u56 56) u120 120),Z293,Z293⟩,⟨(R u71 Z1174 71),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2270 108),(R Z6494 u28 28),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3546,(R Z7746 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z529 76),Z5215,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1426 76),Z5715,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2509 57),Z6792,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3795⟩,⟨⟨Z758,Z5347,Z758,Z758⟩,⟨(R u65 Z1695 65),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7058 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4646 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1015 84),(R Z5508 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6252,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z3306 126),Z7478,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4986,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5609,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,(R Z6558 u28 28),Z2308,Z2308⟩,⟨Z3596,(R Z7801 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5265 u56 56) u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2589,(R Z6847 u28 28),Z2589,Z2589⟩,Z3863⟩,⟨⟨(R u1 Z814 1),(R Z5381 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R (R Z5860 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u57 Z2947 57),Z7179,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4720 u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5537 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z6328,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),Z5016,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5635 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z6666,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3665⟩,⟨⟨Z653,(R (R Z5304 u56 56) u120 120),Z653,Z653⟩,⟨(R u15 Z1569 15),Z5777,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2637,(R Z6907 u28 28),Z2637,Z2637⟩,Z4074⟩,⟨⟨(R Z888 u20 20),(R (R Z5415 u56 56) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5974,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2964 121),(R Z7255 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z4939,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1114,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1114,Z1114⟩,⟨(R u108 Z2175 108),Z6416,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3456,(R Z7633 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z476,(R (R Z5044 u56 56) u120 120),Z476,Z476⟩,⟨Z1373,Z5673,Z1373,Z1373⟩,⟨(R u15 Z2414 15),(R Z6754 u28 28),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3733⟩,⟨⟨Z699,(R Z5327 u93 93),Z699,Z699⟩,⟨Z1640,(R (R Z5804 u56 56) u120 120),Z1640,Z1640⟩,⟨(R u84 Z2696 84),(R Z6949 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4196⟩,⟨⟨Z910,Z5438,Z910,Z910⟩,⟨Z1871,Z6044,Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z7337,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4578 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1002 84),Z5492,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z6196 u28 28),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u126 Z3200 126),(R (R Z7446 u28 28) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4969 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),Z5590,(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R u108 Z2276 108),(R Z6508 u99 99),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3564,(R (R Z7752 u28 28) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z574 76),(R Z5225 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1431 84),Z5725,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),(R Z6811 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩,⟨⟨Z774,(R Z5351 u127 127),Z774,Z774⟩,⟨Z1723,(R Z5839 u117 117),Z1723,Z1723⟩,⟨Z2825,Z7073,Z2825,Z2825⟩,(R (R Z4304 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨(R u84 Z1019 84),(R Z5513 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u56 56),Z6272,(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u56 56)⟩,⟨Z3320,(R Z7512 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z386 u104 104),(R Z4990 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1248 57),(R (R Z5614 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6566 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3616,(R Z7830 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5273 u117 117),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1542 126),(R Z5752 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2610,Z6855,Z2610,Z2610⟩,Z3875⟩,⟨⟨(R u65 Z843 65),(R Z5396 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2951 121),(R Z7195 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5541 u93 93) u127 127),Z1079,Z1079⟩,⟨Z2131,Z6352,Z2131,Z2131⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z450,Z5023,Z450,Z450⟩,⟨Z1336,Z5641,Z1336,Z1336⟩,⟨(R u126 Z2390 126),Z6708,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5310 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5784 u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2663 u99 99),Z6916,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z4084⟩,⟨⟨(R u84 Z894 84),(R Z5421 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 Z1819 40),(R Z5990 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7262,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4430⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4944,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5570 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨Z3491,Z7652,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z480 76),(R Z5050 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1384,(R (R Z5684 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2449 u79 79),Z6762,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3741⟩,⟨⟨Z703,(R Z5333 u93 93),Z703,Z703⟩,⟨Z1654,(R Z5810 u127 127),Z1654,Z1654⟩,⟨(R u84 Z2708 84),Z6980,(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5447,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z6062 u28 28),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z3059 121),(R Z7360 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R Z5498 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1968,Z6212,Z1968,Z1968⟩,⟨(R u126 Z3206 126),(R Z7452 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4977 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,Z5598,Z1210,Z1210⟩,⟨(R u108 Z2282 108),Z6532,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3572,(R Z7767 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z578 76),Z5237,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1436 76),(R (R Z5735 u56 56) u120 120),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2556 u117 117),(R Z6819 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3837⟩,⟨⟨(R u76 Z797 76),Z5366,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1735,(R (R Z5844 u56 56) u120 120),Z1735,Z1735⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7130 u28 28) u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4696 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5517 u93 93) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6296,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z7529 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z395 1),Z5003,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),(R (R Z5622 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z6592,Z2336,Z2336⟩,Z3641⟩,⟨⟨Z609,(R (R Z5289 u56 56) u120 120),Z609,Z609⟩,⟨Z1553,(R (R Z5765 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2616,(R Z6866 u99 99),Z2616,Z2616⟩,Z3883⟩,⟨⟨(R u65 Z854 65),(R Z5402 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R (R Z5871 u117 117) u127 127),Z1762,Z1762⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5549 u93 93),Z1088,Z1088⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6374 u99 99),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3413,Z7597,Z3413,Z3413⟩⟩,⟨⟨Z460,(R Z5035 u127 127),Z460,Z460⟩,⟨Z1340,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1340,Z1340⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,Z3708⟩,⟨⟨Z679,Z5317,Z679,Z679⟩,⟨Z1614,(R Z5788 u127 127),Z1614,Z1614⟩,⟨Z2668,(R Z6925 u99 99),Z2668,Z2668⟩,Z4100⟩,⟨⟨(R u84 Z902 84),(R (R Z5427 u93 93) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨(R u57 Z3021 57),Z7290,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4450⟩⟩,⟨⟨⟨Z247,(R (R Z4949 u56 56) u120 120),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5575 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),Z6452,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3500,(R Z7694 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z485,(R (R (R Z5055 u56 56) u120 120) u127 127),Z485,Z485⟩,⟨Z1391,Z5693,Z1391,Z1391⟩,⟨(R (R Z2453 u79 79) u127 127),Z6780,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3760⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z5339 u93 93) u127 127),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1658,(R Z5816 u127 127),Z1658,Z1658⟩,⟨(R u54 Z2723 54),(R (R Z6994 u28 28) u99 99),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4254⟩,⟨⟨(R u84 Z945 84),(R (R Z5461 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,Z6096,Z1919,Z1919⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7380 u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1011 84),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6236,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7460,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4981,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z5603,Z1222,Z1222⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6542 u28 28) u99 99),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3589,(R Z7779 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5244 u56 56) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5741,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u54 Z2573 54),(R (R Z6841 u28 28) u99 99),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3859⟩,⟨⟨(R u76 Z802 76),(R Z5372 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1744,(R Z5852 u127 127),Z1744,Z1744⟩,⟨(R u57 Z2940 57),(R Z7145 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z5532 u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u121 Z2115 121),Z6308,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,(R Z7551 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),Z5010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),(R (R Z5629 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2345,(R Z6642 u99 99),Z2345,Z2345⟩,Z3649⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5297 u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u15 Z1559 15),Z5772,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2629,(R Z6891 u28 28),Z2629,Z2629⟩,Z4056⟩,⟨⟨Z873,(R Z5407 u127 127),Z873,Z873⟩,⟨Z1768,Z5964,Z1768,Z1768⟩,⟨(R u121 Z2960 121),(R Z7248 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z4934 u56 56) u120 120),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1104,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1104,Z1104⟩,⟨(R u108 Z2164 108),Z6404,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3424,(R Z7612 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5039 u56 56) u120 120),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1363 u28 28),(R (R Z5660 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,Z6749,Z2407,Z2407⟩,Z3716⟩,⟨⟨Z686,(R Z5323 u117 117),Z686,Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5796,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6937,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R u84 Z906 84),Z5433,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1858 108),Z6020,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u57 Z3031 57),Z7306,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4462⟩⟩,⟨⟨⟨Z289,Z4953,Z289,Z289⟩,⟨(R u71 Z1167 71),(R (R Z5580 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2221 108),(R Z6468 u99 99),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3517,(R Z7738 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z509,Z5202,Z509,Z509⟩,⟨(R u84 Z1422 84),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2486 108),(R Z6786 u99 99),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3783⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5343,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u1 Z1672 1),(R (R Z5825 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z7008,Z2735,Z2735⟩,Z4274⟩,⟨⟨(R u84 Z952 84),(R Z5472 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),Z6172,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u108 Z3105 108),Z7414,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z999 84),(R (R Z5485 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u54 Z1934 54),Z6190,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 Z3195 126),(R Z7434 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z294,(R Z4965 u127 127),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2271 108),(R Z6496 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3547,(R Z7747 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z535,(R Z5218 u117 117),Z535,Z535⟩,⟨Z1427,(R Z5716 u127 127),Z1427,Z1427⟩,⟨(R u57 Z2518 57),(R Z6796 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3799⟩,⟨⟨(R u15 Z761 15),(R Z5348 u117 117),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u65 Z1703 65),(R (R Z5835 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7059,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4648 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),(R Z5509 u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u40 Z2041 40),(R Z6256 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7491 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4987 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z5610,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z6560 u28 28),Z2310,Z2310⟩,⟨Z3613,(R Z7802 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z589 76),Z5266,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5748 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2602,Z6848,Z2602,Z2602⟩,Z3864⟩,⟨⟨(R u1 Z817 1),(R (R Z5387 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1755,Z1755⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7181 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4722 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5538 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z6340,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,(R Z7588 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z436,(R (R Z5018 u56 56) u120 120),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),Z5636,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2382 126),Z6672,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3670⟩,⟨⟨Z654,(R (R (R Z5307 u56 56) u117 117) u120 120),Z654,Z654⟩,⟨Z1584,(R Z5778 u127 127),Z1584,Z1584⟩,⟨(R Z2660 u99 99),Z6908,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z4076⟩,⟨⟨(R Z890 u20 20),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5978,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7256 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4940,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1116,(R Z5564 u93 93),Z1116,Z1116⟩,⟨(R u108 Z2177 108),(R Z6422 u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3472,Z7641,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z477 76),Z5045,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1374,(R (R Z5677 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2428,Z6756,Z2428,Z2428⟩,Z3735⟩,⟨⟨Z700,(R Z5329 u93 93),Z700,Z700⟩,⟨Z1641,(R Z5806 u127 127),Z1641,Z1641⟩,⟨(R u84 Z2701 84),Z6957,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4204⟩,⟨⟨Z915,(R Z5439 u117 117),Z915,Z915⟩,⟨(R (R Z1893 u5 5) u39 39),Z6048,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z3047 121),(R Z7353 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1003 84),(R Z5495 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1955,Z6200,Z1955,Z1955⟩,⟨(R u126 Z3202 126),(R Z7447 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4971 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z5591,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6512,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3566,(R (R Z7753 u28 28) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5231 u93 93) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1432 76),(R (R Z5729 u56 56) u120 120),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z5355,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1724,(R (R Z5840 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2836,(R Z7075 u99 99),Z2836,Z2836⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4670 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1020 84),(R Z5514 u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),Z6284,(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56)⟩,⟨Z3321,Z7520,Z3321,Z3321⟩⟩,⟨⟨Z387,Z4995,Z387,Z387⟩,⟨(R u57 Z1250 57),Z5615,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6568 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3618⟩,⟨⟨(R u76 Z593 76),(R (R Z5274 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1544 126),(R (R Z5758 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2611 u118 118),(R Z6856 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3880⟩,⟨⟨(R u65 Z845 65),Z5397,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,(R Z5868 u127 127),Z1759,Z1759⟩,⟨(R u121 Z2952 121),Z7196,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4730 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1080 54),(R Z5544 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z457,(R (R Z5026 u56 56) u120 120),Z457,Z457⟩,⟨Z1337,(R Z5642 u127 127),Z1337,Z1337⟩,⟨(R u126 Z2391 126),Z6710,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5785 u117 117) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2664 u99 99),Z6917,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z4086⟩,⟨⟨Z897,(R Z5422 u93 93),Z897,Z897⟩,⟨Z1822,(R Z5992 u28 28),Z1822,Z1822⟩,⟨Z3018,(R Z7265 u99 99),Z3018,Z3018⟩,Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4945,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5572 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2204,Z6442,Z2204,Z2204⟩,⟨Z3495,Z7659,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1388,(R Z5686 u127 127),Z1388,Z1388⟩,⟨(R (R Z2450 u79 79) u127 127),Z6764,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3756⟩,⟨⟨Z704,(R Z5334 u93 93),Z704,Z704⟩,⟨Z1655,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1655,Z1655⟩,⟨(R u84 Z2712 84),(R Z6982 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R (R Z4242 u56 56) u120 120)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5451 u56 56) u120 120),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1898,(R Z6064 u28 28),Z1898,Z1898⟩,⟨(R u121 Z3060 121),(R Z7361 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6224,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 Z3209 126),(R Z7454 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4978 u93 93) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),Z5599,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6534 u28 28),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3574,(R Z7768 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5240,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5736,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2560,(R Z6829 u28 28),Z2560,Z2560⟩,Z3840⟩,⟨⟨Z798,(R Z5369 u117 117),Z798,Z798⟩,⟨Z1739,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1739,Z1739⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7135 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4698 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5519 u93 93),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z6300,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3327,(R Z7530 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),Z5005,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5624 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,Z6596,Z2339,Z2339⟩,Z3642⟩,⟨⟨(R u15 Z615 15),Z5292,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1554,Z5766,Z1554,Z1554⟩,⟨Z2619,(R Z6867 u99 99),Z2619,Z2619⟩,Z3884⟩,⟨⟨(R u65 Z856 65),(R Z5404 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1763,Z1763⟩,⟨(R u121 Z2956 121),(R Z7220 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1089 54),(R (R Z5550 u93 93) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6390,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3415,Z7602,Z3415,Z3415⟩⟩,⟨⟨(R Z461 u12 12),Z5036,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,(R (R Z5649 u117 117) u127 127),Z1341,Z1341⟩,⟨Z2402,(R Z6738 u28 28),Z2402,Z2402⟩,Z3710⟩,⟨⟨Z680,Z5318,Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5790,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2669,Z6931,Z2669,Z2669⟩,(R Z4106 u117 117)⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u40 Z1830 40),(R Z6002 u99 99),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z3022 57),(R Z7297 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4950,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u71 Z1161 71),(R (R Z5576 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),(R Z6454 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3501,Z7704,Z3501,Z3501⟩⟩,⟨⟨Z486,(R Z5056 u127 127),Z486,Z486⟩,⟨Z1392,(R (R Z5695 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2454,(R Z6783 u28 28),Z2454,Z2454⟩,Z3762⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5340,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R u54 Z2726 54),(R Z6998 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4256⟩,⟨⟨(R u84 Z947 84),Z5466,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u117 117),Z6100,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7401 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4618 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1012 84),(R (R Z5505 u117 117) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2018 71),Z6240,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7461 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4983,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1225 84),(R Z5604 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z6544 u28 28) u99 99),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3591,Z7795,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z584 76),(R Z5246 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1461,(R Z5742 u127 127),Z1461,Z1461⟩,⟨Z2576,(R Z6842 u28 28),Z2576,Z2576⟩,Z3860⟩,⟨⟨(R u76 Z803 76),Z5374,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,(R (R Z5854 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u57 Z2941 57),(R Z7155 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4706 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R Z5533 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2117 121),(R Z6310 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,(R Z7568 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z5011 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5630,Z1288,Z1288⟩,⟨Z2346,(R Z6644 u99 99),Z2346,Z2346⟩,Z3651⟩,⟨⟨(R Z650 u93 93),(R (R Z5300 u56 56) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1560,(R Z5773 u127 127),Z1560,Z1560⟩,⟨Z2632,Z6892,Z2632,Z2632⟩,Z4060⟩,⟨⟨Z882,(R (R Z5409 u56 56) u120 120),Z882,Z882⟩,⟨Z1773,Z5966,Z1773,Z1773⟩,⟨(R u121 Z2961 121),(R (R Z7250 u28 28) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4410 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4936 u127 127),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1105,(R Z5557 u93 93),Z1105,Z1105⟩,⟨(R u108 Z2166 108),Z6408,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3428,(R Z7615 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z470 76),(R Z5041 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1364 u28 28),Z5665,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u15 Z2408 15),Z6750,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3718⟩,⟨⟨Z687,(R (R Z5324 u56 56) u120 120),Z687,Z687⟩,⟨Z1634,(R (R Z5799 u56 56) u120 120),Z1634,Z1634⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6939 u99 99),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z4114⟩,⟨⟨Z907,Z5434,Z907,Z907⟩,⟨(R u108 Z1859 108),Z6022,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3032 57),(R Z7310 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4464⟩⟩,⟨⟨⟨Z290,Z4956,Z290,Z290⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2222 108),Z6484,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3519,(R Z7739 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z512 15),(R Z5204 u117 117),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u76 Z1423 76),(R (R Z5705 u56 56) u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 Z2487 108),Z6787,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3787⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5344,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u1 Z1674 1),(R Z5827 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2745 u61 61),(R Z7019 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4276⟩,⟨⟨Z961,Z5474,Z961,Z961⟩,⟨Z1924,Z6176,Z1924,Z1924⟩,⟨(R u108 Z3114 108),(R Z7416 u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4554,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1000 84),Z5489,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z6192,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u126 Z3198 126),(R Z7437 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z295,(R Z4966 u93 93),Z295,Z295⟩,⟨Z1182,(R (R Z5586 u93 93) u127 127),Z1182,Z1182⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6500,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3550,(R (R Z7748 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5219 u56 56) u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5719,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u57 Z2522 57),Z6806,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3800⟩,⟨⟨(R u15 Z762 15),(R (R Z5349 u56 56) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1706 u99 99),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7067,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4662 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),(R Z5511 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z6260,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨Z3317,(R Z7502 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4988 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),Z5611,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6562 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3614,Z7817,Z3614,Z3614⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5267 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 Z1539 126),(R (R Z5750 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2607 u118 118),(R Z6849 u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3866⟩,⟨⟨(R u1 Z823 1),Z5388,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1756,Z1756⟩,⟨(R u121 Z2949 121),(R Z7192 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4724 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6344,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7589 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5639 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z6702,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3689⟩,⟨⟨Z657,(R Z5308 u117 117),Z657,Z657⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5780 u56 56) u120 120),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2661,(R Z6910 u99 99),Z2661,Z2661⟩,Z4078⟩,⟨⟨(R u84 Z891 84),(R Z5417 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5984,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7258 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4941,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1119,(R (R Z5568 u93 93) u117 117),Z1119,Z1119⟩,⟨Z2180,(R Z6424 u99 99),Z2180,Z2180⟩,⟨Z3488,(R (R Z7645 u28 28) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z478 76),(R Z5046 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1375,(R Z5679 u127 127),Z1375,Z1375⟩,⟨Z2429,(R Z6757 u99 99),Z2429,Z2429⟩,Z3737⟩,⟨⟨Z701,(R Z5330 u93 93),Z701,Z701⟩,⟨Z1649,(R (R Z5808 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u84 Z2702 84),(R Z6961 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4212⟩,⟨⟨Z917,(R (R Z5440 u56 56) u120 120),Z917,Z917⟩,⟨(R (R Z1894 u5 5) u39 39),Z6056,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z3048 121),(R (R Z7355 u28 28) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4586 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1005 84),(R (R Z5496 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1957,Z6204,Z1957,Z1957⟩,⟨(R u126 Z3203 126),(R Z7450 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4973 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R Z5595 u56 56) u120 120),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6524,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3569,(R Z7758 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5732,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u121 Z2547 121),Z6815,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨(R u76 Z795 76),(R (R Z5360 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1726,Z5841,Z1726,Z1726⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7097 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4682 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1021 84),(R Z5515 u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2083,Z6288,Z2083,Z2083⟩,⟨Z3323,(R (R Z7524 u28 28) u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4999 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z5616 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2325,(R Z6576 u99 99),Z2325,Z2325⟩,Z3619⟩,⟨⟨Z599,(R Z5276 u127 127),Z599,Z599⟩,⟨(R u126 Z1545 126),Z5759,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2612 u118 118),Z6860,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3881⟩,⟨⟨(R u65 Z847 65),(R (R Z5400 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1760,Z1760⟩,⟨(R u121 Z2953 121),Z7199,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z5545 u93 93),Z1082,Z1082⟩,⟨Z2145,(R Z6362 u28 28),Z2145,Z2145⟩,⟨Z3375,(R Z7595 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z458,Z5029,Z458,Z458⟩,⟨Z1338,(R (R Z5644 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u126 Z2393 126),(R Z6721 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3703⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5313 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5786 u56 56) u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2665 u99 99),(R Z6922 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4092⟩,⟨⟨Z899,(R Z5425 u93 93),Z899,Z899⟩,⟨(R u40 Z1824 40),Z5994,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z3019 57),(R Z7275 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4946,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5573 u93 93) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2207,Z6444,Z2207,Z2207⟩,⟨Z3496,(R Z7672 u99 99),Z3496,Z3496⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5053 u117 117) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1389,(R (R Z5690 u56 56) u120 120),Z1389,Z1389⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6769 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3758⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1656,(R (R Z5814 u56 56) u120 120),Z1656,Z1656⟩,⟨(R Z2713 u120 120),Z6990,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5453 u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1899,Z6068,Z1899,Z1899⟩,⟨(R Z3069 u127 127),Z7367,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4606 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1009 84),Z5501,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6228,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7455,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4979,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),Z5601,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6536 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3575,(R Z7769 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5241,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u84 Z1438 84),(R Z5737 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u54 Z2567 54),(R Z6839 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3854⟩,⟨⟨Z800,(R (R Z5370 u56 56) u120 120),Z800,Z800⟩,⟨Z1741,(R (R Z5850 u56 56) u120 120),Z1741,Z1741⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7136 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4700 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R (R Z5529 u56 56) u93 93) u120 120),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u57 Z2095 57),Z6304,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z7531,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),(R Z5008 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5625,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,Z6600,Z2342,Z2342⟩,Z3644⟩,⟨⟨Z632,(R Z5294 u117 117),Z632,Z632⟩,⟨(R u15 Z1556 15),(R Z5767 u127 127),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2620,(R Z6868 u99 99),Z2620,Z2620⟩,Z3885⟩,⟨⟨Z859,(R (R Z5405 u56 56) u120 120),Z859,Z859⟩,⟨Z1764,Z5954,Z1764,Z1764⟩,⟨(R u121 Z2957 121),Z7224,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1095 54),(R Z5553 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6394,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3417,Z7604,Z3417,Z3417⟩⟩,⟨⟨(R Z462 u12 12),Z5037,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1355,(R (R Z5650 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2404,Z6740,Z2404,Z2404⟩,Z3713⟩,⟨⟨Z681,Z5319,Z681,Z681⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5793 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2674,Z6933,Z2674,Z2674⟩,(R Z4108 u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z5429 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 Z1831 40),Z6006,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z3029 57),Z7298,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4951 u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u71 Z1163 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2216 108),(R Z6456 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3505,(R (R Z7734 u28 28) u99 99),Z3505,Z3505⟩⟩,⟨⟨Z491,Z5197,Z491,Z491⟩,⟨Z1393,Z5696,Z1393,Z1393⟩,⟨(R u40 Z2463 40),Z6784,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3763⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5341,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u1 Z1663 1),(R (R Z5820 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2729 54),(R Z6999 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4264⟩,⟨⟨(R u84 Z948 84),(R (R Z5470 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u117 117),Z6136,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7404 u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4640 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1013 84),(R (R Z5506 u56 56) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2019 71),Z6244,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),(R Z7471 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4984,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u120 120),(R (R Z5605 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2289 108),(R Z6546 u28 28),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3593,Z7796,Z3593,Z3593⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5255 u56 56) u120 120),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5744 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u54 Z2579 54),(R Z6845 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3861⟩,⟨⟨(R Z808 u79 79),Z5375,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1750,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1750,Z1750⟩,⟨(R u57 Z2945 57),Z7173,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R Z5535 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),(R Z6312 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7571 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),Z5013,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,Z5632,Z1296,Z1296⟩,⟨Z2347,(R Z6646 u99 99),Z2347,Z2347⟩,Z3661⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5301,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u15 Z1563 15),(R Z5775 u117 117),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨Z2634,Z6902,Z2634,Z2634⟩,Z4064⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5412 u56 56) u117 117) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1779,Z5968,Z1779,Z1779⟩,⟨(R u121 Z2962 121),(R Z7251 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4937,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1108,(R (R Z5558 u93 93) u127 127),Z1108,Z1108⟩,⟨Z2171,(R Z6410 u28 28),Z2171,Z2171⟩,⟨Z3452,Z7622,Z3452,Z3452⟩⟩,⟨⟨Z472,Z5042,Z472,Z472⟩,⟨Z1368,(R (R Z5669 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u15 Z2411 15),Z6751,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3719⟩,⟨⟨Z692,Z5325,Z692,Z692⟩,⟨Z1637,Z5800,Z1637,Z1637⟩,⟨Z2694,Z6944,Z2694,Z2694⟩,(R Z4118 u127 127)⟩,⟨⟨Z908,Z5436,Z908,Z908⟩,⟨(R u108 Z1864 108),Z6026,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z291,Z4959,Z291,Z291⟩,⟨(R u71 Z1171 71),(R (R Z5582 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2225 108),Z6486,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3521,(R Z7740 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5205 u56 56) u120 120),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1424,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1424,Z1424⟩,⟨(R Z2504 u104 104),Z6790,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3789⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5345,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u65 Z1692 65),(R Z5828 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7043 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4278⟩,⟨⟨Z969,(R (R Z5478 u56 56) u120 120),Z969,Z969⟩,⟨(R u40 Z1925 40),Z6180,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u108 Z3117 108),Z7420,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),(R (R Z5491 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u40 Z1937 40),(R Z6194 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3199 126),(R Z7444 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z296,(R Z4968 u93 93),Z296,Z296⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5587,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6506 u99 99),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3563,(R (R Z7751 u28 28) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z573 76),(R Z5224 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1429 84),(R (R Z5722 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨(R u15 Z768 15),Z5350,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,(R Z5837 u127 127),Z1712,Z1712⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7072 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4664 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1018 84),(R Z5512 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R u40 (R (R Z2053 u8 8) u39 39) 40) u56 56),(R Z6268 u99 99),(R (R u40 (R (R Z2053 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2053 u8 8) u39 39) 40) u56 56)⟩,⟨Z3318,Z7510,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z368 71),Z4989,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R Z5613 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6564 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3615,(R Z7822 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5271,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1541 126),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2608 u118 118),Z6853,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3868⟩,⟨⟨(R u65 Z840 65),(R (R Z5394 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R (R Z5866 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u121 Z2950 121),Z7193,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5540 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6348,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R (R Z7590 u28 28) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z446,(R Z5020 u127 127),Z446,Z446⟩,⟨Z1322,(R (R Z5640 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u126 Z2388 126),Z6704,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3690⟩,⟨⟨Z663,(R (R Z5309 u117 117) u127 127),Z663,Z663⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2662 u99 99),Z6915,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z4082⟩,⟨⟨(R u84 Z892 84),(R Z5419 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7259,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4422⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4942,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1124 u118 118),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2187,Z6428,Z2187,Z2187⟩,⟨Z3489,(R Z7651 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5048 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1379,Z5680,Z1379,Z1379⟩,⟨Z2438,Z6761,Z2438,Z2438⟩,Z3739⟩,⟨⟨Z702,(R Z5332 u93 93),Z702,Z702⟩,⟨Z1653,Z5809,Z1653,Z1653⟩,⟨(R u84 Z2707 84),(R Z6972 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4232⟩,⟨⟨Z932,Z5441,Z932,Z932⟩,⟨(R (R Z1895 u5 5) u39 39),Z6060,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u121 Z3058 121),(R Z7356 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4590,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1006 84),Z5497,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1959,(R Z6208 u99 99),Z1959,Z1959⟩,⟨(R u126 Z3205 126),(R Z7451 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R Z5597 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6526,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3570,(R Z7766 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z577 76),Z5236,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1435 84),(R Z5734 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),Z6817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3835⟩,⟨⟨(R u76 Z796 76),Z5364,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1729,(R Z5842 u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7129 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4684 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1022 84),(R Z5516 u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2086 57),Z6292,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,(R Z7528 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z392 1),(R Z5001 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5621 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2334,Z6580,Z2334,Z2334⟩,Z3620⟩,⟨⟨(R u15 Z602 15),(R (R Z5282 u56 56) u120 120),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u126 Z1546 126),Z5761,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,Z6861,Z2613,Z2613⟩,Z3882⟩,⟨⟨(R u65 Z849 65),Z5401,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2954 121),(R Z7208 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨Z87,Z4929,Z87,Z87⟩,⟨(R u54 Z1083 54),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6368,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3380,(R Z7596 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z459,(R (R Z5033 u56 56) u120 120),Z459,Z459⟩,⟨Z1339,(R Z5646 u127 127),Z1339,Z1339⟩,⟨(R u126 Z2394 126),Z6731,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3707⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5314,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1606,Z1606⟩,⟨Z2666,Z6923,Z2666,Z2666⟩,Z4098⟩,⟨⟨(R u84 Z901 84),(R Z5426 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u40 Z1825 40),Z5996,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z3020 57),(R Z7276 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4442⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4947,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2210 u44 44),Z6448,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3498,(R (R Z7690 u28 28) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z483,(R (R Z5054 u56 56) u120 120),Z483,Z483⟩,⟨Z1390,(R Z5692 u127 127),Z1390,Z1390⟩,⟨(R (R Z2452 u79 79) u127 127),Z6779,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3759⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5338 u93 93),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1657,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1657,Z1657⟩,⟨(R u54 Z2722 54),(R Z6992 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4248⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5458,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1902,Z6094,Z1902,Z1902⟩,⟨Z3071,Z7369,Z3071,Z3071⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4610 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R Z5502 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u118 118),Z6232,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7459,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4980,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z5602,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6538 u28 28),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3579,Z7775,Z3579,Z3579⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5243 u117 117),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u76 Z1439 76),(R (R Z5740 u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u54 Z2572 54),(R Z6840 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3858⟩,⟨⟨(R u76 Z801 76),Z5371,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1743,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z7144,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4702,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5531 u93 93) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2105,Z6306,Z2105,Z2105⟩,⟨Z3337,Z7538,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5009 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,(R Z6632 u99 99),Z2344,Z2344⟩,Z3645⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5295 u56 56) u120 120),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1557,(R (R Z5771 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2623,Z6881,Z2623,Z2623⟩,Z3886⟩,⟨⟨Z864,Z5406,Z864,Z864⟩,⟨Z1767,Z5962,Z1767,Z1767⟩,⟨(R u121 Z2958 121),(R Z7241 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4933 u117 117),Z141,Z141⟩,⟨Z1103,(R (R Z5555 u93 93) u117 117),Z1103,Z1103⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6400,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3422,Z7609,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z467 76),(R Z5038 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,(R Z5652 u127 127),Z1358,Z1358⟩,⟨(R u15 Z2405 15),(R Z6741 u99 99),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3715⟩,⟨⟨Z683,Z5320,Z683,Z683⟩,⟨(R (R Z1631 u28 28) u64 64),Z5794,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2680,(R Z6936 u28 28),Z2680,Z2680⟩,(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R u84 Z905 84),Z5431,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z1837 40),Z6018,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z3030 57),(R Z7300 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4952 u93 93),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u71 Z1165 71),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2219 108),Z6460,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3506,(R Z7735 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z493,Z5198,Z493,Z493⟩,⟨Z1421,(R (R Z5699 u56 56) u120 120),Z1421,Z1421⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6785,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5342,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,Z7001,Z2732,Z2732⟩,Z4266⟩,⟨⟨(R u84 Z950 84),Z5471,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u117 117),Z6168,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7413 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1014 84),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2023 71),Z6248,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3303 126),(R Z7472 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4985,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨Z2295,(R Z6548 u28 28),Z2295,Z2295⟩,⟨Z3595,(R Z7800 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5261,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5746 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2584 u58 58),(R Z6846 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3862⟩,⟨⟨Z811,(R (R Z5379 u56 56) u120 120),Z811,Z811⟩,⟨Z1752,(R Z5858 u117 117),Z1752,Z1752⟩,⟨(R u57 Z2946 57),(R Z7178 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4716 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5536 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2121 121),Z6316,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),Z5014,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5633,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),Z6662,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3663⟩,⟨⟨Z652,(R Z5302 u127 127),Z652,Z652⟩,⟨Z1566,(R (R Z5776 u56 56) u120 120),Z1566,Z1566⟩,⟨Z2635,Z6904,Z2635,Z2635⟩,Z4072⟩,⟨⟨(R Z887 u20 20),(R (R Z5414 u117 117) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5970,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u121 Z2963 121),(R Z7254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z4938 u93 93),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1110,(R (R Z5562 u93 93) u117 117),Z1110,Z1110⟩,⟨(R u108 Z2173 108),(R Z6412 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3454,Z7630,Z3454,Z3454⟩⟩,⟨⟨Z473,(R Z5043 u117 117),Z473,Z473⟩,⟨Z1372,Z5672,Z1372,Z1372⟩,⟨Z2413,Z6753,Z2413,Z2413⟩,Z3722⟩,⟨⟨Z693,(R Z5326 u127 127),Z693,Z693⟩,⟨Z1638,Z5802,Z1638,Z1638⟩,⟨Z2695,Z6945,Z2695,Z2695⟩,(R Z4120 u127 127)⟩,⟨⟨Z909,Z5437,Z909,Z909⟩,⟨(R (R Z1867 u99 99) u104 104),Z6028,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u57 Z3034 57),(R Z7333 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨Z292,Z4960,Z292,Z292⟩,⟨(R u71 Z1172 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2241 u99 99),Z6492,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3545,(R (R Z7741 u28 28) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z522 76),(R Z5207 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1425 84),(R (R Z5714 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2507,Z6791,Z2507,Z2507⟩,Z3793⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5346,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u65 Z1694 65),(R (R Z5829 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7046 u99 99),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4284⟩,⟨⟨(R u84 Z997 84),Z5479,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1928 40),Z6184,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3119,(R Z7424 u28 28),Z3119,Z3119⟩,(R (R Z4542 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25272 ok25272)
