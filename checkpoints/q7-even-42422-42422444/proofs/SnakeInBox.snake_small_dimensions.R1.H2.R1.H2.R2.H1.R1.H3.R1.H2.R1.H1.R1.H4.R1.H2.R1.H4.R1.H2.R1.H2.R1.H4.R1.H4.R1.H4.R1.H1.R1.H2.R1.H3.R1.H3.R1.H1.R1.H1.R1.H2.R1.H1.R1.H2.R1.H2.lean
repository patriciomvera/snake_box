import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s13841 : Store4 := (node (node (node (node (node (lf 90117) (lf 1053944579064422562) (lf 131407344877774) (lf 8634112166567665778764)) (node (lf 918828891648401540) (lf 104465886920854) (lf 3178801) (lf 7010456379322219577356)) (node (lf 2214797333) (lf 99740291233317385788735498) (lf 94564442800152) (lf 999903577189777470)) (node (lf 1400995) (lf 53332690034775) (lf 8633895980591412068404) (lf 1400995))) (node (node (lf 1335443) (lf 4228259887) (lf 7919648850) (lf 1053967664244621398)) (node (lf 1433759) (lf 4228341815) (lf 3277151) (lf 8781505944386189901844)) (node (lf 17594132414476) (lf 43985633099788) (lf 112155958018072) (lf 17594132414476)) (node (lf 88858040197222780681601030) (lf 7181475939) (lf 8634058110177997701172) (lf 88858040197222780681601030))) (node (node (lf 13221666949) (lf 16040452263) (lf 3260681) (lf 5903624711100845686792)) (node (lf 10805715081) (lf 1597507) (lf 1035913683047514123) (lf 855771895499833376)) (node (lf 6375596059) (lf 14966972619) (lf 125351037239320) (lf 6375596059)) (node (lf 26940786663433) (lf 61029808136231) (lf 918834387058524214) (lf 26940786663433))) (node (node (lf 11342520453) (lf 1499299) (lf 3326231) (lf 6051198665889813790732)) (node (lf 85771907383428) (lf 1026932878448541828) (lf 981870486713761816) (lf 792726999885283370)) (node (lf 2214830105) (lf 52232641470535) (lf 8043600165833586163756) (lf 2214830105)) (node (lf 97318121824393) (lf 60480320978986) (lf 1053942375477149750) (lf 97318121824393)))) (node (node (node (lf 155659) (lf 24741897609229) (lf 131407076245678) (lf 119853210615892)) (node (lf 253963) (lf 434217) (lf 3195205) (lf 738667311682322444)) (node (lf 85231410240267290920763402) (lf 129207314784459) (lf 1053941275965161496) (lf 8781650082664010203198)) (node (lf 88255274414894044227608580) (lf 6510338079) (lf 918833287546896436) (lf 88255274414894044227608580))) (node (node (lf 1089541) (lf 7449468971) (lf 7986798679) (lf 1035947767908532314)) (node (lf 1187857) (lf 4228341815) (lf 3342697) (lf 6125057705276382412822)) (node (lf 720662262378037388) (lf 1695823) (lf 6443139096) (lf 720662262378037388)) (node (lf 88859811120685952352403462) (lf 57181383442500) (lf 1053941275965521972) (lf 88859811120685952352403462))) (node (node (lf 319495) (lf 3288703017) (lf 3195149) (lf 6125039683181291503624)) (node (lf 1204243) (lf 13624713411) (lf 1035927978913873974) (lf 765702103586127908)) (node (lf 10805829787) (lf 16040845519) (lf 1053967664244621336) (lf 10805829787)) (node (lf 57727112241161) (lf 15973802150) (lf 1053942375477051446) (lf 57727112241161))) (node (node (lf 221195) (lf 1482805) (lf 3293467) (lf 7010429357724455305228)) (node (lf 84022336846697872777953286) (lf 98531217821735768159698950) (lf 85769423388696) (lf 8781505956480817807402)) (node (lf 10805821596) (lf 1794139) (lf 1026915279752036396) (lf 10805821596)) (node (lf 96768366002312) (lf 15973834954) (lf 8634112154473037873206) (lf 96768366002312)))) (node (node (node (lf 548883) (lf 97318390292645) (lf 62129856716849) (lf 1026940568519524438)) (node (lf 81605370723245044590002182) (lf 34638576050203) (lf 3260743) (lf 7231979437793722482700)) (node (lf 837756402579759250) (lf 1053955576194228418) (lf 100062001020952) (lf 837756402579759250)) (node (lf 95119098552453) (lf 14967062734) (lf 98963563380788) (lf 95119098552453))) (node (node (lf 4630618117) (lf 11879702699) (lf 7919747134) (lf 126451354222688)) (node (lf 2214731785) (lf 105015844192414) (lf 3252619) (lf 8191210135125922136086)) (node (lf 87971467526284) (lf 7449747535) (lf 6443155480) (lf 87971467526284)) (node (lf 6715398561535624495238) (lf 1876132) (lf 837769592020877366) (lf 6715398561535624495238))) (node (node (lf 1368199) (lf 97318390276241) (lf 3244303) (lf 720650714149552136)) (node (lf 1220755) (lf 55531042086981) (lf 126452897726548) (lf 7305766427282834440228)) (node (lf 10671579287) (lf 12396716473473078771728) (lf 1053928081825988636) (lf 10671579287)) (node (lf 7046766629) (lf 13282160193960349040680) (lf 1035927976699150390) (lf 7046766629))) (node (node (lf 42334217805837) (lf 4228309031) (lf 3211559) (lf 666609716033650700)) (node (lf 86871553228934) (lf 1035941177349128326) (lf 92364748423192) (lf 882809987549134910)) (node (lf 2617548835) (lf 51683154083866) (lf 8634058105779951190060) (lf 2617548835)) (node (lf 90067113590792198824411146) (lf 62129856929895) (lf 1026922976333430842) (lf 90067113590792198824411146)))) (node (node (node (lf 1335429) (lf 96768634421388) (lf 62129386946608) (lf 125351037239382)) (node (lf 1695889) (lf 12819325099) (lf 3178833) (lf 7010456383720266088468)) (node (lf 18143888236565) (lf 44535388921925) (lf 102261024309272) (lf 18143888236565)) (node (lf 8412526037914533249156) (lf 53332689952801) (lf 1035926877187522612) (lf 8412526037914533249156))) (node (node (lf 13221568645) (lf 11745452199) (lf 3252619) (lf 7231754255613330292744)) (node (lf 5436088337) (lf 516145) (lf 100064618266648) (lf 909809593470238742)) (node (lf 4228128799) (lf 6375989319) (lf 7516897304) (lf 4228128799)) (node (lf 8486322024707295297670) (lf 61029942616135) (lf 8043699250522946633782) (lf 8486322024707295297670))) (node (node (lf 9739988966106397196292) (lf 1532085) (lf 3162391) (lf 909801896888844296)) (node (lf 1220629) (lf 125907840311491) (lf 126450683084811) (lf 7231979452087373643814)) (node (lf 14966579351) (lf 5704925252) (lf 819747496929968168) (lf 14966579351)) (node (lf 57727649128457) (lf 1925227) (lf 8412697182392592056374) (lf 57727649128457))) (node (node (lf 112709673787525) (lf 65424633159703) (lf 3326247) (lf 7231799293808627335180)) (node (lf 18143619768329) (lf 1613961) (lf 837764092583575576) (lf 891817186803892286)) (node (lf 11476967587) (lf 14899962058) (lf 1035922479812231212) (lf 11476967587)) (node (lf 837765199746654370) (lf 7449960527) (lf 112157702914124) (lf 837765199746654370))))) (node (node (node (node (lf 155653) (lf 1417261) (lf 131407344877742) (lf 1035940071998275660)) (node (lf 918828892453707908) (lf 450613) (lf 3211569) (lf 7010483400919983849484)) (node (lf 1677893641) (lf 113813212455107) (lf 1026915279751708696) (lf 104460584615998)) (node (lf 1351717) (lf 6510338139) (lf 918833285667848244) (lf 1351717))) (node (node (lf 1597587) (lf 7449485359) (lf 974951) (lf 1053968763756265558)) (node (lf 1695903) (lf 516155) (lf 3318163) (lf 909808493958610964)) (node (lf 88521223397525) (lf 13758972100) (lf 112156629106712) (lf 88521223397525)) (node (lf 88859811084653856798556166) (lf 7181492323) (lf 981883682330198068) (lf 88859811084653856798556166))) (node (node (lf 13221798021) (lf 16040583343) (lf 3293449) (lf 5903633718300100444168)) (node (lf 11879456905) (lf 4765294659) (lf 1035922479140667403) (lf 8191210140623480274976)) (node (lf 4228112407) (lf 16040714443) (lf 126450683084824) (lf 4228112407)) (node (lf 57727649128487) (lf 4353927054535982596134) (lf 100061330178102) (lf 57727649128487))) (node (node (lf 11342585993) (lf 1499283) (lf 3195163) (lf 6124985642184786214924)) (node (lf 98966046916740) (lf 12027664488512300269574) (lf 85768349646872) (lf 7231979454286396899370)) (node (lf 53328528777241) (lf 65427317907527) (lf 819749696624312364) (lf 53328528777241)) (node (lf 97318121808009) (lf 60480320782378) (lf 100063075106870) (lf 97318121808009)))) (node (node (node (lf 286731) (lf 26941055082509) (lf 1076488969238724782) (lf 1053962166686400596)) (node (lf 385055) (lf 434201) (lf 3162439) (lf 765688909446594572)) (node (lf 85232590957989897410068490) (lf 120410416439491) (lf 837769590141796376) (lf 1071961172301643838)) (node (lf 95119098552483) (lf 6376087639) (lf 98961818550324) (lf 95119098552483))) (node (node (lf 872488965) (lf 4228243495) (lf 7986667575) (lf 119854284406874)) (node (lf 1140957193) (lf 105015911309471) (lf 3285391) (lf 7010501420816051503126)) (node (lf 87971467575444) (lf 5436465227) (lf 126450682986520) (lf 87971467575444)) (node (lf 127004935774371) (lf 57181383442468) (lf 98963563479092) (lf 127004935774371))) (node (node (lf 581639) (lf 7583703085) (lf 3244301) (lf 7010483398720960593928)) (node (lf 1543675923) (lf 13624729795) (lf 1035930175722176523) (lf 7010555471708161441828)) (node (lf 10805829783) (lf 62128917192781) (lf 125351842578456) (lf 10805829783)) (node (lf 26940786647049) (lf 15503769766) (lf 100063075008566) (lf 26940786647049))) (node (node (lf 352267) (lf 12148056213) (lf 3178789) (lf 7231790286609372577804)) (node (lf 84023517438318590189256710) (lf 13893165251) (lf 810740295393411096) (lf 7305793463174249873470)) (node (lf 10805821584) (lf 52232909840411) (lf 981879282807259180) (lf 10805821584)) (node (lf 96768365985928) (lf 15973834922) (lf 8412634134196832010298) (lf 96768365985928)))) (node (node (node (lf 548899) (lf 97318390292621) (lf 62129454063665) (lf 1035947767908483158)) (node (lf 1187975) (lf 4161232938) (lf 3293511) (lf 8191210129628363997196)) (node (lf 981886983818403986) (lf 1053962173398221003) (lf 1035927976698888216) (lf 981886983818403986)) (node (lf 99517145063557) (lf 122610177917086) (lf 981883680853770292) (lf 99517145063557))) (node (node (lf 4630814725) (lf 11879702695) (lf 7919616062) (lf 8634112179761805312100)) (node (lf 3288473609) (lf 105015844126878) (lf 3187075) (lf 855766399552307222)) (node (lf 1302559) (lf 5302214727) (lf 125351037157400) (lf 1302559)) (node (lf 8486285992611741450374) (lf 15369535652) (lf 8412553067204515938358) (lf 8486285992611741450374))) (node (node (lf 1630343) (lf 97318457409680) (lf 3260687) (lf 8191210127429340741640)) (node (lf 10403111059) (lf 11953940561512599404548) (lf 9060483158) (lf 8191210142822503530532)) (node (lf 12819095707) (lf 5839167571) (lf 6715425583125804515368) (lf 12819095707)) (node (lf 57727112224777) (lf 1621353597059760168) (lf 1053942375477067830) (lf 57727112224777))) (node (node (lf 80999653353768227677749252) (lf 4228309015) (lf 3227943) (lf 8191020978444014092300)) (node (lf 100065692762246) (lf 1630405) (lf 92365419511832) (lf 8781532989073698357310)) (node (lf 2885984291) (lf 51683154018330) (lf 1026915279752134700) (lf 2885984291)) (node (lf 90068884478223274941366282) (lf 7584211051) (lf 102262098280506) (lf 90068884478223274941366282)))) (node (node (node (lf 1597573) (lf 1433647) (lf 974947) (lf 126450683084886)) (node (lf 1302663) (lf 105015911211163) (lf 3211601) (lf 7010483405318030360596)) (node (lf 18143888236557) (lf 44535388921869) (lf 1035930175722176536) (lf 18143888236557)) (node (lf 1368103) (lf 6510329936) (lf 1053941275965440052) (lf 1368103))) (node (node (lf 10000375941) (lf 12819226795) (lf 3318163) (lf 7453115184498247565320)) (node (lf 5436219409) (lf 516129) (lf 9060384792) (lf 7010483408616565243930)) (node (lf 6375612447) (lf 7449731143) (lf 119853210615832) (lf 6375612447)) (node (lf 1384489) (lf 61029942616103) (lf 918834385984782390) (lf 1384489))) (node (node (lf 9740061023700435124228) (lf 1482915) (lf 3227927) (lf 5534689831825006821388)) (node (lf 46731190542357) (lf 15369609413) (lf 1053968763756265483) (lf 8191210143922015158310)) (node (lf 14966841503) (lf 5704925204) (lf 819747497601056808) (lf 14966841503)) (node (lf 7046766601) (lf 61030076604459) (lf 8634058111277509328950) (lf 7046766601))) (node (node (lf 95118293082253) (lf 12819292327) (lf 3195179) (lf 7453160222693544607756)) (node (lf 2214797335) (lf 13289160840) (lf 918828887084204056) (lf 8781541996272953114686)) (node (lf 1351843) (lf 14899962010) (lf 7527091336166825705524) (lf 1351843)) (node (lf 1053937981860438178) (lf 110620845065368920025317422) (lf 981896874993303628) (lf 1053937981860438178))))) (node (node (node (node (lf 286725) (lf 26941055131685) (lf 1076488969238724782) (lf 119852807929940)) (node (lf 385041) (lf 450601) (lf 3309873) (lf 8191075021639542636556)) (node (lf 2214797321) (lf 120410282221763) (lf 98961818288152) (lf 1071961172301447230)) (node (lf 55528894341157) (lf 6510338135) (lf 8043699249423435006004) (lf 55528894341157))) (node (node (lf 1597603) (lf 3154468903) (lf 974935) (lf 128650377510998)) (node (lf 1695919) (lf 516151) (lf 3228009) (lf 7010483406417541988374)) (node (lf 86322065875085) (lf 112713499443340) (lf 1026932871938015256) (lf 86322065875085)) (node (lf 88859811120682653817520134) (lf 57731139264581) (lf 1026919677798645812) (lf 88859811120682653817520134))) (node (node (lf 73735) (lf 8781505959783715651750) (lf 3326217) (lf 7010438362724686807048)) (node (lf 11879587985) (lf 5033746499) (lf 100064618528822) (lf 855771897110446112)) (node (lf 6375596055) (lf 14966972615) (lf 128649974775832) (lf 6375596055)) (node (lf 2751782921) (lf 131407143297191) (lf 100062001266742) (lf 2751782921))) (node (node (lf 756683911430455428) (lf 1532067) (lf 3244315) (lf 6272559594774731063308)) (node (lf 1237015) (lf 12027736546106338197510) (lf 1026906483658555416) (lf 8191210146121038413866)) (node (lf 6509830173) (lf 52232641372183) (lf 8412634126500250615852) (lf 6509830173)) (node (lf 96768366002340) (lf 58830449360938) (lf 8634103147273783115830) (lf 96768366002340)))) (node (node (node (lf 548875) (lf 26391299309580) (lf 62129856913489) (lf 1035953265466703956)) (node (lf 647199) (lf 335897) (lf 3211591) (lf 7010555458514021908492)) (node (lf 120407194837147) (lf 129207314768067) (lf 100061329932312) (lf 120407194837147)) (node (lf 99517145063587) (lf 6376087631) (lf 98962489638964) (lf 99517145063587))) (node (node (lf 2483101701) (lf 7449468967) (lf 7449862207) (lf 1053967664244621408)) (node (lf 3288473613) (lf 860289795624386718) (lf 3309935) (lf 7305766419586253045782)) (node (lf 87971467575436) (lf 5436465223) (lf 7516880920) (lf 87971467575436)) (node (lf 127005338443943) (lf 55531914428452) (lf 1053941276368257076) (lf 127005338443943))) (node (node (lf 1122439) (lf 91882494582086001678942224) (lf 3162383) (lf 7305631303900850290696)) (node (lf 1812127763) (lf 111063963566275) (lf 1035940071326973963) (lf 792723701350400036)) (node (lf 12819112095) (lf 12396644407632502292496) (lf 6863008536317934354460) (lf 12819112095)) (node (lf 57727649128485) (lf 130857387475110) (lf 981884780365398070) (lf 57727649128485))) (node (node (lf 614411) (lf 12148048020) (lf 3326245) (lf 7305577262904345001996)) (node (lf 84023517546408279848181766) (lf 15503777987) (lf 819747494782369816) (lf 882809985938522174)) (node (lf 10805805200) (lf 50033349713947) (lf 94564443144236) (lf 10805805200)) (node (lf 1400875) (lf 15772237994) (lf 102260353433658) (lf 1400875)))) (node (node (node (lf 1106053) (lf 96768634470564) (lf 62129789796400) (lf 1053962166686400598)) (node (lf 1302673) (lf 4161232922) (lf 3342663) (lf 855760901994168332)) (node (lf 981886983952621714) (lf 1053962173398212802) (lf 100063074762776) (lf 981886983952621714)) (node (lf 125906229469349) (lf 14967062686) (lf 98962489655348) (lf 125906229469349))) (node (node (lf 9463472261) (lf 12819243183) (lf 7382745150) (lf 1053967664647323748)) (node (lf 5435957257) (lf 105015575691422) (lf 3219847) (lf 7453367393773962166294)) (node (lf 2214846491) (lf 6375989323) (lf 126450683002904) (lf 2214846491)) (node (lf 8486322021408760414342) (lf 1892455) (lf 8486340043499488362550) (lf 8486322021408760414342))) (node (node (lf 1122313) (lf 97318457376912) (lf 3293455) (lf 7453367386077380771848)) (node (lf 1237139) (lf 13758931139) (lf 126452897726550) (lf 855774096133701668)) (node (lf 14966579355) (lf 6107603027) (lf 810740297675210792) (lf 14966579355)) (node (lf 3288670217) (lf 1621357445551800360) (lf 100063075024950) (lf 3288670217))) (node (node (lf 81000833945388945089052676) (lf 3691307031) (lf 3260711) (lf 666609717644263436)) (node (lf 819742003734659206) (lf 13356277897) (lf 1026913080728420376) (lf 891817185193279550)) (node (lf 2886000675) (lf 50033282596890) (lf 8634103141776224976940) (lf 2886000675)) (node (lf 90068884532267569981440010) (lf 7584211047) (lf 1026922976333529146) (lf 90068884532267569981440010)))) (node (node (node (lf 1204359) (lf 3288719403) (lf 974931) (lf 7516979286)) (node (lf 1433735) (lf 104466155389082) (lf 3244369) (lf 7010510426915794632724)) (node (lf 15944730714125) (lf 42336231399437) (lf 1053944574500093976) (lf 15944730714125)) (node (lf 56628003282983) (lf 6510329888) (lf 98963563397172) (lf 56628003282983))) (node (node (lf 11074117765) (lf 16040452267) (lf 3178761) (lf 630578719991365640)) (node (lf 9731940489) (lf 4228259873) (lf 9060401176) (lf 7010501426313609642016)) (node (lf 2080595991) (lf 7449862223) (lf 1053962166686400536) (lf 2080595991)) (node (lf 22542605918217) (lf 65427989127239) (lf 8412634131997808754742) (lf 22542605918217))) (node (node (lf 9740061028098481635332) (lf 1482899) (lf 3277079) (lf 5682263784414951669772)) (node (lf 46732801155093) (lf 13758931077) (lf 126451354222603) (lf 855775195645329446)) (node (lf 8191210140627843104918) (lf 46734747664404) (lf 8043591158634331406380) (lf 8191210140627843104918)) (node (lf 97318121824421) (lf 58830516477995) (lf 981884781841825846) (lf 97318121824421))) (node (node (lf 112711552966797) (lf 12282290327) (lf 3244331) (lf 675616915288408076)) (node (lf 1677910025) (lf 1663051) (lf 94563771711512) (lf 8191264200311683235902)) (node (lf 11476983971) (lf 14698496154) (lf 819754093999734836) (lf 11476983971)) (node (lf 1053944579064430763) (lf 131407411994831) (lf 1026932871938097228) (lf 1053944579064430763))))) (node (node (node (node (lf 548869) (lf 26941055131661) (lf 131407344681134) (lf 6443155540)) (node (lf 647185) (lf 450585) (lf 3350935) (lf 7010501415318493364236)) (node (lf 1269787) (lf 129206375243971) (lf 98962489376792) (lf 999903577860980798)) (node (lf 88255274414894044227608610) (lf 53332690001951) (lf 918833286473154612) (lf 88255274414894044227608610))) (node (node (lf 873787397950718084) (lf 4228243499) (lf 974903) (lf 1026940568519573594)) (node (lf 927837191354318982) (lf 516127) (lf 3309929) (lf 8191075027137100775446)) (node (lf 88521223348365) (lf 13758922892) (lf 5772050456) (lf 88521223348365)) (node (lf 88859811120685952419553286) (lf 57731139018789) (lf 1035926877187604532) (lf 88859811120685952419553286))) (node (node (lf 188423) (lf 1450033) (lf 3178765) (lf 8191029983444245594120)) (node (lf 792721505079361672) (lf 13356277955) (lf 100064618610742) (lf 7010510435711887654948)) (node (lf 6375858207) (lf 16040714439) (lf 7516979224) (lf 6375858207)) (node (lf 7046766631) (lf 15973802182) (lf 1026920777310175286) (lf 7046766631))) (node (node (lf 106507) (lf 1532051) (lf 3277083) (lf 6493920523659648335884)) (node (lf 47832447000599) (lf 12027736550504854511622) (lf 1053928081825431576) (lf 855777394668585002)) (node (lf 6509830169) (lf 531476438915366934) (lf 94564443127852) (lf 6509830169)) (node (lf 92919873962120) (lf 131407411765419) (lf 1026920778115612726) (lf 92919873962120)))) (node (node (node (lf 286739) (lf 26391299260428) (lf 62129856913457) (lf 1053967664244621396)) (node (lf 647215) (lf 1531963) (lf 3227975) (lf 792710507210866700)) (node (lf 120409073885339) (lf 981897982156300482) (lf 981884780365135896) (lf 120409073885339)) (node (lf 99517413531813) (lf 105784551419033653416149022) (lf 1035926877187506228) (lf 99517413531813))) (node (node (lf 4630585349) (lf 7449600047) (lf 7919747166) (lf 1053968763756265568)) (node (lf 5435957261) (lf 105015844192430) (lf 3342703) (lf 855766397941694486)) (node (lf 86321998758028) (lf 6376005711) (lf 119852807929880) (lf 86321998758028)) (node (lf 127005875314855) (lf 1876164) (lf 837769591886659638) (lf 127005875314855))) (node (node (lf 1237127) (lf 97318524526761) (lf 3211535) (lf 8191075019440519381000)) (node (lf 10134659219) (lf 1613893) (lf 9060483156) (lf 7231979450987862016036)) (node (lf 14966595743) (lf 12396716465226540220432) (lf 1026906483659112476) (lf 14966595743)) (node (lf 2751766537) (lf 62129454243941) (lf 100062001283126) (lf 2751766537))) (node (node (lf 1155085) (lf 1499191) (lf 3162407) (lf 7453151215494289850380)) (node (lf 84023517546408279781031942) (lf 15503843527) (lf 92364614205464) (lf 8191237178713918963774)) (node (lf 1335331) (lf 51683154083914) (lf 981879283209945132) (lf 1335331)) (node (lf 58827831877675) (lf 1957999) (lf 981886979388637242) (lf 58827831877675)))) (node (node (node (lf 1204357) (lf 95119165653132) (lf 62129789599792) (lf 119854284357718)) (node (lf 1433745) (lf 34088820228122) (lf 3195211) (lf 5903633724897170210836)) (node (lf 1286173) (lf 1679437) (lf 102260353220632) (lf 1286173)) (node (lf 6641602578041397330052) (lf 14966964382) (lf 1026919677798563892) (lf 6641602578041397330052))) (node (node (lf 11074084997) (lf 16040468655) (lf 3187075) (lf 5460866824533992112136)) (node (lf 3288604689) (lf 860289795624386718) (lf 92361661284363) (lf 882787995705966614)) (node (lf 2214846487) (lf 7449731147) (lf 128649974693912) (lf 2214846487)) (node (lf 8486322024707362447494) (lf 57731273482311) (lf 918834385179476022) (lf 8486322024707362447494))) (node (node (lf 79790579942186610048679940) (lf 1499317) (lf 3326223) (lf 882780299124572168)) (node (lf 1269907) (lf 15369543875) (lf 1035947767908483083) (lf 8781505953182282924068)) (node (lf 12819095703) (lf 6107619411) (lf 810740298346299432) (lf 12819095703)) (node (lf 7046832169) (lf 1621357445551783976) (lf 981884780768084022) (lf 7046832169))) (node (node (lf 81000834017446539126980612) (lf 34638307581975) (lf 3309863) (lf 8781316788803793485836)) (node (lf 1677910037) (lf 1630345) (lf 819749693805658136) (lf 8191246185913173721150)) (node (lf 11208532131) (lf 122610245001371) (lf 1026915280557473836) (lf 11208532131)) (node (lf 129205167038635) (lf 62129856897071) (lf 1026922977138868282) (lf 129205167038635)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 811091) (lf 1035953265466703958)) (node (lf 1695879) (lf 1564735) (lf 3342673) (lf 7010555462912068419604)) (node (lf 18143888187405) (lf 44535388872717) (lf 102262098051096) (lf 18143888187405)) (node (lf 56628540203047) (lf 6913040483) (lf 981883681256456244) (lf 56628540203047))) (node (node (lf 13221601413) (lf 12819226791) (lf 3227913) (lf 5534689829625983565832)) (node (lf 10805715085) (lf 401441) (lf 9060483096) (lf 7305766425083811184672)) (node (lf 4228112411) (lf 13893198023) (lf 119854284357656) (lf 4228112411)) (node (lf 57727112241189) (lf 57731273252903) (lf 8633995060882726027318) (lf 57727112241189))) (node (node (lf 9740061028098951421958) (lf 1532087) (lf 3293463) (lf 5903624713299868942348)) (node (lf 99516339626117) (lf 15369543813) (lf 819740897712504856) (lf 8781505954281794551846)) (node (lf 1318945) (lf 5704810516) (lf 6863008545114027376684) (lf 1318945)) (node (lf 92919941079177) (lf 60480320979018) (lf 1026920777310273590) (lf 92919941079177))) (node (node (lf 774704907479523460) (lf 105015642742935) (lf 3309867) (lf 6272586616372495335436)) (node (lf 18143619751945) (lf 58829979623499) (lf 981879282806915096) (lf 909831585313407038)) (node (lf 1368227) (lf 1826911) (lf 819754094670823476) (lf 1368227)) (node (lf 1053944578930204834) (lf 131407411994799) (lf 8634103159368411021388) (lf 1053944578930204834))))))
set_option maxRecDepth 524288 in
private def p13841 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x136611d80a689af0fac39240cb8196033432e44cd808e1d4a265c099012e101a0f9c21d02e608140f944c386760ee417244c182a2034c07a432185361caa184c1ef07e61ba214bc39f075508361a9835a83ef0a94396412189b2048426c806d00d207dc1b984d683ef1374033806b09821ed4265810f09b21374106806900da019c03583090cfe07dc3db420d89ba01a4035820d025e043c14b84ca841b136410684c300fa0c82184c06d00d6049418484db07c61372184c7b106120df2190c06d00ce0c8426647b9870a1d9415d839c8f6313343d884dc8f6f136c1f1c3f307c51ed6034806b052f0a8c14b47b3821e0dea1b9c38306e5126e244849a841b019c035820c8983130c106c24b0419048609084c08f6301b4033832186960c82090c06900ce0594090475f84760a6c3af47af8092124c3b1873d091e002c0d14449889212323d6c2c50f570b943c1c78300b50ba6023836505d21c8407747a9805e02cc0ec805a8f4f1e0c24a47a582a2034c08847a384e603a23d0c0d704b204423cfc14304ee03a203bc0af00620c7c03b447b840a05cc23d473f8e7e068a3cec7430345114e016805c8523013c229413f852204fc084471b82b61c6a068c0d101c11e6e1f684068f330b0c171479780260b923c8c3490f211c6e121871a8f2b09d43a24075863e01d2391c21f0776103c39181a28f270d940774791848610223c7c3b505e11e361df878b85860b923bac24308b50b6e16d83ae88f7087423d81f28ee311643a2476d80ae1d043a2476b84860ad23b0c0f90e891d360d387438ec20b9239cc43f00b51136028844c871b051c1c644b580921ce2259c06d0ed910de025843688ff04dc3a641f180d607c219ac32f08fd020e115808285d30cd4174407380ce01ca258c1370ee112be09b8742895b0cb43ba405b808a016a02bc04500ad0176022805c821301a408441a18092068203bc06700ed07ce03581f2821701a408542e580960b92171c04b05c50b9e02582e6834b01240d241a9809206a20d1c0490345069e02481a681df011c07740eb808e03aa076c04701d903a602380e880eb019c03a41f580d607d2180c06d0601129625884a4895712cc3b54487890e12ba254c4870951127e243849e8947128c25644a78946129a250c4ab0941122625a84888e6f012439b4745819a011c3a2476780a21d9a388c0510e2106c602881b0837301440dc41b580a206d20d9c051036506de02881b681eb013c07a40f3809e03ca078c04f01e11c3e028870e871b0e2c1c6848285e3014c178478984ea11da3c3c3850ad51c9e01b87268f0b008c17044538296029a1b6c36d0841024622980908b6b0a8c2da435786ae1c622a6c2a50a99116e1a380a688a3030c053444d808a0244022844d08a212cc258843d08b6015c07481bb04de06c23c1c47508791cde1128736892f12d424b47818462029a3bfc04501221134259843d00b6001439c475381221d4c075477d84fe0ada3bcc0510466029a041c13f00d21de201ec03d01051dee13b84768ef3033413b84828eef09bc15b476d81660ccc3b6475d865601143ae4775808a0b9224cc091089a12cc24c834e8ee708f41004059808a001c02c445788ae02423b8c04501f203aa3b7c2c905f51db60ec8439808a10e23b5c44d0121017e022805e8eaf024422684b3087a016a39cc739034516c615285b08e6b1cd402f474381f202c40e0821f08ed1256022805888ff0e641a84477808a11fc25184770342003c002874288ff0114221845f0ead113e251847e8897121c24a40ab889e0242039c045015601cc02c843f089507c614881f087030d5c1c083708e630144398476982fa08e41004767846606c2398c2330e61115622a80908ecb10941c284328ebf054c15b407f817a01fa239c4b108e510fe258843e8907011c048875301dd11ee23d84830499112625a844889031204126474f896a11ea237c0490ebd10ee01f808080ff00d403f443788de11dc21b843b087a124c3a7448f88a2024221cc091089a114421b8439087a123c3a7c74f00b51d8e258848e8ec311dc25184928ebf05d40d1475d858a0b92174c2c506ca0ba23adc0fd0e951d6602380b303aa03f4048844d08a210dc21c843d08b61d5e02b800301d1120e25a84828ea31d4404847558962116a3a9c45b096211423a8c4530e3e03a2242c43b09091d3e00382e488b312cc22c474d808e00b405880f90e97015c39ac0910e6a10f2233c4ab08cd1d260a982b28e8f08ec159473f8e7e11ba3a2c13d01d1122e259846e80cb01340324463896a118a158c095056111d6259848a88bb117425584748e8703a402b874188b21cfe259843c8e7b10ec23b473b87420f7a39cc477012210ec22a473782ea0682240c09109021cd6259844c8e67014411f873182ee06c2158c09705650abe15880a1055d058e0b1839c82f705ec013472f82ce0e72396c427086507ee14e826503f50d9e07383668e5708ec0fc4729847207ea191c30906451c9e02680c303c601921cac2cb07291c9619f82cb06291c8e126846f09661202390c4910e3f12ac22e471d813e009a38dc349014d05b60a7839282d305b404a8168872b0cfc1874391872a028c1c8471985fe0dba38bc17d03f11c5617f83e28e270bfc1ba4711878a1c3e0be823903711c361c0835706dd) (q (ReplayFast.packedGroup 6 0x92c1f985a10c2a0e1414183708497105c3e3834b06e20e142fd420f87060e841f98435053e10ba037c2fd0496083c03783ad059e0c921f1c25f0bc907ee0fd856b04ce15c21b8c37104be17321b8c425085e0fcc2ed40e381c6041c087837107c207dc1f1838104be17521f1c72f0a7d0f861c183850c2d0dc61f081f707c60e041b8841d085e0fcc12f85d287c71cbc29782670a790f8609582590516164a133c4250fad07ee1c1878681c7043c12c826701c504ae1c183850a5d038e071812b014205340fd431585160a0c14484ec85bb0e841f040e38256107c0b580e3024e026400d82dd062a0c921b9c05308b50dbe125857486b310ac210412b825604b401d80e284cb043c13242db81320e5a087c10f0f660dcc16bc7a306f9099613282d705b609642d442db85ae099412c871504ca07dc2c042d784ca0b5c16d82590b3d0b6e16d82d704ca09642c285a307e60d2c20b855c85af0b6c1ac826504b20b5a1acc2db04ca09642c1835504be16241c187190fb615ea17fc34106250a760ca83b2807f02fc01f812e84cb099414e83e304be0b6c17f835907e61f1c2b0841b0b710d6614185dc85ff0dbc1c182ff06b217e43ed85b68b930fcc3e343e3853a097c1f187d906b30d641d743e38c161f7c2e4429d85b6178414e82658f660dfc00a8264853b1f8c1f9825f07c60a743e385d686b30b3c1ac47db87e6109c21747d787e610ba2c3c3f30869160e389858285af16a42c3829d0b5509961d7826504ce0b5a05fc12b025e02fc04047a386820e5a38ac3830b4116b61e583c7035a101a2c9c3850706164a2c4c5890b4616b4389c2ff06dd194613287a2883f04ac09780bf02d5106e1a58416853f107414f83e106e207b43eb43e58506175a1efc38b0ca10a761f982ff0e2a106c1ef81ed053e107c14e81070e250f8e3e385ba86e702840ad81fa86df0e0c1b9836f020e107c20e83e5086607b43ed43758bc6175c1f983e308360f7c0f6829f083e0a7408383748fc7097c14185e28fc30a0c14585108a870a2c2a1441b87e60f7c20d84308bb7097c2ed45bf84be16fa20bc24b082d058e1c28162864f108c1fa83268bc3097c2f047c987061f223efc38303ed1f7608387db853e0a7230cc38b0c311f6614185da8faf041c14e47d586ca19ca3e9c4a709250c9e1c2842e80f301e419347d184be16f23e7c2d7075d1f361c2839c86230b2c19f831082cb05940b085408f97059427347c9870a18423e3c427054a10c22c0c25f0b011ede1cf83cf07511ec611586808c0b0e0c1c286048f570a943b247a384ce009a3c4c35506dd186e1c5861a893302ec24c45f3854617ca2f0c2830bc11df61fa87b08ef70524053432785ba0c9a3b5c23d080d1cfe0ac80f480b302d402c4681838a1e2208fc681023d02b603380ac8e6301243db44dd816a1372174c14505d11c8e0e187228d77050435d4075815e01d2394c14f072d0cd60a187a283e3089c0f8407381720cd2015c02b00e51c5e0ab873e89b7090426d46b782b61daa34bc2390e2d19661e0843681bb03741064651884a10ba326c233036d06d60bb81b484f309e40d244c984ea1322324c7410929190e0ee8730886f09e421b463d82ea1ada300c29707560e84300435787160d5a26ac17d0e510b4e01983a705a5134e18383e8880705dc0dc44018802029420144d187821df21acc35506b1133e137875e899b051425dc36501d512be13b84ae89730fd415287b088df05d425a4367844a11ba1aec659063a18f207fc39f0751039e115877a813f1164074409d827a133200ac09d002a03f400a809b012602740b58053009a027c07f82fb09760b3c267835306b9027e04f809b009e039a13cc013000a1eaa073c3970d4d005604d809f009e013400a83970c8d005604d8093013a05ac0298051009a005413780e7099e1944324864d077e09dc13c83670d2e192a00ac09b012605ac04f804d002a0e5c32740158136024c04e816b003a0054269825701c6134204ec7c50136027415a809f00a2013c1cb868709711346027804d0c850d9e26484d109aa0d4c1b346978ed60f32343c2a50d0d190e0818643020218fe07d863e8c87013c081804d0c83190c07b86408207041408180fd0d2d11760d4845d01dd1f1604e809b00a2013c140825f0565134e0b384c6899f059c26944bb8976059c26747bd80a601441e543d38926129c1e940598882124402c82e28f1303f43c44437886e068a3d6c25f04011e160b8877d845a068a39cc73909391cfe11f877c815b088c056848e8d770dac085439586ee0e5235bc22503510e8e0a684d886df0e0c1b742df87e20e8c1ef42d785ae0b7c013469b802e1e1234cc73f00b51a3613986c68cfb0aa43de46798d1a19f418c86788d1b0c6c18e86b68d0f1ac413a86da86130aa418446838d2a082436a468184120814346411f8d0e081c365411d87420eaa08dc3330f59046608d81190d360474341411b8d761a6408f86808233046408d86688f8708e40be81b28f831d0407447bf846605dc0ee81b28f7b07bc14947bb80d6087422a44cd819a13323dbc22b028e123a3dac153053604423d8c42308611e9e118821102f207e23c1c0c1006e01921d6c3a107591d4e18d83190cd51ba63d382e28cff02fc33844dd865a1e0c173447b87b611ea26dc3c50371) (ReplayFast.packedGroup 6 0xb426883b5030610f4221848b094e05cc33183c50cee19d40e9840d07a20bcc2b0417382e608940de81a28a7f19c429f832b065a19bc26a866c8a7f02a40618637018a197c2e9866300d6025c29f866d0bae06cc0dc81bb08fe089c13d86688a7f031432f80c30c6e03e409b806b008a19c4054805906ca14fc339843d087e12ac2d982290cd21e4433b45d7804a026417845d58cd209bc08e45d3826e089434040f581f203d22e0c3b90ce916fe1b280f48b7711d422c85bb04de09fc32d80fd01d916ee388870f0cda0ed417345b98d02198a2dbc3d90401114602684508b6b0aec33445b380d6089c24745b18576197a2d1c04d01820be40a7866b05ee19b433882c3065a19d413284b50cce0d24053821b047a0904332866302ea0efc0e1879c81a704cc09b81350cb6197406980f08ad70efc33a44af828a050432d84c10cb903d607a865a89370304061848d8cbe122615f866687a71c6c3ea42d3857219a2019c2c3065a12d413283a70cce02ec20983d3077e198c120803305c612241a1866f097e126c16944898182013414880a70cb6053c3ea4033874e00cc161848d09120b4c337844b088a124c25384d10c6e12d413283430cce104c25783d089a302d402d44af877219dc1df86630482014422584450ec60cb402580bb0f52134431b80c1014e04cc0a6848f044219a21e9c4af05c9099625a82f90cd60b0c060832d0e4e19842b081d10736198c0f08065003209941da83d305c912d617c866b058619dc006840d0cce1c9c33081d10969157605d841306a1136617c866a89a30ed4036866f00d619940068677047a0d0c205c3e7081512d61dc8561098612be3e983d0879b0cfc1e6446f80d611ba243c75f0cb9004e1e0833b0ec611cc172801309a105be05d822d0382157205bc0b7027605ba1bbc32d0ce108ee11d866506ce11e424383fb07b20f6c33783770e4908ee1a2815b009a08ec26c829b0182197c09b865b0f4a16040c04299866219c20fec26f056905be20783bb0386087c0b7806b00d2002c332865d0e46068c14d823b040611e40fe848707b20fea0b7c21f009212d4240816f02ea080c33282990e550e261dd85a10ad5069e1c4835080ab19c41da821f0b420154123877f065a0cc4197866d0cee19cc02984a50cbe031c38d8669095e196c0ac81a68b43000400586988b1301b4195877e834f0bb40e183b500a60e1c13781a7091610f402d8029053d12960a78345072d0f5602f8636870f035407a42a78cea00360eb83b908220cb400682a705c9003620883b9065a003417382a78b12124a006c00d0822088c05d832d00960f5424e848f06a20e1c21282a708650f5620883b9094a0f522c4c4a707a9161615f865e838f071c33a4583881a19c22c0c07b026115ee15282a30b6515d615285b4880706dc20181ea863b15d4351831d0ce115d618f83190cdd15c605a8739097d15be1a383e3078a0094178456d85360aca25fc319097d15ae11681c90efd159e38f844100b914be19e847e8207040c29786408ac706bc0f445618cc20e9c335455f8ec60b920b6c02302230df4088837881030ddc0b64035806a02020d3c22b034d157619d86588a7b00b429e455383b2017a29fc02d092906060c081f88a7b072c02b411182aa0442297c10102be040c31f427184e21aa20ccc037075e0662287c17d047206c203ac0d300e913ae060816a89ab0cfc16582f0898f0eec3c2847909520f421cdc3bf07360b92262c7af05ca003400984b4819f033c07944bf86560d3a1d8c195076112f60218314896301143ab4197832e0964395445b83be05dc0d842d386320b4a199c333058a0b8a21ac1450f2510ae1f3876a883f02cc02d441d888212521adc33b02e20d6a20dc3850979105e1c284c487e312fc3e28287098d0f9611e81810f590f8e1e28264875b095c0cc439b83a20f4a1c0c0470ea10d6e1e0874309a1016607c80590e3e12c400880030dd10276034809c81b7036c1ad437587061cb205ec0a10146101a040c0bd01010dc6151850a86db056c1594359829204521abc11502590c9615282a30abd01d60a880f0806300c403a43158592009a16ec36501390a7e1308263004d099612081b2841f1814107425b84ba096c013424b854616c20fdc2a303f5083e303838b0c1104ae095853b071614c20fdc5ed071617ba0fbc3150aa60a1c27541858132028c0b5411d812e025415a40e3879e0fc4071410f835e0bb41e540e3823a105410282dc80df038c132806f021e097c2ef410f80de038c132825905061692037c0e300de09642f085a880df097c071810f04b201bc0c2829f050616ec1ab85ce830b167c2bf81f70b2901be12c810f0742038c0fd825f0496083c0c2806f05060dd20fdc0e30ace097c0fd429f87ca167a0fbc38b03ed092e2f182830b5507ee2b7856303f615b2107c59f0afe16542c681fb86aa0d62071c10f04ca038c0fd820f0f92092c38981f707c5092e2fe842508660a943e8420f8c221f242128433054a097c2ec41fb841e038c0fd829f07061c4c0fb862507061094125870d085e135419283ef04be0e7c1e485e8853f0e0c0fb829e864b10941b68380853f097c2e0420f83f6043c1f081f704be1cbc28741fb81c607ec1c1820f03ee16fc1a5839a84970e043ee876483f7043c071825903f6))) (q (ReplayFast.packedGroup 6 0x102c337400b8ce20064331832d0016196c0ab814b0cd2197c11580b900b218dc2b584370167072433a409d838a10da02cc671065a002c32d81510cba01a409980190cc601240a5865f0172055c334822b091e1d8c02c400b8ce20cb400c8663009204cc059865f0172002c1b2867302b60554334865d019608ac13b8069091e0e043b180f90c6e016617c86750f1a19aa005c6710166197c05c832d001619a40a9865d00b203ec04e4059818219c4059865f001619a40ad867307320cb405c80590c6e006433180a3045a089433b866505f20b9c3358763093a0d34215831c818300642b58662801719c4059865f065a02e400c8663045615ac00540b38ce20cb400c8663001e05240a7814d0c6e19743398669016a0d940414065829a055c32f80f90cb5007e0e4822d0711006600f80190cbe02ec0a581b70c6d006600c80c1020a007e00c80b308b2099433381e1003e19a42d8814b05220f4202ec65f017618da00fc0b308b2017400c813302ae054c0bf865b019619b403280eb0cee007c26d4265857e0ae432f814d0cd105fe099815702a6056c32d80cb097619ca059c019087a02cc0bf8636816719d400c83bd0166199c0ee84530cc102ce059855280bb0064132863700ba0774333867501660e8c21e85528747099400c805d0c6e0774333826f07450176132863704de0ef4330802d00ba10f422c82dd0cd209bc22c85b107a3052c0a4865b0e8a19721d1c45905a60b760a6815702a6197c1e8865a855702ec2464265803205fe05d82dd0cbd00661e980190176122432f40ed8e3e110402f40b181fa18da00cc65b0c6e02c400c865a816303f432f814d0cd2053c339817f01da099200cc637077a02c407c80190cee03b40bb8661005a015c21e84590b6a04cc0a9801f019603aa00cc63701f202c41de8133053200641d18001000600b41c08661044608a42da8667055619921d1c0f9077a006405881330746015c00487c087470e8c02283bd026602c400c876d0e96197411781530cd10ef60508339077a116c1f143bd867211341de865a889b0ce407286750072075e0eb866687c7120c33043398cea076c31b40ed814206cc1f1866d036209bc1da8133089a19cc19c83d30cb60d9407643d382ae052c1e944a78ce611360ad844c891300e4244444d829e0f4e2da865e81db03b4230844b01090e8e082865f029606de07e865a810b0d941734065837602140a6865f00ca03e4060c2dd0c6d021633480c10109026e21e84590669021631b80fd0c6e19a411785b50cbe05240a7865d0ce60cf4042802d0cc2077404d80b30ccd02160a480cb0376159c19a406582a6197403482dd0c6e02140db806507450b760f08488836f056c339833d02a6197403480cb0266028431b80b1010a0b741e9866c810b021433a401984de025405081b10a1e06dc0bb86650cc201ac114844300ca006431b444384e619a21e8c7610cb90e8e0bb8660819b0af4333409b819a01a409982730701021605180950142026c31b8085045208bc11186650cd2199c0be83a302ae054c0ad865f0cb61974065867301f20aac330802d03a6015c3b6843d088609bc22c84a7037213341da866d05e615842c183d08557190c15587a687a701a422683b3805e06ae179866a834f08b40e48329068a0cfc33986710cde02d40d3858880cb05340ad865f0a5e19ca00cc1ab0032019200fc17d0cca05dc330801f07660f140b983d30cd90ece0be866502ee1984012801f076619b41b2867306921c6c29f8729018d0ece1a382f084f308a433b821d0cce05cc29f41d183920efc13c4039818607840328675006e00e41d98039006e1584330865b0176197c0f080fb03a213d21dec0bb0cbe0ede13f85b486c3073c3304351865a00b42688445093e10f423a80b506c219dc20683b906a213743ae866f06820e143394361805a134421e847506860d2433786730eba0ccc1b083bd076e108225ac65b04fe0b4a24cc40d0ce90a9e0f082a70ccd121605d85848907074433a429184e6196a132c42d0ced03060f0848281771214007c00f00670bdc336400f8b4619cc17c866b093200cc0dd86630cea03041df82c306720b9424987630e7a12741b38665047a003c32d8291068619c433782650cce02ec20984be801f198c01981bb0cea0efc17c866b0586168c339833905ca124c39e84910e3e09d40d2800f0869126633a82f70ce212d433640338cc612643338675038619d43c1867105ee1984019866c893319d433882f704ca19b2242c485018201940dd81df0cc219d417b866d0ce200ce01984d8890b19d401c866b006e198417b81d10cda00cc33844838572199a22ec3bf077619b43ba8676882302ec3384387857a197a005c143008e09dc005848f090611cc00781a880170024005845c849b104424c41bd8cb609fc334417380d60f14336804b0cea02a404c8095012e05cc31b80c108a219c432f8667065a104c10e8205039a034c24041738cea02a401681d300b610f42218173090a199c10e8205049a104c33841738ce205cc19683310cda0f1433b4173818a197c33880a9012a116423a802d076a01ac0b9866d09ba12b400881bd0116089c11486690cee0e1c32d80f906ca03a4339826f0d6d0e1e13f8386837b011423f84ab0cb604d409c865d0cd209fc26041738ce2) (q (ReplayFast.packedGroup 6 0x2140a780910e3e021c33680c9004209040dc826f0161053e043819e810b00840a7823f010a098c0d8405d81aa196c09e8069023a03241c0875901f60172042c671035e053c0a683b501aa196c09e8069010e19b4023811d065a056c22b86770896021435b86728213035432d8069027a032408e80470156118c15e81090cbe045c0b4413f81aa196c034813d0192047402380ab08c604fc08b82bd02d2197a0a7c669010e19b41bb80d5010e0f1c0a6865b027a01a43368047023a0324048871f038a02c621a8673069205fa043c0870162071433440b1829e06dc33180b1035a021c1378023002e0074005810b8ca20ab2058c08701aa196c058808704de00843b3850f0362199c332823f0822042c33441b781aa196c13a808682170a8408541a3805e01642b8834f0cde0c5c1ca414f8046053c1784151853619920a7c08704de035432d8021014a06e4058c2750cc5021e06a865b008e04740438329068a0cfc1a386730cde19c433b814500da016422b849f05e619ac33a840d097d021e058871f08820bdc31b80870cc6053c33382f3038619aa0a7c1b7029d021e17b863701621c7c220845f0e7a047406081510cce021c0a74151823a02cc0a8805a818307040608151800a0682058c0d50cb602c409e81a88163035432d80c901d20bdc058414f81aa196c023811d0046054411982350462198c3348665028601ac0a7814d091d054606a865b023a032400e800b014e114405480c50c6e197c07c813701d20e0438f80010839042e03580d50cb60474064800b0286042c33381a30cc608cc0a8877908a2031431b865f01f207140db8380838b035414841a382a2035432d827702ea042c333814300d6011c08e8023003a002c0a7847d091e07d41fc8677046e01940538637018a197c33a80f9034611da0a8c345068e0542085c10b0353035c32e414f88e61e3c31e410b8192035432d81430352042c08e806b06d207140a7866304ee0e3433984a5070d07161a2833f0ce60dac337414f823a035432d8143008e07b40a787bb0946008c0e2867703e20ed426b86750cde103c1ed83fa83e3008c17841c5878a0bc20a7c021029e19dc19b84d70cdd06a606a865b028601ac023811d08ce02440d481b70cc5070e3d48674836f0ca401182f1078a0a6433b41a988d2113c232847302ea09dc0f882490341069e11f82d282970ca40648021068e0d241a1866d0ce619bc1b586bb058a052a0d1c00b0386072433384510c6d067e1bb866c833b0eec33a41738f2e06a20a8c1510ced056e19d81bb054e18dc2e0843882a310b4339414d80b219c20a5c301051e16da08ec11d01aa196a08ec21b003a002c0a681510cee00840a5826303720ff405381b1023a19b4064817300c618dc07e800b099a056a0bfc00b086a056a0b9c21b001605340a886770042052c13181b907fa0ed408e866d011e1184225808502b70e5c3394157890a18da0a8c22f0cd2086c0058263056904760a581510cee08bc08e866882a300840a7c26309b5047610d801d0016053c337833f014e098c08e414f84c60bf40a6814b0042136c1f4414d8296053c33b82290cca05343b440ef82b603ba0a7c14b043603240108151068e0d241a1866d0ce619bc0ab81b904de053c32d8365086a056e3908332829f00840a5821b02ae06e413f866907ca053a0abc023002e00743288151076a0d0c33783490ce60d1c336814b04360324010800b040219941138669056e1c5c137815385d2196a0a8c14b0436008c00b801d0042002c053814d0402199410e8667080a05cc330829f0c85052e0a5814d8046007400b86508297198c005822b0cd208943a3866482930eec11681c9034611e424f81a68023090401681bb00b2002c33a814b00b61de421e80c508ea116432f8105029a196c0728011029210220a6c65f029a16d20a7c2270cc9053613f811c81cb197c09b83350baa03a201cc143087e011c02c85b30cca10f423a80e50016002400884ab045608843318667007218dc0a487c30f7e06ec330867502961de415d80c50cbd052e1a383510cd905261da83c5095a19b2075c143008e016407c800701da10f421f847508b203a4004801101d619dc2b7866d065a12b42d983b50f861992076c0590929001e0a1804700b200040038003005a03a433084610eaa1efc22583b5095a19b41e2867701d70cc4117848e8183070420f40b98cda170433682c3065a0b943b1849d093201ca04ec66b0cda0b0c196804b00b2002c1a080b90cee027432f82fb009a030c22887790f0208d433186650cd20f0409c855f0b650276336832d00b2002c05d80c50c6e1de433183c1045a027205cc341001608dc22882fa80cb0d1c005801f846e114200cc06b040a1202007c00b0436088c2288666801719c4005832f094d002e0078637001600ca007c00f0cbe19c402c80190cc6007c0348001001219740a881530cb619a407c86490f3d007e3388059003e006433181330cea07243bf822b0cd2055c0a980650cb61974051c05f087a11643ca400f8ce2016400c86630266003c0a5814d0c6e196c3d8866880b302d405c805c803f002c336801f05ee18da00fc01f0032198c115819f033a19a403280ed05b9007e1da800b0cda006433181330146028417986750cd6072400f802f0cee12c4035806d0cca) (ReplayFast.packedGroup 6 0x18dc0278667018a197c07c87c10929013e00f80090106196c0a1800d009e19fc1c3404f84de020c32d800f0c6e013c22c80fd01d1013e0078637087a075402c401f8ce2020c32d8143001e18dc137801f0eb2199a00fc00d001e18dc041865b04de0314008865f035e03aa00cc08303360a02006c00d0016020c32d8137009d0036032866500a200643368053003e0034331821f001e18dc0e08411008a002c02f848f00da19bc19f80a7047a19dc03983b50b4101ce0068663033a0482032c051003e0034331821f001e18dc208804500d6123c02fc00f0c6e007c0068663038219c421f80590cd60064179866c80b300bc2684055826e197a028c671001e18dc04680190cda007c0068663065619bc02a84d4803319c400f800d0cc6087c007863703821044196856b086d003600681a7003d00363388051003e091c0078637001619d40ec80a700b202ac336800d0cee00641a48343037219cc337826f016212d41b280ef0666000c03240598cea0164177866c80b30ed40078637003e104c005800d0cee0d241a186730cde1d743b1849d00e6013e0b5865e803f199c00f8674809300bc2b8403381ea197a00fc00f0c6e007c1da803300be007c00583bb077e19dc336823706e5007e00f804f00a2196c331804909921f1400f40498f7a007e007863703b6007c33b800f0c6e002c02c80490cc5016602c801f00161de417783c680cb112c22284d080b3003c31b805900bf198c02f87bf0cc2019433680910ce10196007863706a219c202cc01f0cee003c31b800b009308b402487810cca05341b3848b087a0164336833b086d016600786370766016a024c22d001e18dc194814d086e19b41a2833f0ce219cc337840d0b1205240a0814702ea1974334866505361e9c0b88660803f002c11b801f014d00ce00786370392074c33187bf0cc1007e338800f0c6e0d0c33783470cda1d74225844509261cf43b1806d069219cc1948059046e007c33180330102016a019c00f0c6e000c01686610c8609bc13e8152803f003c31b800b0e6207440fe8668801f126c2428667001e19dc00f823704a9003e33a800f077200ca007c671001e19b433a800d0cce103402c80bb0cbe0be433580c901721d8c339849d013a12fc337400f801e0bbc00786750ce2103405d865f068a19cc1cc8630801f19d400781d7001e002c0618779038e198a007c00b001e198c242866701861de2007c0bb0cbe019433980b70cd2033403286730176197c09d833d001e013400580c30f02012433240b7867a19d405d865f001602dc333823508a1019633a800f0176197c032808d027204d4334865d0b0608ea032c2ab001e013400580c30f02114433282350cd20d9c238874f02ea0a8c0fa83f900930534237401f829a121433381e30cc207843318171018606ec33a80bb0cbe013400b800b021211441948049011608b411582250ce219dc334866500ca007c1a4845d0cda19bc33982c507320b94248849309421cf40d2826f0b7e0e3c1b58486809319d400584850cce0424228832903c2198c0dd80bb0cbe012433b8065069219b433983bf02761312024c67500161214333810908a20ca40f086630092078c33081bb0176197c1dd878508e6042c069848e821719d433183bb07de01b409083cd0cdd0426242866703c2198c0dd86750176197c10d8237046a08c433b86690cca0eec09c829908dd007e1a1801e81930cb43c540198cee0d0c33783490ce60b14036804b00b20ca40cd817702fa1984332821d0192006422a848f0826113c3b181f305c60b941ee83630785032605884ae8157199c2098411068e0cfc33b866f015605dc0be86610cca073423d40ab867e19bc1a28673068e19dc2088017037206cc0dd80b10156055a058c145028e06f2055c04500da088c194824d09621d4c01482c70e3902463df8661005a017c1a3833f0cee19bc33a81d3081a15c40d54087882619d2042c34505e619ac26a802f0cde19d402f866703b2104c2b8405f80161de4008c0c50cbe04143df8661005a031432f86710152005c02f864d0e1e06ec008866500ae19dc29f84450932196c24f80730e7e19ca02fc675018a197c02f83b70cb5017e05487bf0cc2074c02f843d08b2031432f826f0a7e1d14332865d05761f0c0be866904a20c8202ac1c10822015433a4083802e002c078408183b619d202ec0fd00bd011e1a4872880430d040404017802e06a200ec3e70ee5005e043866d06ee008433480470cce02c400e800b0046005c02e826f02150176023866708220172010c0470042199a023c0910cee021433180d50cb604f408e800b046e053402384510d0218da023c0910cee035432d813d00d2021c3368047023a0ca41a1834908ae19bc339844b058a0d941714021816210440488677010a198c06a865b027a01a4043866d008e0474010800b029e02ac041813f0212118c24b83650cca0a3c339814b04020f641f3866f058a0c041b48392816310440488677010e19b4121823d0cd219941bb813e8123053406a865b010a198c13a80870cda0cec06a865b027a0474034804708ae112c22a873d010a198c1e08172810b05340a78085047208fc11986650cd204fc3334085812219dc03480d50cb604f408e8085010e19b401081b302b619c2048c06901aa196c09e811d008e)))) (q (q (ReplayFast.packedGroup 6 0x2641294091846e07a2047c2d9075d01c6272852500e2140a046c61f041a1832045c6190c4d022604a82da810f0d4c06d408585520dd2041c15d00ed02061fe83ff00ed007e05a811a8033006407e801f06ba0c6418f863a80df01bc0974015802a1dea02bc01500ad015600a805480fb005412d4077802a029a013c015004d01ce03e821680df0d64098404f86ca013a036c0d501e1007e00f863880b7016c13886aa80d701f410c40158f8a0fc400a8417050e106a034c3e907da08f40c040658e161bfc1ed86e680bb164c02e859e809b04a40378114806f077c01b806b036900de0bb81df006e066417b82570099006633c80190cf60c7c35c404d836209041e34037806e0904036845a806f077c01b8177009a01a40ef8065036901b60ef806b806e05dc026806980aa0eb2032c2f5078d017e0c7826c809f013c224807680bb0e2c2ca405b84ea1a3202cc2a30a99015e0c58191004d015613187ce808b01142a881610a89014e06b811280a30c140b6404f865a1e6200bc233002d011e1a1842a805308b4014404582ce1f2a01cc59b0b5214240b387cc80670d24203402f85721052014c33b07821d32010c3ed07d208f4204401f8cae0c6c32a40198cf21ad200bc1e10365004601281f903fe08f4269400f85a20ea2001c0030d1e1a24102868a801b184c1c2862880170f84315400980121a9c07e864e8013041407d8646800f0a941b8400380061b8410486cc8007082c10386c88003020c32d80070886001c137800b0cc60024041865b001e18dc001865f01f2000400680a9002e00643218661005a09e402b8665087a05f422c80110196039200cc00f0006031c00640078016198c041865b001e18dc001865f01f2000400680a9002e001c333821d04421994334867502fa154c008843d0ee21972003c00b0cc60004041865b001a001c33480190cca09e4330827b0c85006600386690016198c00480830cb6003c31b80030cbe03e400680a9002e05f4008865d0eda00a4016866103ba08440cb4007801a19c400586630012020c32d800f0c6e000c32f80f90002023c04580a9045e001c33b8057087a00e404f40118f6a1604190400b8002003404b800b045608943348665002215b432e40118106196c0068009001e18dc001865f01f202a40514009801e0ce2001c001001a0314333821f0442198c3348003000200340628667044219a410e8665044619dc10f8663011e022c041865b001e18dc004866d002210f42dd8365008e19ca008c00d001e18dc041865b01520172004c001044219a410e8665044619dc10f866304f61c42000c001011a020c32d800d0152003c31b86710b720ddc336800f0c6e0cbc19886730cee0f140424001802200643318001000709ec0dd800f0c6e1ccc1b040018106196c007863701fa020c32d800300aa003433f815f00060144222849f0106196c0a280110002007c3338675073a1572001c0110032198c000801f0cce020c32d800d0152003c31b80450e9600a4001802f005a0e04335866104de013a000c0830cb600340548097001e18dc005806b00d2022400080090cca197402b829b087a11643bb80e88033020c32d81c7003219840b88021087a122c13a81a080430064330800f0c6e00b40e380528033003c31b80830cb603f40108667038e0044041865b001a025c0078637001600cc00c813d028a04dc32e86730cbe19fc028843d088a122c24f80590cda05bc33b86b704de0acc39b815080b30034041865b026e197c33f81450ce604f432e81c70126003c31b801700b219ac04381a280b3010c163817a80a30034054800f07a900660e38019001900ce041865b001a02a4007863700d601a404486650cba133c23b40218106196c00680a9001e18dc062865f026e1a0200fc0830cb60034062865f026e0066054800f0c6e011439a40118106196c00680a9001e18dc33481430032199c062865f01f2004433180b301cd0046041865b001e18dc00680190cce031432f80f9002219a405486430cc200b400f847f00ae002404d401f801e18dc3218661005a0034041865b018a197c07c8671028602a402281bb0a1e19942d9843f01d90066008800f0c6e00640e581c1004219840bb866280330034054800f0c6e0114041865b0cd2050c00c848f08e612ac21e801f0cc609dc060401f8022020c32d86690286003c31b8045001a02a400c84ab087a007c3358033005200b4330804f82ee003404b8093001e18dc00b81b9076a009c18a82c70cde19b425986748067020c32d86690286003c31b8045001a02a400c875a803f003c31b802f003d006600886690106196c0068093001e18dc00b806b00da000400486650cde00643308179097a19ac010801f087a116407e83348043003404b800f0c6e06ec0e081b10cc5007e00680a9001e18dc00b800b00b2015c33f8032803319a400786370106196c07e800f0c6e0024041865b02860034054827300a1004633480190cc6007c027866b002e01ac332817d00da19bc0068093097a1984034865d0012000413780830cb6003c0088667018e016c21e845905e619b421a80210ce5016e00786370396014e00680a900b5014607487410a790046041865b001a003c31b80c50022197c0d780f9039e12da027c01f0012000413780830cb6050c00680a9001e) (q (ReplayFast.packedGroup 6 0xc0c782f90025000e0118025000a0004004800305f2004c01d826b007e011c08a813106f2022421d4009800e032a002c2cd0007000400482c10046009400382af04d206ec16483b1078e03cc0018203031e017c06c8045002a01cc09280c7014206e400b801b003a009c0108187000a0622010c46b08da11d425484c307ae103437a401d8df61c1436b86df065a0e6a00dc01b004e0e9c375835b0db1006e37983a70dad005e38586f90daa0d6c36e4015804603cc160802506260bfc052818501a606e409586f70db61a1c014870880070b2400383c705f600d41d88009004a07fc01180f300c6000400d82af00420c2c001803703c609ac1228131002a02fa001c2af0762009400481ff00020b2417e8007078e008c17d80f30042007c185803504da036400b80030de61bac34886ed0de21b8c367840d077208242bc40178182026c04682df041a1882001c035004a07fc01180f3055e06ec00b81e5037202841cb84eb00060e9c36582bf0d79005e01a82c1004a005c04a84eb003a0e9c36b80278d8e1b4402d8028803b0324373801d0d0613ea00fc57b004e15d4125839f06a610a42104009800e0fa40008007078e1dbc186839105920a7401182af022e03cc010818f00be03641f5870f03ca084c022801f01161c0438486d30db6103400480b080430e441578117006a01bc06c8045003e022c37b87010dde1c2434983b9081a0c7c301401f87221c2c37c87030de21a5438386b300960cec03380af006200340058145088e0fdc255401d8d2a1c0c18f86f0800f000404b8007003a0bb4200401d800e0bb401040198596025a003c019003a000404f8006803b010c0004019800e000404b8307060a006420040078762001c00080430d36007c0c7802b05f20072015c18f0796090434b806904d61e6c26580bd0066061421d83790099007e1d88001000e0abc021869b01e601041708025059e06ec13680d905f2004c0f381eb076a090402782510056101c019818506f200f4066812b0e02194c37e86f70da600b400f402b84060364157811707fa02041f6821300a2014c091872906fa0264329869300561ac407e865280a7045c09680cd021a0554095865300561a4a028c0d90079013e03484cb04a5011e0c283590e520de2021c2cd012d007600e82410121007620480930139001e003805f031e000404b8025003a0d0c15780cf0086085c10a807b024e04941278082808b009c106824a800f000404b800700870d0c1cb8391061a02f2003c001012e0b24011834307de011c17d8063006a001c204840101420c340b58356800f000404b82c905f600d417e82af079616b405d8037061a09b406c8043000e04ac06a80708087010c212820d004e10c2021c2870b9e170c3c485cc80070abc00183250d661c0c37c86f10e0e013c34a402185960bac010403d86be009e15182a50b5d006639280a6802707ac05981e680130e441d3808b0ddd000612c80010012064c0c7801900a206540c7818d03fe09741578007032605a40098027022201f401e8311061616b407080a30086041c14a851f0a3a13e4071851a80870dec08c837f0086139a009c007008a004c2854051855e001c0b4806900fa0144186803d00a6046427184df06ea1382022c007055e05a41c8812b010a1b0c37281ef00890066004819301a1004e095872c8003096404380610012064c0ca818f031a060c0b481bb055e07fc135825d01e6100400c810300f201fc03181e3006e0bdc06f80d702220914196807d061601dc099800101ee040435240018096000434e86a10d3e004c056408784b2021a04cc35f041d01661d5808b00b1021e0308009032606540c7818302d20abc12e80f300fa0064034830d00f30e4406940598866109421384230ba1006602c857b0aea0e7c1d583cf00310186004816904d609740798061020501c6280876509f9018601b82f7079500ee0508095013900261368259015202dc01d80610012033c10b81ed00e2001c14985190eca145a038c2af02d2033415280590496021c0b185c4803317cc04382870b95002601d80b9019e01840f581e70466096414e82af02d2025412987a10132022403c80c7061e0024003812b00e21bbc36983a70e0d002615780cd0012006402c81fb010e036c1aa85fa80e305a405580710d09038628a877d0a25037e35f80fb0d59035e35780fb0d81034e064808b01a5035608f86e481a71ac407d86c2819b033408280fb0c89033635280fd0c95014612c807d0022014204ac0a1012a094a064c6b301f61b12028c0c900f9009e028802681970bb41e3408b8116002a064c30707d9031e16b837a8117022c00683cf0f91022e00683cf011502ee17680ba810b13dc27c8501010a13fa062c5eb0b7a17fc33e8564818303042bb40c38bbe17d431683090ae503062f386350cfa17da05dc1e1079502e6011801b01c102de068826c8087137c3ed84e880830104021826c80170f8430e838b001502a6054826c801f0e7c00740a38146152a05ac635097218ca059c233037102c60df84c68157059427281670a9d02a602080d080e70864054821680d701cc03580a9849e0802053c3030b59028e2e48548813f0b5404b409d880607a204dc5f10b8e183c33e8568801b00341c1861a812f025c0c9807c812f09b406f807c8127) (ReplayFast.packedGroup 4 0x14841678323025500662a387b90a71005e00887b90a69005614585aa802700040018013002e0a2c00a40178a52149c193852c802b16342c883270b15004e295828b0b1d00462a185a6800706bc1e5826304be043c17b856303ce015c04a81af00da0a04158800280170f3c005400d859e0c8a001c1af0005002e1fa802f0ef900261308054800b090c002400786f6056406340058e920db41bd400184ae0002001c0810791000612c8001012e000c16a80070006134c0008025000a023c004801d0042002c00980c08017001c00184d300020094002808f055e004400e80090016006417580150306005c03282970c5e1d94311400b811e007c1c8800b0e0e1bbc1d383a500b1002e005877d0019008604782af0e160084182837d003e0de408682eb072d008604583910e11007e18282cc803b000c0478009003d006e1a9842080270fcc05a85e4800b063c0354003804a000c0028013031e0052009c02500060b1c14e80050002001c00c82eb07d2007c15781ff0026030406180c50696005c032836f0831004e1578003058e0a7401280050002001c00c82eb07d2007c009801783760bdc01d839706f2022c37e87010e12194c377840d0091004e00c82af0de21bfc17b80130e06060c18c8600802b0bdc009400585da000e01280050012))) (q (ReplayFast.packedGroup 3 0x3e1468504801b0a2c278400b8f7213c2003c007051a0a24283400789e60a2c2ab40058f721552001c00300020014003812b0032002c2a280110b0d002e006839d0576161a003c28b00720174397801504ce1652002c0010016003c0028075000d002e0018019001614a429885450742109400d400b801a004c00287b9001614d2002c1af0009004e03a83f30e760bf41be400584be0a0400283c880230a8c12f8518801b1ee429b400380260004001800d001f003c005801505161ee42ce400f80220a2c3dc8598801b005c00c83cf07ea003c00e85310a460f7c07f800d0a7500761e7800f07ea108c19387b7085e) (q (ReplayFast.packedGroup 2 0x1e28287b90a0d00160018005000e1f842bf828d0002156a003c00500061ee4145828d0afa00042ac4005800614443dc850c8007095c0048003000a1ee42cb828b0a6500162d2828b0a81000e12b8003000e002c00287b9001d00160058003000a001a005c2890006001c008800d01ba002a008c28b09dd) (ReplayFast.packedGroup 1 0x1c00080050016000a003c00b0012001a002c2850009002e143800480130a0c0024003800613cc27887ab04ae13b2001c00303ed)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13841 : (runProg 5 (evenMask 217) (s13841,get4 s13841 0) p13841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h89 h94 h96 h100 h104 h116 h124 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u60 := (R u124 Z3071 124)
  have u128 := (R u124 (R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s13841 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z1075 u69 69),(R (R Z2872 u120 120) u127 127),Z5743⟩,⟨(R Z296 u69 69),(R (R Z1392 u92 92) u123 123),Z3545,Z6923⟩,⟨(R u28 Z558 28),Z1897,(R (R Z4777 u76 76) u112 112),(R Z7788 u104 104)⟩,⟨(R u89 (R u65 Z854 65) 89),Z2402,Z5323,(R u89 (R u65 Z854 65) 89)⟩⟩,⟨⟨(R u65 Z31 65),(R u7 Z1137 7),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),(R Z5803 u107 107)⟩,⟨(R u71 Z330 71),(R u32 Z1554 32),Z3754,Z7144⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z4850 u76 76) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z938,(R u57 Z2512 57),Z5393,Z938⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1174 71),Z3355,Z6733⟩,⟨(R u71 Z365 71),Z1659,Z4103,(R Z7456 u104 104)⟩,⟨(R u7 Z720 7),(R u71 Z2018 71),(R (R Z4883 u76 76) u112 112),(R u7 Z720 7)⟩,⟨Z976,Z2632,(R Z5461 u120 120),Z976⟩⟩,⟨⟨(R u100 Z183 100),(R u121 (R u89 Z1276 89) 121),Z3430,Z6887⟩,⟨(R (R Z488 u76 76) u106 106),(R Z1763 u106 106),(R Z4743 u76 76),(R Z7641 u116 116)⟩,⟨(R u32 Z770 32),Z2200,Z5214,(R u32 Z770 32)⟩,⟨Z1002,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5490 u112 112),Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),Z1082,(R (R Z2876 u120 120) u127 127),(R (R Z5761 u106 106) u112 112)⟩,⟨(R u7 Z308 7),(R u32 (R u28 Z1405 28) 32),Z3633,(R Z6957 u116 116)⟩,⟨Z620,Z1905,(R Z4795 u76 76),Z7795⟩,⟨Z890,(R u63 Z2411 63),(R Z5370 u120 120),Z890⟩⟩,⟨⟨Z35,(R u7 Z1145 7),(R u57 Z3032 57),(R Z5818 u112 112)⟩,⟨Z334,(R u63 Z1566 63),Z3800,Z7202⟩,⟨(R Z699 u94 94),Z1977,(R (R (R Z4861 u76 76) u106 106) u112 112),(R Z699 u94 94)⟩,⟨Z943,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5399 u112 112),Z943⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1193 32),Z3373,Z6780⟩,⟨Z387,(R u65 Z1692 65),Z4350,(R Z7510 u116 116)⟩,⟨(R u71 Z733 71),(R u71 Z2023 71),(R Z4890 u76 76),(R u71 Z733 71)⟩,⟨Z980,(R (R (R Z2661 u113 113) u116 116) u123 123),(R Z5469 u106 106),Z980⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1288,Z3447,Z6892⟩,⟨Z514,Z1791,(R (R Z4748 u76 76) u120 120),Z7659⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z2295,(R Z5271 u106 106),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z2766 u113 113) u118 118) u125 125),Z5499,(R (R Z1021 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1103,Z2888,(R Z5790 u107 107)⟩,⟨(R u7 Z317 7),Z1461,Z3647,Z7001⟩,⟨(R Z646 u69 69),(R Z1920 u69 69),(R (R Z4806 u76 76) u112 112),(R Z646 u69 69)⟩,⟨Z902,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z5379 u106 106) u120 120),Z902⟩⟩,⟨⟨(R u1 Z42 1),(R u71 Z1158 71),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z5844 u112 112) u120 120)⟩,⟨(R u7 Z339 7),(R (R Z1602 u96 96) u127 127),Z3854,Z7262⟩,⟨(R (R Z704 u94 94) u110 110),(R u7 Z1987 7),(R (R (R Z4869 u76 76) u107 107) u112 112),(R (R Z704 u94 94) u110 110)⟩,⟨Z964,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R Z5422 u107 107),Z964⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1220,Z3385,(R Z6791 u116 116)⟩,⟨(R u89 (R u65 Z421 65) 89),Z1729,(R Z4570 u106 106),Z7532⟩,⟨(R u71 Z742 71),(R Z2055 u36 36),(R Z5038 u112 112),(R u71 Z742 71)⟩,⟨(R u28 Z985 28),(R Z2689 u36 36),(R Z5476 u107 107),(R u28 Z985 28)⟩⟩,⟨⟨Z267,(R u28 Z1346 28),Z3500,(R Z6896 u104 104)⟩,⟨(R (R Z541 u76 76) u107 107),(R Z1817 u107 107),(R (R Z4759 u76 76) u107 107),(R Z7774 u116 116)⟩,⟨(R u1 Z814 1),(R (R (R Z2318 u46 46) u61 61) u173 173),Z5288,(R u1 Z814 1)⟩,⟨Z1044,Z2826,(R Z5545 u106 106),Z1044⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1128 u94 94) u118 118),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z5796 u107 107) u112 112)⟩,⟨(R u71 Z322 71),(R u89 Z1484 89),Z3689,Z7059⟩,⟨Z653,Z1925,(R (R Z4819 u76 76) u112 112),Z653⟩,⟨Z914,Z2463,(R Z5385 u107 107),Z914⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1167 71),Z3322,Z6723⟩,⟨(R u7 Z343 7),(R u32 (R u28 Z1611 28) 32),(R Z3990 u76 76),(R Z7278 u104 104)⟩,⟨(R u7 Z713 7),(R u7 Z1995 7),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u7 Z713 7)⟩,⟨Z969,Z2619,Z5456,Z969⟩⟩,⟨⟨(R Z163 u36 36),(R u121 (R u89 Z1268 89) 121),Z3422,(R Z6869 u104 104)⟩,⟨Z440,Z1744,(R Z4655 u112 112),Z7597⟩,⟨(R u71 Z749 71),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z5093 u107 107),(R u71 Z749 71)⟩,⟨Z989,Z2719,Z5482,Z989⟩⟩,⟨⟨Z286,Z1361,Z3506,Z6909⟩,⟨Z551,(R u108 (R u100 Z1859 100) 108),(R Z4770 u76 76),(R Z7780 u116 116)⟩,⟨(R u65 Z843 65),(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z5304 u120 120),(R u65 Z843 65)⟩,⟨(R Z1070 u69 69),(R u63 Z2839 63),(R (R Z5714 u106 106) u120 120),(R Z1070 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1076,(R (R Z2873 u120 120) u127 127),(R Z5744 u120 120)⟩,⟨(R Z298 u69 69),(R u32 (R u28 Z1395 28) 32),Z3546,Z6937⟩,⟨(R u28 Z560 28),Z1898,(R Z4778 u76 76),(R (R Z7789 u104 104) u116 116)⟩,⟨Z864,(R u63 Z2404 63),(R Z5363 u106 106),Z864⟩⟩,⟨⟨(R u65 Z32 65),(R u7 Z1139 7),(R u63 (R u57 Z3029 57) 63),(R Z5807 u107 107)⟩,⟨(R u71 Z331 71),(R u63 (R u32 Z1557 32) 63),Z3756,(R Z7158 u104 104)⟩,⟨Z679,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z4852 u76 76) u112 112),Z679⟩,⟨Z940,(R u57 Z2518 57),(R Z5394 u120 120),Z940⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1175 71),Z3357,Z6749⟩,⟨(R u71 Z366 71),(R u1 Z1663 1),Z4235,Z7458⟩,⟨(R u7 Z722 7),(R u71 Z2019 71),(R (R Z4884 u76 76) u112 112),(R u7 Z722 7)⟩,⟨Z977,(R Z2635 u179 179),(R (R Z5464 u106 106) u107 107),Z977⟩⟩,⟨⟨(R u100 Z186 100),(R u121 (R u89 Z1277 89) 121),Z3443,Z6888⟩,⟨(R (R Z490 u76 76) u106 106),(R Z1787 u36 36),(R (R Z4744 u76 76) u112 112),Z7652⟩,⟨Z771,Z2206,(R Z5215 u112 112),Z771⟩,⟨Z1008,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z5491 u112 112) u120 120),Z1008⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z1088,(R Z2877 u127 127),(R Z5764 u106 106)⟩,⟨(R u7 Z314 7),(R u32 (R u28 Z1406 28) 32),Z3642,(R Z6980 u116 116)⟩,⟨Z625,Z1908,(R Z4799 u76 76),(R Z7796 u116 116)⟩,⟨Z891,(R u63 Z2413 63),(R (R Z5373 u106 106) u107 107),Z891⟩⟩,⟨⟨(R u1 Z36 1),(R u7 Z1146 7),(R u57 Z3034 57),(R (R Z5820 u112 112) u120 120)⟩,⟨(R u7 Z335 7),Z1591,Z3823,Z7206⟩,⟨(R (R Z701 u94 94) u110 110),(R u7 Z1981 7),(R (R Z4863 u76 76) u106 106),(R (R Z701 u94 94) u110 110)⟩,⟨Z947,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z5400 u112 112) u120 120),Z947⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1197 32),Z3375,Z6784⟩,⟨(R u1 Z389 1),(R u65 Z1698 65),Z4403,Z7513⟩,⟨(R u71 Z736 71),Z2044,(R (R Z4891 u76 76) u120 120),(R u71 Z736 71)⟩,⟨Z982,(R (R (R Z2663 u113 113) u116 116) u123 123),(R (R Z5470 u106 106) u120 120),Z982⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u89 Z1322 89),Z3488,Z6893⟩,⟨Z515,(R u100 Z1792 100),(R Z4752 u76 76),Z7769⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z2310,(R Z5277 u107 107),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z2767 u113 113) u118 118) u125 125),Z5536,(R (R Z1022 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1105,Z2897,(R Z5791 u107 107)⟩,⟨(R u71 Z319 71),(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157),Z3649,Z7006⟩,⟨(R Z650 u69 69),(R Z1921 u69 69),(R Z4808 u76 76),(R Z650 u69 69)⟩,⟨Z904,(R (R Z2449 u107 107) u112 112),(R Z5382 u107 107),Z904⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1161 71),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z5853⟩,⟨(R u7 Z340 7),(R (R Z1603 u96 96) u127 127),Z3866,(R Z7263 u116 116)⟩,⟨Z705,(R u7 Z1990 7),(R (R Z4870 u76 76) u107 107),Z705⟩,⟨Z966,(R (R (R Z2610 u113 113) u116 116) u122 122),Z5425,Z966⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1232 u96 96) u120 120),Z3386,Z6853⟩,⟨(R u65 Z424 65),(R Z1735 u36 36),(R (R Z4594 u107 107) u112 112),Z7536⟩,⟨(R u71 Z745 71),(R u57 Z2086 57),Z5073,(R u71 Z745 71)⟩,⟨Z986,(R (R Z2690 u36 36) u60 60),(R Z5477 u107 107),Z986⟩⟩,⟨⟨Z268,(R u28 Z1347 28),Z3501,Z6898⟩,⟨(R (R Z543 u76 76) u107 107),(R u108 (R u100 Z1846 100) 108),(R (R Z4761 u76 76) u112 112),Z7775⟩,⟨(R u1 Z817 1),(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z5292 u112 112),(R u1 Z817 1)⟩,⟨Z1046,(R u63 Z2827 63),(R (R Z5556 u107 107) u120 120),Z1046⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,(R u57 Z2939 57),(R (R Z5797 u107 107) u112 112)⟩,⟨(R u71 Z327 71),Z1487,Z3690,Z7073⟩,⟨Z654,Z1928,(R Z4821 u76 76),Z654⟩,⟨Z917,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z5386 u107 107),Z917⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1169 71),Z3326,Z6725⟩,⟨(R u7 Z344 7),(R u32 (R u28 Z1612 28) 32),(R (R Z4010 u76 76) u106 106),Z7298⟩,⟨(R u7 Z714 7),(R u7 Z1996 7),(R (R Z4876 u76 76) u112 112),(R u7 Z714 7)⟩,⟨Z970,Z2620,(R Z5457 u112 112),Z970⟩⟩,⟨⟨(R Z164 u36 36),(R u121 (R u89 Z1270 89) 121),Z3425,Z6884⟩,⟨Z453,(R u100 Z1750 100),Z4695,Z7602⟩,⟨(R u71 Z751 71),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z5095 u112 112),(R u71 Z751 71)⟩,⟨(R u28 Z990 28),Z2735,Z5484,(R u28 Z990 28)⟩⟩,⟨⟨Z287,(R u89 Z1378 89),Z3519,Z6911⟩,⟨(R u28 Z552 28),(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z4773 u76 76),Z7781⟩,⟨(R u89 (R u65 Z845 65) 89),(R (R (R Z2344 u105 105) u110 110) u125 125),Z5316,(R u89 (R u65 Z845 65) 89)⟩,⟨(R Z1072 u69 69),Z2848,(R Z5717 u107 107),(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1077,(R Z2874 u120 120),(R (R Z5753 u106 106) u107 107)⟩,⟨(R u7 Z305 7),(R u32 (R u28 Z1399 28) 32),Z3550,Z6943⟩,⟨(R u28 Z563 28),Z1902,(R (R Z4790 u76 76) u107 107),(R Z7790 u104 104)⟩,⟨Z882,(R u63 Z2407 63),Z5365,Z882⟩⟩,⟨⟨(R u65 Z33 65),(R u7 Z1141 7),(R u63 (R u57 Z3030 57) 63),(R (R Z5811 u107 107) u120 120)⟩,⟨(R u71 Z332 71),(R u63 (R u32 Z1560 32) 63),Z3795,Z7193⟩,⟨Z683,(R (R Z1972 u104 104) u110 110),(R Z4853 u76 76),Z683⟩,⟨Z941,Z2563,(R Z5397 u112 112),Z941⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1177,Z3359,Z6755⟩,⟨(R u71 Z368 71),(R u1 Z1672 1),(R Z4334 u107 107),(R Z7459 u116 116)⟩,⟨(R u7 Z723 7),(R u71 Z2021 71),(R (R Z4885 u76 76) u112 112),(R u7 Z723 7)⟩,⟨(R u28 Z978 28),Z2658,(R (R Z5466 u106 106) u112 112),(R u28 Z978 28)⟩⟩,⟨⟨(R Z188 u76 76),(R u121 (R u89 Z1279 89) 121),Z3445,Z6889⟩,⟨Z493,(R Z1788 u36 36),(R Z4745 u76 76),Z7657⟩,⟨(R u32 Z774 32),Z2207,Z5262,(R u32 Z774 32)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),Z5495,(R (R Z1018 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R (R (R Z1100 u30 30) u54 54) u150 150),Z2884,(R Z5774 u106 106)⟩,⟨(R u7 Z315 7),(R u32 (R u28 Z1411 28) 32),Z3644,Z6983⟩,⟨Z629,Z1914,(R (R Z4804 u76 76) u107 107),Z629⟩,⟨Z892,(R u63 Z2415 63),(R (R Z5375 u106 106) u112 112),Z892⟩⟩,⟨⟨(R u1 Z38 1),(R u7 Z1148 7),(R u63 Z3231 63),(R Z5839 u112 112)⟩,⟨(R u7 Z337 7),(R Z1600 u96 96),Z3824,Z7258⟩,⟨(R (R Z702 u94 94) u110 110),(R u7 Z1984 7),(R (R (R Z4865 u76 76) u106 106) u120 120),(R (R Z702 u94 94) u110 110)⟩,⟨Z950,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5412 u120 120),Z950⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1205,Z3382,Z6786⟩,⟨(R u1 Z398 1),(R (R Z1706 u105 105) u113 113),Z4535,(R Z7520 u116 116)⟩,⟨(R u71 Z739 71),(R Z2052 u36 36),Z4952,(R u71 Z739 71)⟩,⟨Z983,(R (R Z2664 u116 116) u123 123),(R Z5473 u107 107),Z983⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z1340 u92 92) u94 94) u122 122),Z3496,Z6894⟩,⟨Z518,(R u100 Z1794 100),(R Z4753 u76 76),(R Z7771 u104 104)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z2313,(R (R Z5278 u107 107) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1023,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z5542 u106 106) u107 107),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1124 u94 94) u118 118),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5792 u107 107)⟩,⟨(R u71 Z320 71),(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),Z3651,(R Z7007 u116 116)⟩,⟨(R Z651 u69 69),(R Z1923 u69 69),(R (R Z4810 u76 76) u120 120),(R Z651 u69 69)⟩,⟨Z905,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z5383 u107 107) u112 112),Z905⟩⟩,⟨⟨(R u65 Z62 65),(R u71 Z1163 71),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5857 u120 120)⟩,⟨(R u7 Z341 7),(R (R Z1604 u96 96) u127 127),Z3868,Z7266⟩,⟨(R u7 Z707 7),(R u7 Z1992 7),(R (R Z4871 u76 76) u107 107),(R u7 Z707 7)⟩,⟨Z967,Z2613,Z5426,Z967⟩⟩,⟨⟨Z141,(R (R Z1233 u96 96) u120 120),Z3388,Z6857⟩,⟨(R u89 (R u65 Z427 65) 89),(R u100 Z1739 100),(R Z4602 u107 107),(R Z7537 u116 116)⟩,⟨(R u71 Z746 71),(R u57 Z2089 57),(R Z5079 u107 107),(R u71 Z746 71)⟩,⟨(R u28 Z987 28),(R (R Z2691 u36 36) u60 60),(R (R Z5478 u107 107) u120 120),(R u28 Z987 28)⟩⟩,⟨⟨Z269,(R u28 Z1349 28),Z3503,(R Z6899 u116 116)⟩,⟨(R Z545 u107 107),(R u100 Z1848 100),(R Z4762 u76 76),(R Z7777 u104 104)⟩,⟨(R u1 Z823 1),(R (R (R Z2320 u46 46) u61 61) u173 173),Z5299,(R u1 Z823 1)⟩,⟨Z1049,(R u63 Z2830 63),(R Z5566 u112 112),Z1049⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1132 7),(R u57 Z2940 57),(R (R (R Z5799 u107 107) u112 112) u120 120)⟩,⟨(R u71 Z328 71),(R (R Z1497 u94 94) u125 125),Z3691,Z7098⟩,⟨Z657,Z1931,(R Z4822 u76 76),Z657⟩,⟨Z924,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R Z5387 u107 107) u120 120),Z924⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1171 71),Z3351,(R Z6726 u104 104)⟩,⟨(R u71 Z361 71),(R u32 Z1614 32),(R (R Z4014 u76 76) u107 107),Z7402⟩,⟨(R u7 Z716 7),(R u7 Z1997 7),(R Z4879 u76 76),(R u7 Z716 7)⟩,⟨Z973,Z2621,Z5458,Z973⟩⟩,⟨⟨(R Z165 u36 36),(R u121 (R u89 Z1271 89) 121),Z3427,Z6885⟩,⟨Z456,(R u100 Z1751 100),(R Z4699 u120 120),(R Z7603 u116 116)⟩,⟨Z754,(R (R (R Z2160 u44 44) u58 58) u170 170),Z5200,Z754⟩,⟨Z997,Z2738,(R Z5485 u120 120),Z997⟩⟩,⟨⟨Z293,(R u89 Z1381 89),Z3521,(R Z6912 u104 104)⟩,⟨(R u28 Z554 28),Z1871,(R (R Z4775 u76 76) u107 107),Z7784⟩,⟨(R u65 Z849 65),(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z5318 u107 107),(R u65 Z849 65)⟩,⟨(R Z1073 u69 69),Z2863,(R Z5719 u107 107),(R Z1073 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1079,(R (R Z2875 u120 120) u127 127),(R (R (R Z5754 u106 106) u107 107) u112 112)⟩,⟨(R u7 Z306 7),(R u32 (R u28 Z1400 28) 32),Z3613,Z6950⟩,⟨Z599,Z1903,(R (R Z4792 u76 76) u112 112),(R Z7794 u116 116)⟩,⟨Z886,Z2408,(R Z5366 u112 112),Z886⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1143 7),(R u63 (R u57 Z3031 57) 63),(R Z5817 u112 112)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u63 (R u32 Z1563 32) 63),Z3799,Z7199⟩,⟨Z689,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z4859 u76 76) u106 106) u107 107),Z689⟩,⟨Z942,Z2576,(R Z5398 u112 112),Z942⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1182,Z3372,Z6761⟩,⟨(R Z386 u104 104),(R u65 Z1689 65),(R Z4342 u112 112),Z7492⟩,⟨(R u7 Z725 7),(R u71 Z2022 71),(R (R (R Z4886 u76 76) u112 112) u120 120),(R u7 Z725 7)⟩,⟨(R u28 Z979 28),(R (R (R Z2660 u113 113) u116 116) u123 123),(R Z5467 u106 106),(R u28 Z979 28)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u121 (R u89 Z1280 89) 121),Z3446,Z6890⟩,⟨Z503,(R Z1790 u36 36),(R Z4747 u76 76),(R Z7658 u116 116)⟩,⟨(R u32 Z777 32),(R (R Z2212 u44 44) u171 171),(R (R Z5270 u106 106) u112 112),(R u32 Z777 32)⟩,⟨(R (R Z1020 u92 92) u116 116),Z2761,(R Z5496 u120 120),(R (R Z1020 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R (R Z1102 u30 30) u54 54) u150 150),Z2885,(R Z5775 u106 106)⟩,⟨(R u7 Z316 7),Z1447,Z3645,(R Z6990 u116 116)⟩,⟨Z635,(R Z1919 u69 69),(R Z4805 u76 76),Z635⟩,⟨Z901,Z2423,(R Z5377 u106 106),Z901⟩⟩,⟨⟨(R u1 Z39 1),(R u7 Z1149 7),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5843 u112 112)⟩,⟨(R u7 Z338 7),(R (R Z1601 u96 96) u127 127),Z3825,(R Z7260 u104 104)⟩,⟨(R (R Z703 u94 94) u110 110),(R u7 Z1986 7),(R (R Z4868 u76 76) u107 107),(R (R Z703 u94 94) u110 110)⟩,⟨Z952,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R Z5421 u106 106),Z952⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1209,Z3384,Z6790⟩,⟨(R u65 Z415 65),Z1712,(R (R Z4562 u106 106) u112 112),Z7531⟩,⟨(R u71 Z740 71),(R Z2053 u36 36),(R Z5036 u112 112),(R u71 Z740 71)⟩,⟨(R u28 Z984 28),Z2667,(R (R Z5474 u107 107) u112 112),(R u28 Z984 28)⟩⟩,⟨⟨Z247,Z1341,Z3498,Z6895⟩,⟨Z519,(R u100 Z1797 100),(R (R Z4758 u76 76) u106 106),Z7773⟩,⟨Z811,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5285 u112 112),Z811⟩,⟨Z1032,Z2825,(R Z5543 u106 106),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1127 u94 94) u118 118),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5793 u107 107) u120 120)⟩,⟨(R u71 Z321 71),(R (R (R Z1471 u30 30) u61 61) u157 157),Z3663,Z7038⟩,⟨Z652,Z1924,(R (R Z4817 u76 76) u107 107),Z652⟩,⟨Z911,(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z5384 u107 107),Z911⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1165 71),Z3318,Z6713⟩,⟨(R u7 Z342 7),(R Z1605 u127 127),(R Z3979 u76 76),(R Z7267 u104 104)⟩,⟨(R u7 Z710 7),(R u7 Z1993 7),(R (R Z4872 u76 76) u107 107),(R u7 Z710 7)⟩,⟨Z968,Z2616,(R Z5454 u106 106),Z968⟩⟩,⟨⟨Z162,(R u121 (R u89 Z1265 89) 121),Z3390,(R Z6858 u104 104)⟩,⟨(R u89 (R u65 Z430 65) 89),(R u100 Z1741 100),Z4631,Z7538⟩,⟨(R u71 Z748 71),(R u57 Z2095 57),(R Z5081 u112 112),(R u71 Z748 71)⟩,⟨(R u28 Z988 28),(R (R Z2692 u36 36) u60 60),(R Z5481 u112 112),(R u28 Z988 28)⟩⟩,⟨⟨Z270,Z1358,Z3505,Z6900⟩,⟨(R u28 Z549 28),(R u108 (R u100 Z1853 100) 108),(R Z4769 u76 76),Z7779⟩,⟨(R u65 Z840 65),Z2336,(R Z5300 u120 120),(R u65 Z840 65)⟩,⟨Z1058,Z2832,(R Z5574 u120 120),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1135 7),(R u57 Z2945 57),(R Z5802 u107 107)⟩,⟨(R u71 Z329 71),Z1553,Z3696,Z7119⟩,⟨Z663,Z1937,(R (R Z4823 u76 76) u120 120),Z663⟩,⟨Z935,(R u57 Z2509 57),(R Z5390 u112 112),Z935⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1172 71),Z3353,Z6731⟩,⟨(R u71 Z362 71),(R u32 (R u28 Z1623 28) 32),(R (R Z4022 u76 76) u112 112),Z7454⟩,⟨(R u7 Z719 7),(R u71 Z2016 71),(R (R Z4880 u76 76) u120 120),(R u7 Z719 7)⟩,⟨Z974,Z2623,Z5460,Z974⟩⟩,⟨⟨(R Z166 u36 36),(R u121 (R u89 Z1274 89) 121),Z3428,Z6886⟩,⟨Z483,(R u100 Z1754 100),(R Z4736 u76 76),Z7604⟩,⟨Z758,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z5208,Z758⟩,⟨Z999,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5488 u112 112),Z999⟩⟩,⟨⟨(R Z294 u69 69),Z1384,Z3524,Z6920⟩,⟨Z557,Z1879,(R Z4776 u76 76),(R Z7785 u116 116)⟩,⟨(R u89 (R u65 Z851 65) 89),Z2401,(R Z5320 u112 112),(R u89 (R u65 Z851 65) 89)⟩,⟨(R Z1074 u69 69),Z2864,Z5739,(R Z1074 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13841 ok13841)
