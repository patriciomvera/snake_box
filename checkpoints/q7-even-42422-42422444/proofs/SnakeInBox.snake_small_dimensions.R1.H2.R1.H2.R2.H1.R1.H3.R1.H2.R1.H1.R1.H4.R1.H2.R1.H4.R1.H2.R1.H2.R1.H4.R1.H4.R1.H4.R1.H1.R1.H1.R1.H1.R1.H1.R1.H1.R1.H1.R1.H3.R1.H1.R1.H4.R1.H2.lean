import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s33037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967089180) (lf 7969885249331675054128) (lf 90117)) (node (lf 3288670245) (lf 864785690750451752) (lf 3288670245) (lf 3288670245)) (node (lf 59928551710733) (lf 8412697194487219961932) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 6493929535256949604372) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046286980976582794) (lf 116557561364532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 16643981352) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 1117015860944126048) (lf 51133264076869) (lf 51133264076869)) (node (lf 958557) (lf 738672804677025814) (lf 958557) (lf 958557))) (node (node (lf 116558702747780) (lf 981896878281670732) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816351084699) (lf 13422362676) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489244874) (lf 1103509463061299236) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162407) (lf 891813891624452122) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 8412490002516081475612) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 119859250413626) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304280612) (lf 7674512144379207122956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473749) (lf 7969786163542802956324) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204363) (lf 1008892087766876188) (lf 999907981276201030) (lf 1204363)) (node (lf 837765199679471754) (lf 136347495333928) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 981901273039814740) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 8781343814799604269076) (lf 958547) (lf 958547))) (node (node (lf 1302663) (lf 864793392365174842) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 7527136367765052981292) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 134702523580428) (lf 52232641372183) (lf 52232641372183)) (node (lf 15973728446) (lf 7674584207470803320854) (lf 15973728446) (lf 15973728446))) (node (node (lf 50029859676187) (lf 1117009265149542484) (lf 50029859676187) (lf 50029859676187)) (node (lf 11732417495893935505438) (lf 125351037157428) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034775) (lf 1103490772168654896) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260721) (lf 101166210138144) (lf 3260721) (lf 3260721))) (node (node (lf 3422855203) (lf 837755298369716252) (lf 3422855203) (lf 3422855203)) (node (lf 927851487757353094) (lf 954868679890862144) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029808136231) (lf 7674539165976971395084) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 828759099599880230) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 327691) (lf 1044943972181000260) (lf 11074183301)) (node (lf 130304007577771) (lf 954875276826345512) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 9150611997831264501844) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1116994971229945914) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 954857686116761644) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 1103509461987557396) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 891795194289618966) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263818) (lf 15033171979) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 16643981364) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 134703462531140) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211583) (lf 118759604551712) (lf 3211583) (lf 3211583))) (node (node (lf 55528357404707) (lf 8043699236229295472668) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047094345) (lf 112163608428616) (lf 7047094345) (lf 7047094345)) (node (lf 1071984270166769830) (lf 7969732107153134878732) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3285391) (lf 972868784883269670) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1663115) (lf 1008900883859898412) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 125351037157416) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 15301640278) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583272) (lf 891813891221798932) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013756563) (lf 918844284475113544) (lf 12013756563) (lf 12013756563)) (node (lf 101167016493206) (lf 1116987273641803820) (lf 101167016493206) (lf 101167016493206)) (node (lf 136354476007636) (lf 16443179040) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326223) (lf 84666959003674) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 85767678656540) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151792) (lf 954865381355978810) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181475939) (lf 1103509466550960216) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 828753601907441700) (lf 3211591) (lf 3211591))) (node (node (lf 125355869642884) (lf 85769021210652) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 126457259802696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 8560081960708442816524) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 7674755355251759988778) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 837755301926486044) (lf 8560262124484747264048) (lf 286731)) (node (lf 1400875) (lf 1008900880973791272) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8486511192379956658252) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 7674521155976508391444) (lf 15906676941) (lf 15906676941))) (node (node (lf 647185) (lf 119852807651339) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 954857684640104492) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 136354743648356) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105581) (lf 855766396733489174) (lf 2105581) (lf 2105581))) (node (node (lf 10671546515) (lf 13691347020) (lf 10671546515) (lf 10671546515)) (node (lf 846779546229620890) (lf 981896874993221684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 134701315031078) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 936833390257668122) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 837755296490618908) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 1026922976736215098) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681061) (lf 8781316788803793485836) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490135) (lf 936849888569327652) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 1116978478555529244) (lf 1044946176573243466) (lf 1597587)) (node (lf 24741897609229) (lf 102261695397928) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 116555346788436) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 792714901499150356) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 954865384644313146) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 9150449846254446313516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 1103512759985618956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018081) (lf 747680006079299606) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897477251082) (lf 125353654517846) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575611) (lf 1008926169741606964) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393756454942) (lf 1103512762401538096) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391797) (lf 999890383049900064) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 837755299711893532) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 12885606464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 738667307118886924) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391845) (lf 855785095410728998) (lf 3391845) (lf 3391845)))) (node (node (node (lf 598021) (lf 94567328546860) (lf 999913472794427460) (lf 598021)) (node (lf 103915728511141) (lf 112157300195368) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395977) (lf 1008926169741606998) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 828753600833699860) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 954868683447631936) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461588500) (lf 11543429164) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5973385289) (lf 1103472078725873686) (lf 5973385289) (lf 5973385289)) (node (lf 3326217) (lf 1044917583901917206) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 15435874315) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 864793388808405050) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 134705073340484) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 118753161936928) (lf 3350935) (lf 3350935))) (node (node (lf 55528894308389) (lf 112160655638556) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906183) (lf 8412670170690432434248) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731273498665) (lf 8560036924712169029644) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359091) (lf 8560226090190170095654) (lf 3359091) (lf 3359091)))) (node (node (node (lf 81000833945388945089052676) (lf 11543863340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 136347495612456) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229187940496) (lf 868438) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185273) (lf 7674701299961603538964) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29139004465171) (lf 981894675969933323) (lf 29139004465171) (lf 29139004465171)) (node (lf 16644571321) (lf 102260353220660) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 134705744511008) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 6493992588950267789338) (lf 3162395) (lf 3162395))) (node (node (lf 846763051944411276) (lf 1035913683047612444) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 954865382698156090) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 8781397866791225835556) (lf 3162443) (lf 3162443))) (node (node (lf 1324114368627277863) (lf 8486484144393913319452) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 120410416439491) (lf 8265096220299510841420) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080093896) (lf 936849886958714892) (lf 136355080093896) (lf 136355080093896)) (node (lf 3416479) (lf 8560262121186212380714) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9518817198302440800260) (lf 918820090991050763) (lf 111063023042628) (lf 9518817198302440800260)) (node (lf 90068884478223274941366282) (lf 105557411659816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332400842) (lf 8486529206778466173004) (lf 129756332400842) (lf 129756332400842)) (node (lf 1957999) (lf 693635708623208468) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 9329000500) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 11543150636) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098997070630109332) (lf 1103463281961631756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1941693) (lf 972859988789952534) (lf 1941693) (lf 1941693))) (node (node (lf 270359) (lf 981901273039798283) (lf 270359) (lf 270359)) (node (lf 12685107357) (lf 13690830900) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1103503965637296166) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 747687700647411744) (lf 3260715) (lf 3260715))) (node (node (lf 6509830173) (lf 981870486713958428) (lf 6509830173) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 1116994970223198266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867797004452) (lf 6493929530858903093260) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473755) (lf 936838887815807012) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106501) (lf 109960223064104) (lf 1044953873154637912) (lf 106501)) (node (lf 59926403915789) (lf 981890277923356712) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 981901274113589332) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 909808493555613716) (lf 811091) (lf 811091))) (node (node (lf 139277) (lf 102263910219834) (lf 139277) (lf 139277)) (node (lf 3959857203) (lf 7822338316140471222316) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 134700106776596) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 792716002353086486) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 136348502523990) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575583) (lf 1026943867054456884) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 134704134553680) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 909820588183601184) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 864776897476165660) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 125357211287616) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 891789696731185164) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539301) (lf 936849888703545382) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138699) (lf 900814492534374444) (lf 7969930297422576746566) (lf 1138699)) (node (lf 103915460010125) (lf 981901273039798312) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 14630469718) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 6494019607249497178132) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 981890277923356683) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 8412724198492798189612) (lf 12819308711) (lf 12819308711)) (node (lf 8120967257) (lf 1103490770423824406) (lf 8120967257) (lf 8120967257)) (node (lf 3260685) (lf 8560181045397803286550) (lf 3260685) (lf 3260685))) (node (node (lf 10477894764999764770828) (lf 16643981323) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691421881) (lf 109963645616186) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441489) (lf 1103500669249847366) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506497) (lf 972886377069330464) (lf 3506497) (lf 3506497))) (node (node (lf 88255274378863047984037892) (lf 8265096193911231774748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557309112518) (lf 13422477384) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500738601) (lf 7453250294686092181516) (lf 66527500738601) (lf 66527500738601)) (node (lf 3252619) (lf 7969786166841337839658) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552868493) (lf 102263909990452) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 1026943867054456872) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1026940568922259546) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410180968632) (lf 7969885233938512265236) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5704687637) (lf 13422878792) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751532957909034) (lf 102261695397940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 1103478676735262756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326235) (lf 828755800259641370) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 6862963500321660567580) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 1008908577555529786) (lf 6644359235) (lf 6644359235)) (node (lf 1035953273856082082) (lf 6124985642184786214924) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 7453250307880231714852) (lf 3342667) (lf 3342667))) (node (node (lf 15503581351) (lf 8412724189696705167388) (lf 15503581351) (lf 15503581351)) (node (lf 981896882577490058) (lf 9150539935839179931724) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176133265261609034) (lf 7969903243938975268876) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539325) (lf 936849889374634032) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 85767678558219) (lf 127555697705028) (lf 1335429)) (node (lf 6862972516324592599178) (lf 5771788328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756332400780) (lf 126457528238156) (lf 129756332400780) (lf 129756332400780)) (node (lf 16040911055) (lf 693635711039127572) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 136348502523956) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 8043618180232095678508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1103473177566429196) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181819102) (lf 6125057705276382412822) (lf 17181819102) (lf 17181819102))) (node (node (lf 729109) (lf 116555346771979) (lf 729109) (lf 729109)) (node (lf 864795044787617948) (lf 116555346772020) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241820749) (lf 1103509463463952426) (lf 6241820749) (lf 6241820749)) (node (lf 3440941) (lf 936838887815544864) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293649) (lf 10469408796) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106405347394) (lf 109964048269376) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 61029942616135) (lf 6272586616372495335436) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 8560262117887677497380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 119852807553035) (lf 7969885257028256448574) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 1116998268757737512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 8486511196778003169364) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 1044916484389994516) (lf 2007267) (lf 2007267))) (node (node (lf 270353) (lf 102261695397899) (lf 270353) (lf 270353)) (node (lf 1466531) (lf 918828889097732140) (lf 1466531) (lf 1466531)) (node (lf 6510288983) (lf 1103478675661520916) (lf 6510288983) (lf 6510288983)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 14630469643) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 1117018059967332404) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926708908190) (lf 134702925643838) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473723) (lf 1044931877552914464) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 8265042150715703230492) (lf 15235113123) (lf 15235113123)) (node (lf 5436416069) (lf 7822338331533634011208) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 6125057699778824273932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 1071957877524906022) (lf 3359083) (lf 3359083)))) (node (node (node (lf 614411) (lf 954857688331354156) (lf 8560289158177139441734) (lf 614411)) (node (lf 8707655931444491223180) (lf 14227767336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 15033172054) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798679) (lf 7969759133148945661972) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 12886007872) (lf 14161191059) (lf 14161191059)) (node (lf 12819259543) (lf 125355869110316) (lf 12819259543) (lf 12819259543)) (node (lf 136903762026697) (lf 1103509462390210586) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 8560262110191096102934) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875768844) (lf 837755296490520604) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197695665) (lf 8265060181606887161914) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668560) (lf 1103509465611436106) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195205) (lf 1044949469739221024) (lf 3195205) (lf 3195205))) (node (node (lf 125355869642914) (lf 9150539909450900865052) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 123158724870216) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 8560054939110678544396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3449251) (lf 972878685991010346) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552966797) (lf 109960223064116) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 1117018059967332392) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 136354072559706) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 8560226080294565445652) (lf 1007707) (lf 1007707))) (node (node (lf 85771907383428) (lf 954875276826345483) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559979) (lf 12885426228) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 134701180813348) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 7674611231267590848538) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 7822194192156302082076) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 12482953274) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 7010429357724455305228) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342673) (lf 7010555471708161441828) (lf 3342673) (lf 3342673))) (node (node (lf 57727112241189) (lf 126454307012636) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 1035940071327055948) (lf 59928820162635) (lf 59928820162635)) (node (lf 109412288176132714901618730) (lf 675621310113693716) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 136348502523915) (lf 891809487940780080) (lf 136348502523915) (lf 136348502523915)))))) (node (node (node (node (node (lf 155653) (lf 85765396856843) (lf 8191246178216592326704) (lf 155653)) (node (lf 57727649128485) (lf 900814488306286632) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132727140421) (lf 981896876067078220) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 828744804740546580) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980775231620) (lf 9060401204) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 864785690750517292) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 136354475212896) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 747680004065984534) (lf 893021) (lf 893021))) (node (node (lf 1237015) (lf 1008918476045942860) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 1117002666804314164) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122060489244826) (lf 1103512761596231716) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211559) (lf 936849887898239002) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 8486276978811053899804) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 9150566947541339553850) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 7969660049559096819724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490133) (lf 8560081973902582349860) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 1026906486007955484) (lf 1044943977549987910) (lf 1335435)) (node (lf 1417261) (lf 900822184887795752) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1008922871206690900) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 738671705165398036) (lf 1007735) (lf 1007735))) (node (node (lf 1433735) (lf 900822189115768890) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 8265006130714777223212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907479) (lf 1103486371706159116) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105593) (lf 7969732112650693017622) (lf 2105593) (lf 2105593))) (node (node (lf 50031738724379) (lf 123154362794070) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 126450683002932) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001999) (lf 1103496269726875696) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 891803990382395424) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 8043618171436002656284) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 8265096213702441074752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 7969687071156861091852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 7674638259462424887334) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 1138728) (lf 936859778536783940) (lf 1237127)) (node (lf 95119232770189) (lf 112155958018088) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 126458065109076) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 828752501322055700) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 900825487650652224) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 116559775957036) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769429) (lf 82471224082454) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 936831191234412566) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 15301927012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 7379562422871689527354) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517712) (lf 134703730999364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244351) (lf 127555697704992) (lf 3244351) (lf 3244351))) (node (node (lf 29140078370853) (lf 8265060165114212745244) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159881) (lf 9150503904843137646664) (lf 7047159881) (lf 7047159881)) (node (lf 1071983720075411622) (lf 8560027917512914272268) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309935) (lf 7969885243834116915238) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155085) (lf 94567328989228) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 126450683002920) (lf 3288719403) (lf 3288719403)) (node (lf 941365585509941392) (lf 1117018059967332438) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583256) (lf 936849887495585812) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161240211) (lf 954873077803057163) (lf 14161240211) (lf 14161240211)) (node (lf 104465954029718) (lf 136350985551916) (lf 104465954029718) (lf 104465954029718)) (node (lf 136354006204616) (lf 12349038624) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424537) (lf 891797393312579610) (lf 3424537) (lf 3424537))) (node (node (lf 86321998758028) (lf 981870486713860124) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620231119024) (lf 8043735281518988918842) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806339) (lf 1103512765085892696) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 7674593222366639472676) (lf 3227975) (lf 3227975))) (node (node (lf 1324083581899038754) (lf 10469687324) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 113813212455107) (lf 13422641224) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117020816129425608) (lf 101164465553420) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3219847) (lf 7969903260431649685546) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 864776894657298443) (lf 936853188446388286) (lf 548875)) (node (lf 58826892337187) (lf 94565113888808) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 1008918473831350348) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 7969669061156398088212) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 119856096297012) (lf 385035) (lf 385035)) (node (lf 8781505959783715651750) (lf 94563771777068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 15435907174) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105533) (lf 82467935748118) (lf 2105533) (lf 2105533))) (node (node (lf 86871553228934) (lf 1117004866834595916) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 1008918473160097844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321755) (lf 1103490771497566246) (lf 6510321755) (lf 6510321755)) (node (lf 3326247) (lf 1044919782925172762) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 918820090991247388) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 125356808634426) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 675616912067182604) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359067) (lf 972878685588357156) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 972891881070067792) (lf 1597603)) (node (lf 26941055082509) (lf 12482723880) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 14227783764) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 101165002129428) (lf 1007715) (lf 1007715))) (node (node (lf 1695919) (lf 954865381221548043) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 900814489246040108) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777753) (lf 1103464382010146836) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 7305658333195195957270) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 1106006) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 119853881704500) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 16443179076) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 1044926379994693664) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 102265050841116) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 119859653066816) (lf 1646665) (lf 1646665)) (node (lf 128108608643239) (lf 765688905285763084) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424613) (lf 101166210383910) (lf 3424613) (lf 3424613)))) (node (node (node (lf 335889) (lf 837764092583575563) (lf 1044949469739221060) (lf 335889)) (node (lf 97318390243469) (lf 13690830888) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 1026940568519524438) (lf 53331750395921) (lf 53331750395921)) (node (lf 958549) (lf 7674593213570546450452) (lf 958549) (lf 958549))) (node (node (lf 114361021636748) (lf 105562176667712) (lf 114361021636748) (lf 114361021636748)) (node (lf 12819308723) (lf 1116987273641639980) (lf 12819308723) (lf 12819308723)) (node (lf 8120901717) (lf 1103478675795738646) (lf 8120901717) (lf 8120901717)) (node (lf 3178765) (lf 7674737329858134196246) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 868363) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 864793390150582330) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738332016672) (lf 134705744511044) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375425) (lf 122052099473440) (lf 3375425) (lf 3375425))) (node (node (lf 55528894341157) (lf 9150503880653881835548) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107668971721) (lf 116561655005256) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500755017) (lf 828755799320117260) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391859) (lf 8560262118987189125158) (lf 3391859) (lf 3391859)))) (node (node (node (lf 81000834017446539126980612) (lf 1116987274648551468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1008926169741606952) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 16643981398) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 936830091722784788) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3557007381) (lf 1008916276754251848) (lf 3557007381) (lf 3557007381)) (node (lf 1531963) (lf 981886979388424244) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 127551604064288) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 738675005847797786) (lf 3195163) (lf 3195163))) (node (node (lf 103364630315148) (lf 85769020833820) (lf 103364630315148) (lf 103364630315148)) (node (lf 5033730115) (lf 116560715481146) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 6494019616045590200356) (lf 3195211) (lf 3195211))) (node (node (lf 1324114368627269666) (lf 981870487788011548) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 8043708269824413548682) (lf 8486457149184428113996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080077512) (lf 1044936278015803404) (lf 136355080077512) (lf 136355080077512)) (node (lf 3441021) (lf 101166881472560) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 114361557975108) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 109955995041832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260748) (lf 1026932872340865100) (lf 114362968260748) (lf 114362968260748)) (node (lf 61030076833871) (lf 6051225691885624573972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 1105972) (lf 1187975) (lf 1187975)) (node (lf 35737416605713) (lf 1116987273641361452) (lf 35737416605713) (lf 35737416605713)) (node (lf 134154714497172) (lf 666609718919331852) (lf 134154714497172) (lf 134154714497172)) (node (lf 140753864851644) (lf 999881586956828694) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 729111) (lf 1008922873824018516) (lf 729111) (lf 729111)) (node (lf 12953559213) (lf 116554004594740) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1103509463195516966) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 792723697592205344) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777233) (lf 1008892084880834588) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687899719) (lf 136351925076026) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260004) (lf 675616914483101708) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490139) (lf 1044925280483311652) (lf 3490139) (lf 3490139)))) (node (node (node (lf 303109) (lf 116557292929064) (lf 1071984267011932264) (lf 303109)) (node (lf 11068262641749675245580) (lf 1008911876090232872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448519) (lf 119860995244116) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 936830091722489876) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 981886979388424203) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 8043699245025388494892) (lf 3557187603) (lf 3557187603)) (node (lf 5973401685) (lf 81372115107860) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 7674638250666331865110) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 1008926169741606923) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581247) (lf 15033172020) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 134704671424600) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 891809487940616224) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 105563585773596) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 126456722931776) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526599) (lf 909804095509102604) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 972878685722574886) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106507) (lf 918828887084204043) (lf 8191291226307494019142) (lf 106507)) (node (lf 130303739076749) (lf 1008922871206674472) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858317001) (lf 1117012562409111638) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 828755799856988180) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 981890281211904064) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 123156845821996) (lf 12819308695) (lf 12819308695)) (node (lf 8120901705) (lf 1103496267982045206) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 7969930271034297679894) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875818004) (lf 16644137080) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389105) (lf 9150485882748046737466) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564909264) (lf 972886379418288198) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522881) (lf 999907975236206624) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 127557845983430) (lf 1117002666804428872) (lf 127557845983430) (lf 127557845983430)) (node (lf 57731139051561) (lf 7674611223571009454092) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375481) (lf 8560081977201117233194) (lf 3375481) (lf 3375481)))) (node (node (node (lf 95118293049477) (lf 105562176487476) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 15033172008) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 125358956118106) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410180837560) (lf 8560181044298291658772) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46732801187861) (lf 13422362635) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 12482723892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 792723702625468452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 7010528444612839030810) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 7084324429206577840156) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1026922976333447226) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 7969759141945038684196) (lf 3178833) (lf 3178833))) (node (node (lf 1035923583015338118) (lf 1008892085552283676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 981896874993303628) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176133265261609002) (lf 8781559983183671934988) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3383707) (lf 972878686393663536) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 85771235803164) (lf 909835988728627270) (lf 1597573)) (node (lf 783720904639398026) (lf 119852807651368) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 13691076684) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7305604288900155785236) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302667) (lf 136348770959412) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 837764095804915756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 1103475376589717516) (lf 52232641470535) (lf 52232641470535)) (node (lf 17181819070) (lf 6272631657866327261206) (lf 17181819070) (lf 17181819070))) (node (node (lf 729121) (lf 14227767307) (lf 729121) (lf 729121)) (node (lf 1564735) (lf 14227767348) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 134702523875376) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 972867685371379744) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919820304) (lf 1116978477548339228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007083520195) (lf 7822338327135587500096) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616103) (lf 693631312992616460) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375457) (lf 8781695104366632828964) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 123154362794024) (lf 8560262132181328658494) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 1026930672914726952) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1071938082556870676) (lf 2007251) (lf 2007251))) (node (node (lf 401425) (lf 102263910383674) (lf 401425) (lf 401425)) (node (lf 1466515) (lf 112161729380396) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 134702523645972) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 14630871130) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 15435874356) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 1103490773108179006) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 12348588064) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 109961632350236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 918844280918343752) (lf 5973286981) (lf 5973286981)) (node (lf 1071984270166999238) (lf 6493992581253686394892) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3391851) (lf 8560145025396877279270) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155211) (lf 94563771711499) (lf 8560226109981379395658) (lf 1155211)) (node (lf 8707709976289488486540) (lf 1117009263874179112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724066449) (lf 1117015860944044118) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 7674638249566820237332) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 12885426187) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 9150611975841031946284) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930377) (lf 134701180551200) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 738675003700281370) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 864776894657396764) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 8412634134196832010298) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589619408) (lf 972891876976427088) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227973) (lf 999917870841004064) (lf 3227973) (lf 3227973))) (node (node (lf 1026915284114751620) (lf 981870486714236956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 9150593976835685220424) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 828759097855049740) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473785) (lf 1044936280029069354) (lf 3473785) (lf 3473785)))) (node (node (node (lf 6346382602072256233604) (lf 109960491499572) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 15435874344) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 125359358771296) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 8560262109091584475156) (lf 1007675) (lf 1007675))) (node (node (lf 116558702747794) (lf 112155958018059) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911276715) (lf 918844280247222324) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 1103490771363348516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 7969759136447480545306) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 774704903586414620) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 8265123232001670463546) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 666609715228344332) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 7305703376888051138596) (lf 3375445) (lf 3375445))) (node (node (lf 3288670247) (lf 10469851164) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 112157300277324) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 6051207677487115059220) (lf 1941613) (lf 1941613)) (node (lf 774704906874748956) (lf 936845484885573680) (lf 774704906874748956) (lf 774704906874748956)))))) (node (node (node (node (node (lf 286725) (lf 85771235524636) (lf 7969930285327948841008) (lf 286725)) (node (lf 7046766629) (lf 954857684640038952) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 119860458373196) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 675621312529612820) (lf 7315693613) (lf 7315693613))) (node (node (lf 139275) (lf 5771788299) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 900814488306352172) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 126459138850916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711434936395595868) (lf 792716001010778134) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5838659603) (lf 112157300195339) (lf 5838659603) (lf 5838659603)) (node (lf 855787295844221082) (lf 954875276826345524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060489179290) (lf 1103478676869480486) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227943) (lf 972878684917268506) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 774704904928591900) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 1008908578226700346) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 8191020978444014092300) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3539285) (lf 101166076166180) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 10469212171) (lf 936859785516154954) (lf 1597579)) (node (lf 26941055131685) (lf 102260353220648) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1026937269984608340) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 747678904554356756) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 900822189384204346) (lf 1695879) (lf 1695879)) (node (lf 105564995961004) (lf 8412580083304722071596) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426780905495) (lf 1103490769752735756) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105569) (lf 6494001593950499291158) (lf 2105569) (lf 2105569))) (node (node (lf 85231410240267290920763402) (lf 123154631229526) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1432179870104141854) (lf 704564) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 53332690001951) (lf 1103500667773452336) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326257) (lf 936839987327189024) (lf 3326257) (lf 3326257))) (node (node (lf 3422871587) (lf 8264979100320919928860) (lf 3422871587) (lf 3422871587)) (node (lf 1035937878814244998) (lf 116561118134336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214755541699262988326) (lf 8559982881516640485388) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539297) (lf 7969786164642314584102) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1368199) (lf 94567060111404) (lf 1044946171204288580) (lf 1368199)) (node (lf 130303739125925) (lf 981896874993221672) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 14227947604) (lf 1712209) (lf 1712209)) (node (lf 134155586912434) (lf 7969732111551181389844) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 11879456909) (lf 954868683179196480) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 9150539918246993887276) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510288981) (lf 134700240994326) (lf 6510288981) (lf 6510288981)) (node (lf 3227913) (lf 972859988790247446) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539877081226) (lf 15301640203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564831) (lf 7527136375461634375738) (lf 1564831) (lf 1564831)) (node (lf 106389051217826615441096736) (lf 134704133701700) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3277119) (lf 108856349327392) (lf 3277119) (lf 3277119))) (node (node (lf 55528357437477) (lf 8412634117704157593628) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013063) (lf 954873077937373256) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908841) (lf 828753600296828940) (lf 1908841) (lf 1908841)) (node (lf 3342703) (lf 8191246172719034187814) (lf 3342703) (lf 3342703)))) (node (node (node (lf 42334217805837) (lf 11543830572) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 7114244136) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 126450951569494) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988130267224) (lf 972878684514615316) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1220629) (lf 109960223178824) (lf 1220629) (lf 1220629)) (node (lf 104465551376534) (lf 918836583665713204) (lf 104465551376534) (lf 104465551376534)) (node (lf 136354476007624) (lf 134703462531104) (lf 136354476007624) (lf 136354476007624)) (node (lf 3490073) (lf 936833390257373210) (lf 3490073) (lf 3490073))) (node (node (lf 103364630364308) (lf 1008892084880736284) (lf 103364630364308) (lf 103364630364308)) (node (lf 1153027620096901296) (lf 8265096210403906191418) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181492323) (lf 1103509466953613406) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 7969741127546529169444) (lf 3293511) (lf 3293511))) (node (node (lf 10847144907794660253730) (lf 8265123215508996046876) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 120410416455883) (lf 136352864600136) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080093924) (lf 891813890684928012) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375485) (lf 8560199070791429079082) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 864776899690758172) (lf 1044939579503476798) (lf 286739)) (node (lf 58827831877675) (lf 11543085096) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 123158993305676) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 8191029990041315360788) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 123154362794036) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1008900880973856812) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 136354877866086) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 891795194289324054) (lf 2007277) (lf 2007277))) (node (node (lf 2214780949) (lf 1117004867103031372) (lf 2214780949) (lf 2214780949)) (node (lf 12953559227) (lf 1026932871938015284) (lf 12953559227) (lf 12953559227)) (node (lf 6241869909) (lf 1103496269055787046) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 8560226083593100328986) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 954848888547082268) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 9150611983537613340730) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008067021611234) (lf 6051207673089068548108) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3391835) (lf 1044936279626416164) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 9060122664) (lf 999913478834339920) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 1116994970222805032) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 1117009263874195540) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 81368424120340) (lf 1007699) (lf 1007699))) (node (node (lf 7600842271574581133446) (lf 954865384912748602) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 109962706092076) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348821) (lf 1103466581033435156) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 7969741119849947774998) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 704523) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 14630469684) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 134703463465030) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 101166478606368) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 7527136358968959959068) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1008911876761583680) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 792710503452639244) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457381) (lf 891813892429758502) (lf 3457381) (lf 3457381)))) (node (node (node (lf 598057) (lf 837764098019508268) (lf 1044953867785797700) (lf 598057)) (node (lf 130304007577765) (lf 1117004865827602472) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 1035947767908483158) (lf 53331750363153) (lf 53331750363153)) (node (lf 958517) (lf 7969741118750436147220) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 105562445103168) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 8265123224305089069100) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769417) (lf 134702523662358) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 7969885235038023893014) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1138794) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 105565599039546) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944727638820388896) (lf 134706147213380) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408193) (lf 127550328700960) (lf 3408193) (lf 3408193))) (node (node (lf 55528357404677) (lf 954848888681562140) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044953874766045382) (lf 9150539933640156676168) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500754985) (lf 765688907030675468) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506547) (lf 8781695105466144456742) (lf 3506547) (lf 3506547)))) (node (node (node (lf 95118293082253) (lf 102263641554996) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 119853881704488) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1008926170412744794) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 1044916484390289428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5704491029) (lf 1026930675263766600) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 1008908577555300404) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1103473179177041956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 10469310492) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 666609712812425228) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 828755800930730020) (lf 3244363) (lf 3244363))) (node (node (lf 11745419427) (lf 119857237147676) (lf 11745419427) (lf 11745419427)) (node (lf 927853687049044106) (lf 954875278302806092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930564976683) (lf 7453340366678639755276) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473789) (lf 891813893100847152) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 954848888546885643) (lf 118759604551748) (lf 1138821)) (node (lf 102816082665643) (lf 112155286732840) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027697804) (lf 125358016593996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1648378493627318318) (lf 6125012668180596998164) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1302673) (lf 425995) (lf 1302673) (lf 1302673)) (node (lf 35737416572945) (lf 7084387488397454164012) (lf 35737416572945) (lf 35737416572945)) (node (lf 134154915848340) (lf 1103464381473275916) (lf 134154915848340) (lf 134154915848340)) (node (lf 17248936159) (lf 1044917583901622294) (lf 17248936159) (lf 17248936159))) (node (node (lf 270357) (lf 1008922874092453972) (lf 270357) (lf 270357)) (node (lf 12953559197) (lf 1008922871206674484) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 1103512761730449446) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 101166075904032) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293661) (lf 1026906483658752028) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687883331) (lf 7822320312737077985344) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008067021611172) (lf 7969669056758351577100) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3539291) (lf 7969930278730879074340) (lf 3539291) (lf 3539291)))) (node (node (node (lf 565253) (lf 116553870016523) (lf 891817184522174526) (lf 565253)) (node (lf 11068532859376786292772) (lf 1026926274868150312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 972858889278324756) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1008908580441292858) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 8265060173910305767468) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348809) (lf 1103472078591655956) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 7969786155846221561878) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 1008926172627337306) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 1117015860944044084) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 118759604838488) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 936845484885409824) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 7527172387765978988572) (lf 15235080355) (lf 15235080355)) (node (lf 5973286983) (lf 12885770304) (lf 5973286983) (lf 5973286983)) (node (lf 131407143526567) (lf 936825693675978764) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309929) (lf 999900283486847014) (lf 3309929) (lf 3309929)))) (node (node (node (lf 221195) (lf 918828891312324652) (lf 8560226107782356140102) (lf 221195)) (node (lf 6936768500368374268044) (lf 1026937269984591912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 1035951066443415638) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 7453250299084138692628) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1008911878707740736) (lf 10403094675) (lf 10403094675)) (node (lf 12416508055) (lf 9150593961442522431532) (lf 12416508055) (lf 12416508055)) (node (lf 123709622493385) (lf 1103500666028621846) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326221) (lf 8560226081394077073430) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875817996) (lf 774704900767809564) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197744825) (lf 918836584336949306) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709958062288) (lf 1103509465343000646) (lf 123709958062288) (lf 123709958062288)) (node (lf 3547567) (lf 1044943972181000224) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 954848890023739420) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874766045382) (lf 981894677043822664) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500509225) (lf 7969759128750899150860) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408249) (lf 101166478819370) (lf 3408249) (lf 3408249)))) (node (node (node (lf 112710479093893) (lf 105557411659787) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 1117015860944044072) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 126458467762266) (lf 14295916739) (lf 14295916739)) (node (lf 1121530463204868280) (lf 7674755343157132083220) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 117108525670547) (lf 13422911560) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957843482) (lf 1116994970222805044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 134702523777060) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391773) (lf 765696603612069914) (lf 3391773) (lf 3391773))) (node (node (lf 6375612447) (lf 7379472334386467536924) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1035930175722405946) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264549) (lf 6493920523659648335884) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211601) (lf 8560054952304818077732) (lf 3211601) (lf 3211601))) (node (node (lf 26940786663461) (lf 123155772080156) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1008918473160179788) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 8560262104693537964044) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 9060122635) (lf 1044936280431722544) (lf 9060122635) (lf 9060122635))))) (node (node (node (node (lf 1204359) (lf 981870486713761803) (lf 936857586492899398) (lf 1204359)) (node (lf 837765199746654346) (lf 123151745187880) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 1117004865827848268) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 7674539170375017906196) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 864793392096739386) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681310224) (lf 102266124582956) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 47834326425623) (lf 1103478675124649996) (lf 47834326425623) (lf 47834326425623)) (node (lf 17181687998) (lf 6493992586751244533782) (lf 17181687998) (lf 17181687998))) (node (node (lf 1261056276323024916) (lf 14228217940) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356244527) (lf 1117009263874179124) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241755165) (lf 1103486374122078256) (lf 6241755165) (lf 6241755165)) (node (lf 3178801) (lf 1044925280483049504) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 7527109337371195686940) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 918839884214009920) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 7305604284502109274124) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 828755801064947750) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 126452897726504) (lf 936857579513495620) (lf 10000375941)) (node (lf 97318390292645) (lf 13422362664) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 6125057704176870785044) (lf 2007219) (lf 2007219))) (node (node (lf 663569) (lf 12482723851) (lf 663569) (lf 663569)) (node (lf 12550824099) (lf 8043735273822407524396) (lf 12550824099) (lf 12550824099)) (node (lf 5973401673) (lf 1103500665894404116) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 972878684648833046) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 1026943869403299936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564859) (lf 868404) (lf 1564859) (lf 1564859)) (node (lf 53332690051105) (lf 1103496270666399806) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522875) (lf 108863999754272) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 8043699260418551283784) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999206) (lf 828752500785184780) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3441003) (lf 891803990382641190) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1269899) (lf 981879282806915083) (lf 8560262142076933308496) (lf 1269899)) (node (lf 8707709974640019669132) (lf 119852807929896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556881) (lf 1035953265466703958) (lf 123709085556881) (lf 123709085556881)) (node (lf 66528440295513) (lf 8560081965106489327636) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013723795) (lf 1116998269764829248) (lf 12013723795) (lf 12013723795)) (node (lf 104465954128038) (lf 126455380754476) (lf 104465954128038) (lf 104465954128038)) (node (lf 1117015867454554312) (lf 134701314785312) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260687) (lf 765696601867157530) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186389) (lf 918820090991149084) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 918836585679126586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 1103509466014089296) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 1044953867785797664) (lf 3342661) (lf 3342661))) (node (node (lf 125355399856260) (lf 1026906483659030556) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 125357748158536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608659657) (lf 7453277316283856453644) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506553) (lf 972870983906525226) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7526974222789667537028) (lf 116557292929076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 868392) (lf 16040468655) (lf 16040468655)) (node (lf 981901281160872082) (lf 126458870415456) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007725) (lf 6272586621870053474326) (lf 1007725) (lf 1007725))) (node (node (lf 116558232961156) (lf 112159514869836) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 981894675969933364) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1103500666968145956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 8560054946807259938842) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 8043555121041219354652) (lf 4228112407) (lf 4228112407)) (node (lf 1017928978064261315) (lf 8412697184591615311930) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 59930162274341) (lf 7305577262904345001996) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391829) (lf 7453277329477995986980) (lf 3391829) (lf 3391829))) (node (node (lf 57727649128487) (lf 136349911810076) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688581) (lf 13690912844) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742821) (lf 6124994653782087483412) (lf 7315742821) (lf 7315742821)) (node (lf 774704900767711243) (lf 972874282441408560) (lf 774704900767711243) (lf 774704900767711243)))))) (node (node (node (node (node (lf 548869) (lf 837755296490422283) (lf 8560226095687728234544) (lf 548869)) (node (lf 7046832169) (lf 94563771711528) (lf 7046832169) (lf 7046832169)) (node (lf 59928820162573) (lf 8412724216084984234060) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 7305586274501646270484) (lf 7315497005) (lf 7315497005))) (node (node (lf 385041) (lf 9328836660) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 918828887084269612) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 15301689444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105589) (lf 101165136347158) (lf 2105589) (lf 2105589))) (node (node (lf 5838725143) (lf 13690830859) (lf 5838725143) (lf 5838725143)) (node (lf 855787295844155546) (lf 112155958018100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120410617757850) (lf 134702523793446) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260711) (lf 1044936278955327514) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 123157785346106) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 8559955859918876213260) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 891813892295540772) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 10470121500) (lf 972888582535184458) (lf 1335443)) (node (lf 26941055131661) (lf 1008908577555300392) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1035944469373567060) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 765693303332274196) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 918836583665713163) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 864785693569187884) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 1103509461450686476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105537) (lf 828753600967917590) (lf 2105537) (lf 2105537))) (node (node (lf 85232590831888008332066826) (lf 125353386082390) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432179320012783646) (lf 136347495612468) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 52232909938767) (lf 1103509463866605616) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 972868784883023904) (lf 3375413) (lf 3375413))) (node (node (lf 6644097059) (lf 8412553052910864777244) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177416278150) (lf 1008911876090413120) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777123) (lf 8781343810401557757964) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375461) (lf 8560081975002093977638) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 94561490010123) (lf 972891874627551300) (lf 1630343)) (node (lf 130303739125901) (lf 1008918473160097832) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 136353669906516) (lf 53331750412365) (lf 53331750412365)) (node (lf 991349) (lf 6494001592850987663380) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 954868679756480523) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 1008900880974135340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865737) (lf 82471626735638) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 999881586957123606) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1117018060974129252) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517664) (lf 134704670638148) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309887) (lf 114354578554912) (lf 3309887) (lf 3309887))) (node (node (lf 29139809902597) (lf 918820093004709916) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107132035271) (lf 8265096218100487585864) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755045) (lf 7453232280287582666764) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 7969930279830390702118) (lf 3482023) (lf 3482023)))) (node (node (node (lf 80999653353768227677749252) (lf 11543085067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 704552) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322158224) (lf 15435874390) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185305) (lf 1044936278552674324) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3556941843) (lf 109960491614280) (lf 3556941843) (lf 3556941843)) (node (lf 16711688377) (lf 954865381221548084) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 134704670638112) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522841) (lf 972862187813208090) (lf 3522841) (lf 3522841))) (node (node (lf 103364630364300) (lf 1026906483658653724) (lf 103364630364300) (lf 103364630364300)) (node (lf 1597507) (lf 8412670162993851039802) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1103512766159634536) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 8560036937906308562980) (lf 3342663) (lf 3342663))) (node (node (lf 1324114368224616482) (lf 8412697168098940895260) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 120410282221763) (lf 8043735291414593568844) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108541542600) (lf 909828289194442764) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391869) (lf 7969930282029413957674) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 900805696709787676) (lf 108863999754308) (lf 548899)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 9150593979034708475980) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307430383788) (lf 8559964871516177481748) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9961593105864873607178) (lf 123154631229492) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 35737416622125) (lf 94565113954348) (lf 35737416622125) (lf 35737416622125)) (node (lf 134154915848402) (lf 16643981418) (lf 134154915848402) (lf 134154915848402)) (node (lf 2007229) (lf 936831191234117654) (lf 2007229) (lf 2007229))) (node (node (lf 188437) (lf 116554004594699) (lf 188437) (lf 188437)) (node (lf 12685107373) (lf 112157300195380) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 1103500667102363686) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 8560262112390119358490) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 85767678754844) (lf 4362346525) (lf 4362346525)) (node (lf 97926090784102505085681668) (lf 12483117114) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 6272568601973985820684) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440987) (lf 891802890871013412) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 105562176487464) (lf 1044949475108126800) (lf 1089541)) (node (lf 59926672416781) (lf 105558888153128) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 8412697198885266473044) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 891794094777696276) (lf 1007667) (lf 1007667))) (node (node (lf 1187857) (lf 102260353220619) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 693635714730115092) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 6494019608349008805910) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 1138774) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575599) (lf 1117012562409111604) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195679) (lf 134703731900490) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 891806189405683744) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 7822284264148849655836) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 123158187999296) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 76970377609228) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506533) (lf 909828290939273254) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1188989886728896516) (lf 864785695783780396) (lf 1044957166320730180) (lf 1188989886728896516)) (node (lf 130304007577741) (lf 116554004594728) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 119853881704534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 8560036929110215540756) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 981890280943468608) (lf 1812111379) (lf 1812111379)) (node (lf 12416606359) (lf 119858310889516) (lf 12416606359) (lf 12416606359)) (node (lf 6510288969) (lf 134700241289238) (lf 6510288969) (lf 6510288969)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 136348502524010) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 9150449853951027707962) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 1103496271203270726) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440961) (lf 936857579513495584) (lf 3440961) (lf 3440961))) (node (node (lf 55528894275589) (lf 8043735265026314502172) (lf 55528894275589) (lf 55528894275589)) (node (lf 118761216090310) (lf 1008916274136924232) (lf 118761216090310) (lf 118761216090310)) (node (lf 66527500738633) (lf 7305676342096147333132) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539315) (lf 828759099868315690) (lf 3539315) (lf 3539315)))) (node (node (node (lf 112710479126669) (lf 102258474123275) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 14630469672) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 123159932829786) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410180968664) (lf 7674737328758622568468) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 3556941829) (lf 1026930672914726923) (lf 3556941829) (lf 3556941829)) (node (lf 32439015923739) (lf 1026922976333217844) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 1103475378200330276) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293467) (lf 6494019610548032061466) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 774704901304713244) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 981886979388653626) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 765702101170208804) (lf 3260747) (lf 3260747))) (node (node (lf 15503515811) (lf 9150566931048665137180) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300426) (lf 116561923440716) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030076604459) (lf 7453376395475658784780) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506557) (lf 909828291610361904) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 954848892238331932) (lf 122058139484228) (lf 1204357)) (node (lf 102815948431523) (lf 116553870114856) (lf 102815948431523) (lf 102815948431523)) (node (lf 129756131049612) (lf 9150611993433217990732) (lf 129756131049612) (lf 129756131049612)) (node (lf 1648378493358686254) (lf 6272586620770541846548) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433745) (lf 1138740) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 7379535393577343860780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775721031) (lf 1103472078054785036) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040845503) (lf 1071939182068498454) (lf 16040845503) (lf 16040845503))) (node (node (lf 5972959253) (lf 1026937269984591883) (lf 5972959253) (lf 5972959253)) (node (lf 12684992669) (lf 1026937269984591924) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 1103478677137915946) (lf 6510321693) (lf 6510321693)) (node (lf 3391789) (lf 891802890870751264) (lf 3391789) (lf 3391789))) (node (node (lf 6510092321) (lf 85769020932124) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512367419458) (lf 900825484362317888) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1892455) (lf 6125012663782550487052) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 8560226089090658467876) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 9060401192) (lf 972881979022803006) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 12885426216) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 999880487445200916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 1026922976333217803) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 8412634126500250615852) (lf 1532083) (lf 1532083)) (node (lf 66526963769431) (lf 1103473178103300116) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 101165136642070) (lf 3252619) (lf 3252619))) (node (node (lf 102815008776339) (lf 1026940568519524363) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575583) (lf 15301640244) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 134705745166440) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 972874282441244704) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 8043681221830785957916) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 136352327729216) (lf 7047028807) (lf 7047028807)) (node (lf 127008828350631) (lf 972854491231813644) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342697) (lf 1044936279760633894) (lf 3342697) (lf 3342697)))) (node (node (node (lf 352267) (lf 954857684640038923) (lf 8560262136579375169606) (lf 352267)) (node (lf 8707709976289488486564) (lf 116555346772008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573321) (lf 123152416637014) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 7674611227969055965204) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 12013707411) (lf 12013707411)) (node (lf 12819259559) (lf 1026915280154820652) (lf 12819259559) (lf 12819259559)) (node (lf 136904298930389) (lf 1103509462121775126) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 8191327228716233981974) (lf 3162383) (lf 3162383))) (node (node (lf 10478164980977407000588) (lf 85765396955164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 8043699252721969889338) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668568) (lf 1103512763877933126) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178821) (lf 972891874627551264) (lf 3178821) (lf 3178821))) (node (node (lf 94569074278532) (lf 116558702215196) (lf 94569074278532) (lf 94569074278532)) (node (lf 127557846040777) (lf 119860189937736) (lf 127557846040777) (lf 127557846040777)) (node (lf 13282128667113555558440) (lf 8191120057635816423436) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424633) (lf 891813892698193962) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112711552835717) (lf 105562444922932) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 15301640232) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 14630600794) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 7969930269934786052116) (lf 1007723) (lf 1007723))) (node (node (lf 117108525670533) (lf 1117002668079775816) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104749883086422042) (lf 1026926274868150324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 1103486373316771876) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440925) (lf 7453250302382673575962) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 102261695627322) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 828743704692031500) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244369) (lf 828759099465662500) (lf 3244369) (lf 3244369))) (node (node (lf 2751782949) (lf 125354795368476) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 1026932871938097228) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288167125515646877738) (lf 5682272796012252938260) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 102263641554955) (lf 1071957878195994672) (lf 102263641554955) (lf 102263641554955))))) (node (node (node (node (lf 1335431) (lf 1008892084880637963) (lf 972886383511928902) (lf 1335431)) (node (lf 837764100167843978) (lf 426024) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 136353133035596) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 7969687075554907602964) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 864793387331960843) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 9150422824656682041388) (lf 106114751783085) (lf 106114751783085)) (node (lf 65427317907527) (lf 792710508485935116) (lf 65427317907527) (lf 65427317907527)) (node (lf 140753462083774) (lf 828752501456273430) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 119852807929908) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 134701986119728) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 792724797103849504) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 7822257242551085383708) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 112163071557696) (lf 127007486173379) (lf 127007486173379)) (node (lf 56631493189671) (lf 7453178237092054122508) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 8560054953404329705510) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 1105960) (lf 972886377069330500) (lf 11074117765)) (node (lf 97318390292621) (lf 1117002666804314152) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 125358553464916) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 6272631656766815633428) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 12483387450) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 8265096202707324796972) (lf 12550824083) (lf 12550824083)) (node (lf 8120901719) (lf 972858891627593748) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 1044936278686892054) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 15033491552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 136347495776308) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 1103509464806129726) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162431) (lf 114361557975072) (lf 3162431) (lf 3162431))) (node (node (lf 29139809902627) (lf 918820091662532636) (lf 29139809902627) (lf 29139809902627)) (node (lf 5973352521) (lf 8265060189303468556360) (lf 5973352521) (lf 5973352521)) (node (lf 1044962122311188646) (lf 7453223273088327909388) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3457387) (lf 936839987327434790) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1400971) (lf 981879286095626284) (lf 8560289163674697580624) (lf 1400971)) (node (lf 8707709976289488437388) (lf 123151745466408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085524113) (lf 125351439925334) (lf 123709085524113) (lf 123709085524113)) (node (lf 13872496543863466164312) (lf 101165002424340) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161207443) (lf 918844280247222283) (lf 14161207443) (lf 14161207443)) (node (lf 104465954128022) (lf 11543593004) (lf 104465954128022) (lf 104465954128022)) (node (lf 123159866671304) (lf 134701985955872) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293455) (lf 792718200034033690) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186381) (lf 954848888546983964) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 112162668904506) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040483) (lf 1103512764549021776) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 6494001601647080685604) (lf 3162439) (lf 3162439))) (node (node (lf 1026915284114751620) (lf 1035913683047989276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 9150611991234194735176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 7969786150348663422988) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539321) (lf 7969885246033140170794) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7527046280383705464964) (lf 116553870114827) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 136347495776296) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 15033253984) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 693636810550755350) (lf 1007709) (lf 1007709))) (node (node (lf 954848892909928580) (lf 981896874993221643) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 1035937872303685684) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1103503965503078436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309861) (lf 101165405077530) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 8264916049926136627228) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 981886980462428218) (lf 55530236715075) (lf 55530236715075)) (node (lf 107598678076773038304280644) (lf 7453151215494289850380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424597) (lf 7674638258362913259556) (lf 3424597) (lf 3424597))) (node (node (lf 7046766631) (lf 94561490010152) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 8265123241897275113548) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 6272568606372032331796) (lf 7315742797) (lf 7315742797)) (node (lf 774704907143184412) (lf 7674737344151785357360) (lf 774704907143184412) (lf 774704907143184412)))))))
set_option maxRecDepth 524288 in
private def p33037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125632984948923194c24844938ca6124a338c64f0ce119d63278674a0d70174835413f80ba04fa09ec05d0279050e02e8142874b011c1d243a7808e0e9a84cc373213146863528692a2b7182434951398e5a1c6e3e3871aa20344e4578474784ce02fc1a482968e8b183420845278a4e1d121d4c04707511d0e33684e48e131e643a34705a2b61c221b1c27102f20bb488083270e0a1f443a1435b86c61a2c1ad47718e921dc2374c7e10dd11b4e13280b52202089c369519f80a602d4115803700cd467612e919b818a0aaa83fc1a903b91b7602f907e811f1b740475199819210d405651978d7601aa8cac0ad0042042a873c0c702d51b5e04790e70dad464e3af86c0a2f70164358917a8ed742b42e146d9811e1dac36c43e186da0f828c8c26b2201463e064918c8ed71f8c3b5518d80be09dc05643ef80c20fba8c5c08f0dae1f84360804f000a440a8c4c0c5230d0fce03083f2a30f011413c80aca30b026405582a6a30715cc0ed5181806201aa36fc08f0dbe1e643e18616a2ff0264155517d8d8a1c3a8bdc41d06da0ecc1cc4763817610ac2ce87628db7023c36d91798d8a013a8bbc095014e0a9a1f0c5ef07c11d8e10383b70ec51d1604786dd0f821d1419351758dae023a8b9c2ed064d440e88181e4a2e3062c17247cb8fd21f2c31b516f86360b92369c0670da61c228b6c04101f10a761a4829ca2d71f043a2516984f60b72885c011011e442c35947138f321c4a8b3c0d322cb010c085818905b9443602f910ca2c7034c8af51618156119a8afc0430316042a190c17900aa0c823adc7d10eb545761b082e88ecf1d243b34321864204943a3915b8f321bba35dc6bb011d456601f824322af06ac0eb51558db2023a8a9d13b069d45461a982e4a24b0104892514f8cb60ba2107c2ed041d453628584710a4213c28a2c0a72289452e02b820ea29303540b5514785220d3a39ac7e90e69451604a82aaa26f031489b51438cda0ba28a0c7790e921b5289fc7130da71e64369513d818a092c151513b8fae1d3a58cc2d106c1265e89c8b1901da265a89cc0eb01e2275289bc24b054d44d633091338d0a1f543f487e68cc7191c23784cb0a1a198a35fc6bf0f0544c623485468f1b1fa43c647d78fb21f5a897c6df011d1df63f4877ca25b193415882c4a2570ac416151298b8e41e2893c437015944960d481d6a24319341589120a2471f4438246c58fa21b12890c2c321b60bca399c7f30e65441e32682c321d21982366c7e30d9943f687e8298a10318dc34290810f911c3631b91070f4d1ade04786db0d6e1c140f447018fc61c32370c16f0296023c03486bb8dae1f8436546b9816a08ac14c46b18ece023c35d86e0800f1c0438486b10d721b043b28006a23f1b6c0474763811e1b5c36d86b10d6e1b043b18007800e013a88ec08f07321b6c88dc7d10ec544660d181e4a22f29f41068a2aa22b019c14b871f8d9a1f8c38f511380c210c405647238d721c8a003c007073144460e48a908ddb1f043765109a2121c02887c7e10e011bae3f186eaa21b06ac110475f8fc21d7a885c7e30db1050602e8140a2131f8436051078fe61f220f0c05f03c1425e0309096a20b1ae438447bb8fd21eea881c709011e1ae436f41e1850208720ecc1d9003207820a2c05d028944060d181e2828b036c0a250ff852e43f6047871d0fc21b5a87dc045050a06a40f950f9803600ac0eb47e58fca1a1287bc05d0289123e329848ea1b7436c39941b3836606d432250f5862a42f2879c64f09b2177c3374663890e1e0c33186bf8d7e1f72878c6530d2543be28b81910a8d43b60378418a1d7048c0a950cba1961cca874c7d50e531fa439446bd8fae1af43a7834aa1cf1ac43b98450a1cb19641c984a68ce7193c35582e70ce5438e0d7802ca1c300fc0ed50df832e0d3286ec19506991cae395834d0d7a1d3a86dc7f30e4d4366162909b8d0a426c39550d78c8e198a86ac6f70eff1f643bf478b8f161fcc37950d381c21912372c6bf0dc943463c987a30e75433e3bd90cd8fe61e2a865c7f30fa5432634883608f0f1fcc3c350c7860a0c1c15e821aa18b1bdc861c7d90e55430601380290ae142fe0dc8283043542f60378166a1770a0410c50b984fe086a85bc60908211e7e32f854308d31f5c3ec879e88c3118404c8468a16b1a8c33850b38c9612bc2368484835b06b40d58308a1630c14184805f03560a0410d50af865a0c12856c06108720dcc1f950ab81a603e2854c0f9004e0772853c30f0611429604a80990a710c8e0c585388537099c14d83230e3a1cfe3f0873ea1471a9c850c3130d250e8602383a08b5316a4322509f813e0294016509d8d0a1eac84dc7d90fd506be0d681af0c89426602384390741425e21d83f2a12b036423e50938c9e19ca848c43508cd423e306863b211b0c5c349508b8c76422618a8692a10f143c33c83db0bfe421627790838d0a1e2c840c7f30fc941fe141821ca0fb06c410c507b8cf217fc1ed85f4a0f3191c330858120ef1f543d4c7e90f5141d6342871b0f8e1fb2839c63b0c1a1a4a838c6790a1e0f6c27a506f88ae117c056506d8c8e195c25f8662a0d7038c09f5069a0d230ec2588c58a0d312dc2618c2aa0cf191c2ea84cd0cc9419623a84770059418e3008a7ca0c3142c33c852108e213ba32fc6470cbd) (ReplayFast.packedGroup 6 0x4aae39892aaa56b0ac486c52b38d7e121a6d0c14f02923682958c09d01220a9a919d2330f994abe9288484a55b191c32f87d50f521e8c3158580a5571f7c33052a9829a36da953c6b1072d4a9613f81b103e54a8e32687290f4608c416442f18c0208343f2873305e14a860db81b90c894a7e0d481f2a53b032423246af833a1aba94dc03d018a08fc03f52999cc60ee472f529788820e9a8c1c22323054a560d58218a52741dc33052918ac2160a947d27f015a0174184528d87f60fdc6bd528b9b06044c6b4528989da0f72942c22725094a1e02080fca50b019c89f914aa50705dc0688124a5031e843f5527f80be0a04056527d81c243da93dc6b30d8549e63528698a4ef15b4322527585420c4c306807104b50846131819f044a084292cc43924b149ce17f90baa4e3093c156c0c500fd0a961568097054949be861874ea4db0ca415b8302a4d701e40b552699682287c2e88b36a4cf157c2c0526588da12b424352638d561a4a080c0d5027903ee080801701f54986921848ea4bf11cc247525d89ae493292dc0c708c949661b983a2a4af1eac3de5255858e18cc2c15253818e01fa928c7830fd5493e2858546a49b11cc248524b8bfa482a924c4730925491e03c813502d149163e787bf0bed490e31f858c8e2b1ee438a47378e6e430c89652418a3e140a91dc4b12476121a91fc6f90fd548f609a8502a4771e0c91cc7dd21ad48de02a805923f611bc91ac78f24671dfc243523187221d643ba522f8ca2456a914d229058948b607b8492a45715ac2b4802ca407145c90152298c52435a913c4c3090e03940b5522588e61402911c30f0d2547ee28691faa44344ec1a6521f88e213da90ec0f302ad486e2589204a4331efc3e7521786360d3290ac6850c46435a909c7e505621ccc17b5211a266197a907c2b105ed48360d5821aa417016402b91fca4131a7434d83030506110c30e52078fae1ef2902d13321ad480e02a8053240306540aa51ffa29a1e3c3eb90d6a3fb15842fb51fb88de13d28fcc7652236441488f800903c947de00b81d6a3eb43d418a80ad00b6059a8f9c691082147c620c83eea3df01040ee51ed86da0edc8f5c3992326013a8f4c65103b93ff601a80bb040e0ef40274df39be640041dd8ff89be70ec41da8ffc9bdf37cc2d08deea3cf09f48f2c4370c39478e0c180db027947863068416a3bf13ec83551dd84f60a9a8edc0b70072101403551d9827a05040718500a3af0a9c0558462a3ab1b0402751d381920a9a8e8c033009d473e2748538a39b00a406b80d90752472e2d98644a3930b3c8e3c37706ea1912884d10903c9471613d8353237d470e03c82a8a38310cc1d151bf81920aaa8dec043031202b28ddc02701f146e61ab8692a36f142c3e651b584fa0a8a8d9c27d054d46c613d818d233146be1b48396a35b042c01483a0a3570da435951a985b219128d3c43f0751469621f83a6a34706243f45197887e0e828c0d12b21b60bc28bec433074145ee2d683a8a2eb19b42f5425384a60944349435586aa1a4a840c2ef210144860d781dea22b0da41cc50a988660ea212cc289088202b212ac2590d220952849d0cd09dd1fce8be804e8fe31a143a9834c8fdf1a8c84947ed8fd61e842a147d9816a00dc11587d88fd3034c08547e787920e9a3f1c3ab09c91f8633685e88fb3014c88a46d380a61b4a370c053232d02ce05986e08ec709943b147d1884a45ea107c057041d0a76133829c87c301641f047c7808242a23e2c05323011f0e33d91208f8301040eb45f98cee17e22fac6770be917de33b85f68be719dc2f945f18cee17c227bc67909ed13ce33c84f289df19e427745838c92160a092c055024901ae029806a8423015c108412780aa049a095c0550255019e029806687bf01641ef412980aa04a21eec05907b901a60298068858f193416342c58c9a0b12164c64d0591122632584888917192c24544878c96121a161c64d0585084e02b82128cc3191c33042f18cf60bc227ac67909e913c633c84f085ef19ec17b42f58cf60bd2179c67b05e519963238664890b192c24245858c9216122bfc6490afd160632485808dc71f6437147ab8fb21eaa3d1c7e90fcd1c5e3f487168deb1fa437a40118fa200423b4c7e122e91abe3f086ae8eab1f843b447538eaa1d4a39ec7550e791cc63aa87308df71d5437d46e78eaa1b9a3d0c7a30f411e4e3d187928f131e8c3c447838f461e0a37cc7a30df11efe3e387be8f671f1c3d947ad8f8e1eb235ac7f30d691ee63f987b88e931d243e247b78e921eda3bcc7490ef11d763a4875c8f331e643e147b58f321ed237fc7990dfd1e5e3e087968dfb1f0437e46b38fc61aca3acc7e30eb11a163f886848fd71fbc34247e78fce1a123e7c7ed0d091f363f586848c6f1f3c31b47c98f9a18da35ac7c90c6d004635a80108d671acc00846af8d5e0042895c64d2255453633c914ca17f017c85f50b980be42e285dc05f217542d632790b487d701841f5408380b6020a03fc05b00fd163e328858e87db01841f643f180c20fc20f9c04503e5088602f82208433017c10c421b80be086a10ec05f043941f602f907c843f017c10f466f8c9e19ba1d1c047074501f602d807c80f7016c03d408180b60202085c04302151636328858c8b2b19442ca45918ca216422c9c6510b25)) (q (ReplayFast.packedGroup 6 0xaaa489c1ff040e3c7a2a2c6a30c9e0b9c2a248d5865a232e18683608a8b007400980fd27064e049c388450a8a235446588c4908b22a4078886c8a8b007400980fd270e151443e89130a961e743d287290ea644ac100834e8a8b192c33d881301e2223428985450f4a4c4c3a985fb228e42344225387808a38e40ff8e24a7034e049c3893e9cbb39740ff8e46a70f065c465c513119621cc44e80f126da4e1696a912ca7070114021833d056e0b929c0c913032e23129bec0451e4a07fc7ac5379a16a4df41e59378a6ff011c0218eb902223cf29bec0a50126119c9bc537b83f607dc7bb537980863aec0888f3ea6ef182c2ca5375808e01142b385bea6e7011c0fd8feca6e302940498466a6df0114021833305c54db60789264a58f1a3c963536b84ca440a9b4c00703c94d9e31f864303754d96110821b26c70adc9b0c30f06094d7e0c1810aa6bb0da41d78396a6b70674942c27303c93ce624780fc8eef0e6404681e48e27113c8bc87768ddf0f741c7875b0ed91b4622083a2824b3ce40fd8f2a801b13ec87b400385da089c36881250006003494246d18dde1bb438986d1041e0014033535986221a4a9abc4ed02554a161319284a6ab0dec32241eb84d607aa9a9c15b02014d2e0208592a65f065c962d2210cc94b0e0ae8100a56f0c5c85ec16702d6035487b507b887a0dec1f642f18d4a195432b892b125e319c83d8c510a5a1a7434c831b06860d1419e86110c322de40568c6905e21a0c85e8473185614649a950bd8c5218942818501023e0f6417992c30be10bc632b86290c46191c1788ac9217a17ec2ff8bfd08ba49b60388418a17b18a431186250d0a1f9439e87b905e617c408f83d90a0941ee32a865718ce18a431386230c4a191c83d831b06860d1419e8b79258a4d2c28f8531125e24ac0568b7909d231a4936908717fa183456492b70a1a144461589e300de42f499790f6a69724bc49586a50d32184430c80ad2696143c9a9cbfd269f11742ac534b98d218a4311862505e22b249a58bfd0c1a4d3a9a5c6230c4a4d2a962c92f12561a9434892c50d32184430c80ad18d24d3c5fe850f26970f6c2ff87cf0f7e17c2962c691063624bc495851f0a6249b4056527580de117420c526d98d2421c5fe845d24ea0bcc39d879309e213dc28883d913c601bc20a507b8cae189431386290caa49b45d48c67125e24ac35286230c8e1a7434d851f0a6614c4308861b015a31a49628b7920f60c3c1888b251592278c30085110d0a1f3c3f287530e621efc86682c3058a17cc278822502920d3a83dc2b718d213a4497892b06060c14104811f26962ff4838907b26a31efc3c8534b815a11749a5821b00e218349a652c598d2421c5fe934f0d22183456492c5023e048c85e89e2a69f117463484e924ea4b145648071269b47c420a527588ba13a408f812313c601bc8f8932aa4db319c497892b0d4a4b3419985330a621a6c308861b015a31a49368b7924ea0c5418989e31592048c96252758d4a319c19992cd0a661a6c30d8531125e24ac0568c69068e14ec1b082a114ce2c9456481c30c020b0c93a87b90e4d49b615b830d06c249b4150821b2697009c0f7934982160b9293acc59175224ac4978c67259a0ccc29685330a621a6c62886110c3602b463485f10be60f6c1048bfd24ea2b241068b79268f0c349365345a68a03ac07889d2a68b26540768b1690274d1440080f110254d1607680eb10f946560219194a68701140f9802301594d063ea87a90afd30462b0856518214cfe3c58154a67b0c3434953358c064cd2850c6ad214142a61e990a907ad4cee2f3866ea4ab136424745838712495424486310c6a160c97e82c4a4ab1e043c287ad0e62495299cc389266f15842bf52d98c4e18a496c52cd86664b3299ac3870b9e15fa999c6910d120d82998c69102ce059401e807e9137159c44d532f81ea05aa996c3170c1a01e412d532b88ba01bc85e869108294bd632692f4a6533eac1d88faca64f3e747d785ef1f714c963558670a6471f3486182c2a6431e8c3168486a2134424027531f9fb637ac1138ff489531e1c254531d80c2016c209531b8a3603b496f489b8bba1632415c89b01e620aa98cc22b1b954c5e0e28584a62b018402e8504a5cb016c010801500ba4b449725313a502151a988c4590ab54c3e28c9204a61b072c895530b8a721a7a984c7d50e5244b2983c2c5260b1cc43ef90d6a607016c02f825b04aa182c95e530189aa123a97fc58125fb1eb439652fb862a4b4a97cd0c322554bde711814b1add4bd684d912aa5e71f54978c72922554bbe2b08580a5db018402e852d0a09385e02f8e1725da052c0a68e26a5db385c02d805f1ae605246d552eb80b6008400a805d25c94ba61ed84eea5cf11bc24352e581fa05a2971c20d0be94b46030805d25a14b8697080ed01d62202970c80501e2205a96fc46d0966121a96ec5150f994b6e1ed85f6a5b3121c96bc2c525ab1cc43c252d380b601740b352d188e6141a967c0150046075a966c6a70d394b2e2d38644a5930c4c02d801500be008c85192c7a3d20972962c601041a0bdc2f992c38f7e1ce2960c7cf0f5a15fa70bc05b00be01746cc8edd029e385a95fc7bf0be547b621291eca57b005401181dca57748642f952b98cf61e8a4a6c94d0c0221a295bc67b05e1) (ReplayFast.packedGroup 6 0x364c1de83b9016620bc1d58047203a39bc7a4905507aa19b498443d58cda007c17487c1214213920bfce051b2600d41dc80b307aa0eac05280a30126011c021801f21ca3ae49c3817f08c6406c79e83f50c1a103c21380b9043637947eb826b0dc2089c1538fec9c0b364c1de80b3008e010c7028ed102223d52702c82f07aa0eac3368e05014a024c9be4e058d12147c2ac84e480d708ac0354d9381663b0241bc5670b191d0e3ed86648167010c1d88eb7009a0ecc1d883d5008602cc41b8ec281670ec402180b31c0a044471640b3905e1d0c2a893a100920edc1d883d520ae0fd421583ab00863b24745866d1d8e010c0228ea91d9e00740098693271a03e48298f4f02ba364c7588e7f00a609940594743876e0ecc1d8882f0756010c8b78f4702221d0c7644f47a6e23d1a8b7c3ab008e45ba9d0c3ab07620ecc052809300864e842318ec2a743013441b83d4a3730d648dc539f862204fa9cec73105914e6e73083b31cc5403e1da83bb201d3b1632b90d6905f010c41783b1076a3b141ea9057105d4e6633090e9058920de2508836a0af1284495503fa0ae40fc1e19040a0af0eec1de9056a71f0ec41db83b520993d266a783b91a810f561ea938f076a0ec40218f4902223b129cbc1a322054e5630281cb0592161697e8584a7270ed41d883b3208d4e461dd83bf2079414682883b9207d44661359118a71f0f54417c043008e20bc1dd8ec1808e3d14023804302223b02829c0930026414a1abc357237d4e3600e8013062e03e2767c01d00263b3a7a7c0a301260a9a767c65301f93b2e09a82b706093a2628692e687ab0f5402380431d120ee41d88ecf1d9604447a74ecf808e010c2a78ecf02223d4a9c3c0a5012610242314e899d120f52982d30522594df62318ec78c1217aa744c04700863b1c1d98e891d813b1e7638ec302223d1a763c54f1d8e04447a543d587aa24fa9bac6290589069e1d59370834b069c0d286b4a6e7167c32f86b50fa50f5629d83d49d2f3a5c34953258ac217f42c053178ace163a984c5eb0bd2159c2c94e9781f223b618a82e887ab0f5447683b507623a5c1d580a50126119c82348ed800e23b474b83ab014a024c023846720a147ae39482c8a2df4dc48724eb79d6e044479d50e5a03a41661d89012a0a7058403d4ed39da63b8c0a68db09da7053c0a48d9c9d2f0ee41df83b30756001c02384e5207d3a260888f449263011c0218e8d021e38ba476c4cd096a24c2475c60d00f21062451c64305c921ae43588990396251a428c7d5107b1ca4161472b839244aa24cd3090cc90f561d584e5000f12641ea8ed3000e19b439580a30126011c02283b31f5a20fc15593728e570f54003866d1da60114021801d00263b5c07282e305c203f418d82b709b2228c4618e0910f21cac89640079da60f54022883d000e044408788eb09b2230c43c883110a20b24394874d069e0a34103812491d70f5424c8445008e0f4426f4005801e00148f54007893202f441e8ed307aa011c022804311d63a4c74a8e8d1d0607fc20f859d000e07a413982711d2e1a5c74448eb808a010c00e80131c12045426c80fd1c1e37f40ff9386907b3b4c24c8047008a010c475883d0b7e1704320869705c920f6023804d106e20f49c3839307823d52428c1bd0392070c476937710a1400e188937c9f8b0e443ac86c29eb7181498b4f5788da439276bc04327153b4e1ea89230cda4dba4a1c3b30772403a49ec60b2145248e173932491d7011c1d983c120b123960ee888d8c161a4a1eac673111a0f5441f883b0126028c009801f1d5a07dc0fd8f5b03ba178470482ab1e6d22361ea8499008e010c1d9882f9d9a04447a8482d88da12121eac83f0ce6126422280470026007c472888d07aa20bc2f081dd105a23aa446c88d0972220a417c445008e0f542f08942905b072404980a30556010c0fd81131d39151697e82c289333f142a28499105a20bc49e483b8d4619ba417c0450086044c08d8e831d1e07fc76b8e94905b011c756882d1eae3d4476b8f5d26ea16740ff883c905b010c08893871da607fc76b8ed889333f1424c85450026007c0ee88eb12463d6c022804303ee20ec417882d270e152c748879d0f4a043c3948753058a0d34157916e9eb7010c75181111e35248e04988eb0026007c0ee80a3003a24f40fb892301fa0aac793c1fb0232390249ec83b097220da491c0a50142497c29c48eb8026007c0ee8ead11d6248c25c883b111a072449e4ead808a010c75681111e4d3b5e05280931dad249e0228043022604646fe48eb808a010c47549238026007c0ee8045008620dc4418927039223ae0898e9891cb23ac49184cf11c923ae25c84bd11d53b5e2f084668933151424c80431dae04447ad44998932010c08d8e929f8b0b9c9c64499a71a0b9c023892b0932414c41f8045008e3f1405181fb237e400a9c6c5450fdd4e2e9c58111022a380a9c5ce2b021e3a1a9c4c01d002603f29c3c83b032e20ba935c31724d54df609a8164a6f31ca41624e0991d6065c4614833822204547044545a6f219b42a282e710664df49c38197009a23aa9c3c04d11854df604980a508ce4df2419c047107620c4417819726e23d3c1db8f588a8b4de433684ab09b2151441b883b1066144c173882f032e152c3ce877d26da20b29c0c0a30126))) (q (q (ReplayFast.packedGroup 6 0x1934991546386821a72903d2070be144a62af86552251518697e82c8a8bf065c6d152af8c964abaa2dc64b28b61faaa2eceb12551516e3c19284a8b34b5c9425457823e054a99cc5cf2671515634c86110be1020e01f8082a70f0c449c3535586f24d529ced39d0d09514e0e582c8956f17f455b4a878c0217fc54350af861a0adc8574ad795ae18143018ab895af2b5c3038c12956f18042ff8ab6a8a3130ca27c0f327c927465cd8be9137a14544e84be98a2e14745f44b9b8a32144c28d89c2935f2e6c28e89aea89b06543f8544ba5fa0b1aa24c4c327cb4b649f250e9818e01f271dd0e90cbd38867108e3b02963622a23c1c924cd511621883eca887018c12f54418392295aa1fc72f0e621e0c342862d091550f619e869ca8774e9c24554398c9a4812a1bc37308720fb2a1ac5fd0f4550ce8dc8256a86319dc2b085fd285f42742c0542d8862123ca15c47508e60fcaa14c7d50f1a4182a13c4b7189d509633383cb09c9508e2908679262550869e990d6a83f4194247541da7a6197aa0dc5cf160150661f984310831505e2a384690cbd505601483f2a8270c4c931541181aa03e2a07c6470c922ce2a06c6a30d39230e05988c2a8174c242ca50d18c8e193444c42f7a1a20bda9b6c65726d9502613b8220a80f009c014822101560fca9fac0a701524fd2a02c0e52259483e08f920ea80700a400d80fca803009c87b53ff81ca0b129fec45b01594fee32786a90d25454e8a990d68cc703c433151fd8bfa47f29fcc37b07e54f7619e86a0a44f1f543be92268f9719dc2b286550f964f7295ac46d18a1491633d864d25691ebe3c187ae8c6310f414193f48c4318c430f86210bee4d4427a46318fca49148668630a7ef0dec2c641b9837206ac2c753f5844200ac1f94c57898612c462b53f38962131c5e853f189864fbe2638bd8a7db12c459253eb85be4fa60c180db027d4f9e0de8592a7cb435c9f1c7d527c31ca43be93a8a7bf18d4243485190a219929eec7d50cc14dd63d187cd0faa430c9ba8660a7b70c6c08f9360a7b306540ac48378bb620da9ebd25109154f5686182c8a7a747ac3ea50cf88de47ec8678484a7a303cc4f553cfa4de0d3a9e6c0c30dad44ee1a7913b0cc148ee236923a8f3743343cd53cb803607729e4c01f014608829e3c2a104bd498e3279262a78b11a433250dba41e436c89553c38aca196435a53c1871242ca91dc0f30cae48ea9dfc1d50b254ef686182c4a48b19dc9224879816621e29ddd2d505914e8e32493a2a77306540a953b7836209fc11053b581e6065471a53b3878e4ec62e185e4a75f06545db44c18982130c2568bd2a75b27ec2fe89f6a75717f461f53a38cee17f49d153a9890e4e9e31a82c4a42719ec90953a58fae1bda9d1c561248944ce899866495e319ec33b8af0a71f130c2568b26a6db12dc902532f966e17f459e4713817a1c4a001c26700054b1e268932e92271a349634125922604928b9c26d22e5473622091cc8fa302f43e8516f8c8245ba78bc4451e2d01ae01b806aa6af144c9b6503fa71e40fa0bdc17b26ad4ce62fe9338a48f0c44923420f84da083a14ec0bf05390f8621283e09d73107475c52918bfa4a429afc0db26bd49962899264a46f143491b47c581621f129d0c30d215d48e63539238801b061c00651df830e477a870c6a30d3541f613f907c835b06b4870538da4920fba318c63109e94e2609a8504a70f04d428186430611486602a8057241d1c6e4a5871b1129482e221828301591c6e326920b0cee17ec43387cf00a6015c38d823903862102905c6770bf6182c4a2921924154df60e58238a6e31afc836536981ca0b2296fc1351d9d23be26d84d711de0e2c47152a9856e0b72942c0f125bd4a0626a925ea4730ccc34d51b9804e005c0ee516f860a0c2c18790bea1d719042df50e58176001285cc64305c1415e1128746a0a710f4820c2830c390016002936883d7068c0f54f4f8d4a1a727a4c04101fd3b9e2868ee69e8f40a481985ef1fb53cce7998c870c06306a799c5ff0bfa3052773c51b0a322702498c93125523b9a78bc3b3105d3b462b385ba847b0c2411e90b0801b038c0064ecf88e6140a763c18702013b0e28890ea9d8315bc0164eb986d60fdc1ee4eb78b5a1b42758c1b12171260607184ff21ed259e4b38eb112de07244c04eb1838607144ca496792aa259c0e589569d5712cc25c84bf18791b861b4841f080a00e48ed86e10d9e041c88d83969d53180c2bf4e978b424a121eac0a501461872059ce9707aa02cc1d88043022a3a2a74bc10f016539fe286846f0909381e28183f29c0b46e417446bd8d7a19926d1d2810a99364e0eb859299cb154434941e98d82443c0f44931829e05246d148ed91461242417c82f07720ef482a482fa07a0f048204789877a35021eac0b307aa039449844a78cae129c3c4923887ab045405941a78b1a05fe31f84928167011c0228043016605fc75581111e4505fe6c98035077a02cc41783ab02fe38140d3855107aa23b4021804702223ae2476c551008e00740098ce51aaa39cc349938901f2135c4764ce58aa2339402380430222381a672c66d003a004c7678e9687ab028c023801d0026007c7178f3d1eaa33941ea86931e2e4e340fb80f920a63d3c0a383111b623ccc10c86d31e5d069e0d38e0582fe) (ReplayFast.packedGroup 6 0x12fc610559fab3e13242598bd2ab53311c2598c6aab4f12fc2698aaaab4b132cad24c29897e30a2ad2c4bf1855568e2048692ab3b497cace55a188de1434a9a559f985a12f45e645858b0a0b0aacec459091e11d42ad86890822425c2aa559984125662acdc10b2b2d56661ec85f6ab2f0ba417145f18ac217c2acac5cf0ba228f295ac46f2569564e619850f17dd56462e88a3697870e2c5e1558f826a551aac6c52d247954d6a9a87e4ab171aa426d95898bbe19baac3c6a92b0b136c988558386220d04096830497870e245e14f5b870e174c7ad547988de51e2a72c33f29ca0c0aa25c45d08aa02b29b6c64726d94a460e5944b25214d462f8935109e5537633b850f29b95286a5085809d8315b47605581826a0c128a6c2c901ca12521eec3dd229955fe08f86d9164955f608f86d88e871d0c2c0557b8a262942abcc513163512a625487d2a297147c8a5548b867a522aabbc5fd25dd1b6625b86d8aaeb04d4857557381861142ab8c7550d951d0e3d68742a0ef41dc33245f3841218442f9556f841208d2977c65f20ef41dc977556d832e043c748556baa6a1c9aab4c38b07122f02849d0930f4d557e16185c52abd522e15b948b2551559e523850f14d51db6351869d2aaa14e21eec11f02c9004600884290eda0f72ab2c0e502394f7e26280f10f9a43643bf93dea947528c30085fd15b1558e2b085f2a7ab072c9ea8238aac3144c561509d8cee4272aafd2fd25dd55760e585458a8a4bbaaadc6790cee31da638c6790cee31c2aacc28321c14afe3e78561257d555e86f926f0589555635190e12aa7110c34e55518a6a0f94282554f887614e2aa6c43d26aa0fca9fec45327f91ebe9a885f08917122c3d793368b07072c2c1554b8c1e1a4a56bcab715ad55268e383a8a8631924a1852d781e24b5aaa3c16502ce551601e80fca3ff178441d46d98cae47fa1efc6d907bd550e308851f29494c2e0558283261555062218538a6171a9c985553f88760fbaa9ec43107dd54ee1ec8410aa732a4457c95378522287aa9ad0cd09e154ce0cb9312a7df00649f755318cf219dc601552f8a3e54b618d940ca8bf1124a2f552b9d6254a61688302aa4f159ca92c6090b19548e013802b08f951660789458aa4314542898b04a9cf0cb4a7353218a26150c3ce877d2641547e21d83eca1670e14859551d8a323032a8dc51517dd515628f9454a297184434c470f833e0044387914aaa33132ca3455178ace164290dc657243553de28f869ca97b53dc2774b0f961e181c2ff8ac0961f2fb43008ab0951f047ca5e4a87950e2c3c547551588de41c2636c6790cee31b25e3c6510ace19125dccbb90a2a2f1a902d2150e620b0c31786292409544e6228601158530c633c867718615446304801b00ea5062a87c29106954fbe01380fc987b0af418144c1987a13042688eab185930f661e93ef2a1d30f66118c3d09762f1aa87cbdb095e316a6c9c02b003615a46c9550d8c8e1e8aa85c3ef2a1310ec21e94a4965719e433b8b2aaa0f1394247550589ca1252a81c48f0d12490aa80c4d1166553f6a7e8a1ea9ff0c440b254fd8b9a2cea899c64722652c3e3038b0ea9f714542858b08a9f30c14183805f057953de28f94dea9eb017402f8306a9e712e462954e1862252ec09894e0979f12fc2698bcea9c30c44a5d94e1025a042a15fc0b311e10af615e82bf005953c602e805b02d153be2b581baa9db04d418894baa9cf0c1c02f94e6a1b3193486c54eb865a0d7a90ac7df24295066a0c8416a9d3105c0638466a9cf1a9c19690c7060e5396141869aa9c70df401654e1856e0cf4a4582e4a17f0c0c85f8644a9bf1a9c196869ca9bb1f948669070a9b703949de54aba95617fc3008abaa8bf133ca2f53a7a74e13c2a6ccc770c022b3aa6bcc8f0c022b8aa6ac4ab0929534e235863527fd4d2619482b7269153460e182c2a99f180456954cd88d6123aa65c5bf0b7a532622083a0a98f182444d54c58ca218249ac53ffa7fe124aa61c1af03ad530608f84f4a97f0de424953d5a7aa1c62a5ec0e502c952ee15b833d060952e615b833d060552de3d194b58e9a0d3aa59c195292a0562a58c5670b8a1642a57c6090b2551769a3832928b952b611582c8a957306c3038adea953145c28a89c6a94f064498954a58d461a62a51cc870c0a2b7a9ded3bd0c4618bc983483da0f21f54319883ca94318a42a2549f807a01eaa4ec0e50956526e9e98664a93306440a9549783920b22a4ac64d0dee1bec86186850c5e0b129dcc5172771524e23884eea923072c0e48a08a91f15bc322548d839607245074b299616143c594548b9d620c0aa42c63f2909522618483050502086a9dec6472779521e3239204a90b07bc2e152118c8e484289dc1952275520ea4182c6a403019490053bda8721f3431493bc94e3070c538548381ca124a97fd2ff059127c64f885150a2e2712603c51d12c927c6603851d13e1264ea418b0b0a3a264aa41c5150a2e262aa40c47328ff0104249547d8c9e0adc322547b856e0c2a949c5fd25264cdaa3cc471185951de30287a2a19f143486754758396072450050cf8716433aa14d4290cbd427684e9336a8e703c4243547181e25082a36c73128d951be32a9438a8db18a4161546b8a1a144c594546981e24f92a33c0270435519631c85baa647)) (q (ReplayFast.packedGroup 6 0x4149bf810f1c5e03e47a28035010a022c9c180e70176454c95188c081cf051c02380a3003e013c36086c30dd2443c366812723223b8c797815b043236c41118066811738dc418408583fe0ba43368f54800b066443c86af00863a1c00281ff05d219b474a40058332011c0218e8d0936127c663893f0d5e0c7443c864d0972148c059800521be1d3c3a586e3034a047407780e7010a013c360910f03c6079c045839524f502163268043198e06940238e8d0146021c04280bb0162078c7428d8b0e0644f43598e8106e20b0435a40058086024c0238e8d0c9a02cc05280a3008a0c6c138940d09c20b9432182af0b3e001405e80bb01623a3c8a98e851b1611948e196348b3f331c2cf87c90dca5594249431d8972148c29280b3008e011402187f510e64e0c0cb886d0cf621e443e8cc31d0e3a343fc849f09360d341a7831b063a07ec3b180bb281a0b940028899055e4dca43ec19710f21fd429185250166011c250937f0ff20d341a7831d03f602ec7a2911f006a45e243cc047008a010c74184a11e451fe643c84b9008e1d3c3a887d70f4241b444c84d90cda21f4289962b0a991abe49f84b91c1a1abc9668873032e1fe2706d2cd127e12e42908043003a004c70580f901fa1fe40cb889d25be233a3fcc04700861fe2357c93f0972011c02186af259a57943fb88dd032e1fe674884a11ea11fde32b93048d5f503418d86af0ce62362357c2b1127e010cab69556894b195c255865b260a138424ec0e52491066600390d1016624fc0238045008646ac0cc87f9259a4e0c46e96411182065c072867b25463a4c7948f531e9644b40fd80bb093a0414252803506d21c9c0d2927a833346ac49f84b91d8a195c3ea8729127e02cc0238045259a4e0c70680e5260a22743fb819703320b1416491531e523d4c7a582b304020da435751ab927e12e400390d1008e011402188990fea3b1432b92cd27061f4c3ee87df10e621b43d08753032e19ec8a9834d1d26152c7948f5304ce02ec18f849d020a107c7a59155034a00d48d556438c16226a71bc01d0026136407e4e0d8086590c71b81111c19590e08781151d25590649f804311ba065c71b810f1d2558fe2899448ac7b14543d141998fbe1d4c3ee87a10332152c061834eac770c6cacd563985620bcab08c4d12c2158de1d8904aac6b24fc021801d002620a407c819101d637e2b19c64105c1534e33d82b10d694756394867b0562534c35a46af80661abc8ea527ba4f6013a959d2b30cbd58c6ab181bd0412095ab17c047008a010c2df864105c958b6305817f0b2558ae22283d0ac5316e4ae8517382f245caa75c6a729d5588e03c91e08be317f42f855638bfa558aafac6ad0ab12fa628d8be8a96b18349df53378bfa4cda035c0b500d552b63519622a81f182cafa53cf8c9a503a793c1f71e4d08be11794aca5474f3c896422f8cfa08bc95194b4a95b1e8c3e6874d218652b41a754778c9251dab13c2a1053e02b2b12c50f0f99581e3529606a5af4a1415892d6ac471a64144869cac4313542ab4ecd82223b32b0fc61b0d35479e8f3869eac3b03cc89650b38a3242cab0dc5330ab1586676190c5a18a44b2b0bc69b0506539418380e1027d58569108660ac270ac4b08c0eb260d583e1f28500ac1b144423780ed090e4354761560b866e0cd405656098d4a0cd434d827d2665581e2968558a9d70c34a755605832a145c2a35603991e17fc60f4e659cca043c75e53c780da4f1ab00c05b00c2105aaffc05d00c2141aafed25923821042a7dc05d00b6058a594d4fb165157ee2b4858c800702d400155f98a1a1e8a5dfc31502d52ee65dc85130a322efa9b6c51526d957de239847721ed53fea7f802cabeb15ac0e9858e837306e411055f382d6059c06a9286abe300b409894f8846b083411a5401830e058a0e3c1c7225549be0e1926ea63311d42494b7ba6322dec2878b5896bb181c3008b5ca633142c28a8b56973b181c3008b9c9fa3017402f83089edb3f3c98c8f6c9ee7500410c4ddf831a0c126e0cdc11fa2377c1148f809b833704112822b1ba937066e082271ee54c3e099930eabdf09dc10e55ed8356087aaf5c6410b1957a60c290f6a3ef009c8fb55e78ad2164a705d5e51c6a044470555e5821e045474855e38502088259fcb3f152557861bc83eaabbf124c321847720ca06a48b2d16505c13f5e23995069fab3f541d88fd6aa1f0a140f9526faa1e49bc8954fff87ce10427fdcffb07623ffaaeec47b02665774a8f8506abbb140428183ed0266427aaedc12f0a0553fe07a813129fd5766ae98644ab8b065c8a3545f8a2a517a9bdd5c526f63d825e7c4d1179d575e0e1912aabab0b847f9c0df0c893e2e7f98f8b044a3f6259fcaf5041a2cfaae9c2b92ba51f2e32387caa197432c33255c584025712ae9c2bb0059574614381f2ab9f3fa481d82ed1e1d573628a84490a99572e7fa81fb1f6d572603c8414ab8f190c16e52138c9a484aae2d37b1f41570e06b80d90c89570615d82dcab7f081c0ff8fa0a643192c99055bd830e059aaddc06d02cd56e6056806d256d4c3e23d8502972f191c258930e972b2e542648b96972b2e8425e8b94ab5756b4ad54b9789662e5aadbd23d271256d623c83ecab6709f434d55b1964a12ec58055af83964bfaad6c4b118a130a62658c28ab57) (q (ReplayFast.packedGroup 6 0x814103912b0e5e1e0c24f8015004203e40c780eb1c51203600a802101f2016c02e8877101a03ac3908e2905aa039a407c015004203e4102805b00ba203c43b880d01d64bdc709480f802a008407c820500b601744078805031e36a476d814d1c45203e2e2866f040a44ac3978783109a127e026880f093e1364410881b26ae205a426c015004203e40c780eb1c45082e1028207004200541059425062e228443880f91012063c0758e290492388a105c205040e0274048806100b6014400a805f0046017415181d72aa63ba47bd8dbb1ed63df416a82d1084a0db405880311d3a51ec7bc88bb02ee0344426826d0416442aaafc09f01364b4426b8538aaa70274048801500460a8c0eb8f5eaa5b17144914f5f83fe081c1028f5ea9ef11c427854a18c125802a48c2b71fa150b618b92d2a84b017c02e82b7214d3b4e2b38830957f3b4c55f53ff80b6017c6b98d6f044a35d29fbcd6f0af635ea9dfc05f00ba0cf4a3d538380be01749b9537f80be01741878306a6e70c34183535d855609529adc4d9092905fe0bf94aea6a319dc2ff851d0f45463612e825f27924632436c02908f2141c4368500a61b1a0c791c5d11e454ba618b913ca5bf0f942958500934b145428e89a4a57f182c9df52ad8ad6074ca57527b8ca2182c911807911d6588ca16855124f65064a1295faa5470c04322527b80f20c3c92dc13502cd03a615980e90589493e28b87a2a36319448d84b31966235728fcc3d90be1470e1dc8d4a96630ecc6aa4ad1817a02ec6914a8da30e16f250eca1d166207145464a71a92229c456851b1849607628d5c633058545e6328864f0bd544f6b138360a20718147a5470d8e1a15fa872c19d04ca07923abc75f0ead42761e38d4a933717f484e492193b203c44cd482b81ca1a3c327865329e220ac49050d18bfe0f6c2879350a18f4fdc1f650bf8602477c85f50938ca642327e2c1c526493e9e1bc84f907e53d9e3298f5385ba0b840c495d502153b1e2838ec70a013d2e0e587c89e5f085c8534f29a1864c32791c1c90f913bf630590f89dc7182c2c74ddf830e377a770cee103f607dc7c14ee19ece08047d347d98692099c3ec4ebd8d22059a75ac02b0046007c00c831118793aa60d491ee9d4752948d890e08f3f195c290879e95730ffc1148ab89d2700fc9294e9184820a92746c50d08de15841c58ea907b6424a741c47125d138be30485949c4b035406c85029c3f0f9c1be4e1b80ae015477e4e15806a0dac1ff8fc51c2938661ff8aba9c2b02c40274e0daaa61872704c2830441380621983a683f307e47c68ff503ea3eda0fcce01040607e47d04e019eee07f47b04df78d4e582c34e4db18cee142c3104daf870e3aa26c5c64b0a361e8a663c6a909ae19ba0a7c14f029a05246d7414f9b36053c7704abf957e35f2390c7211ae1330e6c18e1f029638d2642ce19029638b255fce2f0296386a390ce15029638922e3c5c70e422a024a7ca791442072c50749478386071459c45c7928e29dc2e38a7a928f17342e88c848e4332242e48c8c8dfb174c644419b83361bf4390493f8236044475e492b8236044475a40a582360292485c1b303e52376ae180f8919f06bc8f748c5862a059a461c4e9027d230695090ba9153196c2f5489d86da10941cc4899812a02a4231487d89ae19ca43cc2af05e521ce8c6934690db061c09e486b822237da41ec05700aa36623aec75d0da920c6305858c8ff31aa42ad443988720dcc1d4400f8b364d6c38587b70bad002e8fc83990016003c88147f58a5a140a3e4c7c90c4a52823e4c83d0cc11d8e079874b8a364f92392c521249d1ba620e84508dc7145c98946b381ca1242357c649255a1894311942e8b3f18fc281850706f6547a29ec43b07d5149626884cb157d148e28887a2894b15843d687bf2c621602251c40b24b5127e35484db0cdd126e41d84ab0f464c4c3a683d58a3e54b41a643958c924afa1b8c5a10b36408a18ec26521c90b0653e81e78bfe292a0f1c311060a18f4183805f26b2183486341a581860a6422887790e490666215935c81df031c218840b00fa006c1f540e7822a04447004005800a24aa052c1111d45022e89692d524c9021618d94f6800f02ec02740058142029400285390a3e001c49f808501161384239938301ce21cc46e84a51139039e0508045003a065c073889920da1f7c3a9963b0699039e0508045003a039c46082b109260394b1d955681cf41b43ef87532c76437a045c043003a004c25c8e0b24be03f2042c0050a3e02840528539010a001c449893f27060114021833305ca190c07388c120da1f543be9357011622a2073c93f01ce03bc92f891e81df24fc25c80432bca1fda042c8930142029400285390a3e001c2708473010a022e022804327060ccc46082e520da0abc3ea872927fd021605080a5000a14e428f800709c211cc353893f24720ccc25282b10cf6194c868801d0026124c07280f9225a0c5486186930bf61f3428a890b07aa1834304962f129e21acaaf8946800b4b340cc86af127e1484059831d000a14f40cb8e09119e4e0c44e92d7118a13640424005927e0664357831d000a230c9c1889d0116136446280e78a264b5a045c93f0a42233c042c4a511b900160cc8879127e1abc18e84b90a4214940598047003a004c00284a30942) (ReplayFast.packedGroup 6 0x361c0b680a91922000449a8d891aee19b45cb8d7d08561da438e83571aea07ec14e435787962264054809508ce029c1ab91b30c1a3392005c00b0d6f02e46b6400b995e240c6b881ff02da1adc6be859d076e002c52ac271129b36346bc46b7920635c40ff8caf02da29546bf8059129a00046c48d8d1af209c435b8597252d36360c489249b074a841104caf995e36142158d7d084e35fc52aca551269330e6c28caf83162492649c4391afd30de05f8d6c97d316c40f949259ada24760888d68920728cc48147e784ea218a000c9351ada04446b48d77124a02a448e80011b0e04446b48d770cda2e5c6be80b902da06246bc8275030635ac02a808f0f2e447c88d818b0fce2fa41d588ba97d336146b5816d01521394271853b1d9e14a42768d7f297e0fca5cbc3c90742138c5bfc37509251f9e2cb85a10fce35f2000cd6d023635dc0008d82923b10bc5bf8d8503164a2a000cb7f000235c4519891c96ff10b421184291afa36046bf8a55878a4262000c1ff04e605b46b680b914aa000230ad1731ae5096602380ff015a49fc142827b1ae635c46ba80570346096405d861526d529862dc885890c7218c6bc400f9ade4fdc0074a55877a35ea12cc0ff0b3a166c6be82591b1128d606e8ff2946704446b64a119afe10e46be495b9b0225361e289359ada046c6c1493184ca09ac6ba918f1ae524be6bb892585aa35c248ec2d51ad1245606d810a921302f402749039ad2240616a8d7691a710ec7d3486385a235da3a4c057272d18562cd81fd22321c2c3a486150bde35fc46990ac8c2b166c13286148003166c000886291a735b40b781751b0a13f46b548cda0d22a02004c2d31aed0006000800922112326188816a91770e641b48d7a916b1cdcb1c419b8e8e0d240b9819a91630c5c036816a910319dc44048ad8996134461b48a19e82044c74348918226046408d8df8911f223c11482251b21223e6c682271d39222e445897901e225ba445c0eb01da2a22443c47102ed220633c867b16fd21de43b8e7507fe360243bc40507ee35fa435c44110d521c6328907e90d758a42dc802b075121a66b38d550b42344a374c3f70dd1218e13981ff2315218632782e91975217e52a8a790962298242cc441075116662cc859b0b3a355a2cccd150b32342a228d14108a1213e2059436909b56fcae54849abd60762417c20503fe3c42413c46f246a13ba40dc81b032e06444ad481b9466063c4b242a39cba0a8c0fd8e4e81c3038409e48179ebe3b82407ca1128ea28d2406c5ff29b9202632b8b968e9719ec33b88ba890f11b4258848681ff03fc44b42a99262330a118c0eb277903fe07f880f101203fc3a582a90461202602d805d01ca058c40442a9a5a224ec02d805d0a22143c41389091d7a5802118c0ff0e964b4449d867904621cbc37c93bf117e0aa4a16894d27790aa6968893b0136008400a805d01f2209c0918ec3021621aa118c09d0122008400a805f00ba44b416482c5117e06f41578629101a0c2485382a9062221a4a4380f904624ffa3a5c05b0042005402e80fd123a058c26580f10e96209a407c4bf125d20260758826900b135424a47ff8ffe240c28589008fff143c28a89348f5f191ca5b450985d20b7a0bbc3db0bfe1ebc27740ff92a605dc04f802501fe0ea2177c3c1077a39aa151c1ff040e391a07fc09f004a05dc1d085c51246008400a80ff21e6136434592d301f2125207fc0ff02ee203c02d8021002a01742e280fd02c60a8c030805b10760f142098be91736205a151c05b00ba005401080fd02c64b840308849054620bc3ff82b1103622d428488ba8547212400a802101fa016c02e816325c22024151884d0562223c40281951c2e0bbc708484d90e222c4a2d88ac9013016c02e81630cf632bc6498cb302962022424c877119a232496b88a0905f016c02e8015004203f40b192e10ffe0b1439787290df21d3440d882f116a245496b89249037206c40b92d7101120be03081951c2e4ee4718834d0bda0bb445d47ff80b601740b18061111e20144488509832a385c2f68e308547016c02e8015004203f40b192e121b2221c447888124ca192c92840ff81fe13a40bb80250042171415185b31076136423e947c8547026c04f880f01fe13a429c94a481ff203c1518509284a018402d8021002a0174424885f109e2184a70886325a203fc3ff8859032a03cc70b8e310bde3882284c2a3101e016c010801500ba171441d84d901fa058c970886900c2017c02e937f214e0c6c34b8643055e142444588d32aae24d2151c223013a0244a7082a92922088c04d8021002a008c348868b21e603fc08592e11136077c9ff82a3104308a41138e40901f05dc04f802512a60e84ac583a8901b0c347e846b18c1a423224fc5172899082e2e283b7105d05de04e809112a654b4105817705564c0a151c05f1c4e04446ff4177908654b4048809d05460814103806100b6014400a805f004601740eb95531eee3df47748f7b1b763dac0f982d505a210941b683b70162165c74e8f79073205dc13686b08417210c10282072a5a0274048801500be008c02e85c50d1619c4105849f0546075caa98ee91ed60b441768f78893f17143458671040e07fc02d8021002a017418b80f9101e0924406849f100a063c7148dad029a3b7a24fc5c50cde))))) (q (q (q (ReplayFast.packedGroup 6 0x89c7b64a11a38e0e824adc6ad2679253621883ea926b109c944493182ce00f40b2492f808200fc0b449258f9a18ac2bf448b8716122a48ec58d0ad25062481c0d5027d240601e90e8917707242e892fe8f37151c3cd84ee8a5f14bcaed48a18986484243bcff107723faa431c863040207dc78f48639e2607ec788484185fe00323f3c67b290d1f8691585908f6b0dec1f843958bfa0e523cbc7971f9a07dc7cd479783fe08147b447738c5641e23b8c5670bba16423b7c18f25891b96332811d0dca1f723a4d00d1fb60bb478347139d620b92388d47b273e0c0a383c51b136d1c161788c6e8e0700a400d80f88e031c0407680f113311c064eb80eb16351b6e75586db09961344611416f82de37846e182251bb11bfe4fe80eb16810d76344869106b91b6e75586db18b51bb622c84188db73aac2628c2c8da330143018c728d6f061caa74615830e43da2ebc2b724f916a673281130232380a29fc64305bd14a69af82de890b1834231441b819242421f0c93f11410d5e89c82c285f3182c2c9429d89620a66236838b0a321212135c60d29c10966063807a84270c4487841fd8cf2192cad041e58c1a57220e8c64105b9068e07d938a83270c541b0416f82de3f4c1148f8282df08ac1138f74824f06140b14009896e130c5d04001801200040858924819b07dc0ce80331212074437f86c68183107c1d69114811f16b430e408981920d5a043c4350a9e14e2025c4770925003e42086da80132494014800f1b12012c0478009001e36241438d71010e0a0c6b9827d1aea07ec8c840878012003c6c480db1ad60a246bc82831ae60bb413e8d75186e05bc0558055010e0334014870322461bac093911e809700240078d89050e35c41418d73034609f46ba8c37051235e405580db1ad6037c06e80871922165c8e592cb1afa361c0fe81930e0a0792007c16f0012036c6b5805501be03740438c91001e35d413b82791ae635c404487030096165c88c81ff1b0e03042d48d7c818310b435b9154809702243818009001e35d413c8d7101b635ac13b8d73034605bc02a808705f245540608d7d00963a5a060c009015600a41d4408981b635ac004800f1aea09ec6bc82771ae60bb413c8d71034605bc0558087019a00a438086eb042604ac2f780c0801f24bc0fd8c37010e00a400b80270112108c21682f91b0235f42cb917d0ed20eac6bd8d871ffa003c36387230f6a0a648c185d6811330dc0b7800901b635ac02a80df01ba021c014912f0e4644140448d79053a35b2044c0ab012e0a046b981a31d2e02246be416f81b635ac0b78d6c8113000464882591b0e16a41d44009811200246bc419382f2021c066802905da1d24093c12b084a030627483f31afd022606d8d6b01ba02248b5831b004e098430a408f90b235f2044c0890182036c6b5817900aa037c06e80871922023c093841f083a35f46bf91cb0871049e01480dd01be022406d8d6b02f2015404389011ae203040478021003a000420d81931b0a1c1c18d80271b0246646ba81fb0c3a165c88c812683273244210842b1afa472c4ad86d0818300740108001015e030405684371b01022606d8d6b02f20c6c06e80cd003a008401380011b1209ac05780c1015a36042198435086235f46c28d7f09da02243b783e1024f09846b940898182360421a8d85086235fc27680890dda1e5c0938529032635b217cc42d08522842135cd8901b635ac0bc831b120235c402a80dd010e0334014802704c235cc0d182ed04d6084c2f78d7f05f2023c376812b09d2425c35042f98052007401080010836108c21683ed1b0235f49fe917c84d7015404380cd0e221c043769155025610b421484e91afa42b46bf426184424d8410d408d8b6e1912043c087011a1f9c6c4408d810e0984013808d044235cc1368862811b0084130801d010e00a400b802719220af404681f3047b16d4322408d84c2009c071808c82f74d84758830a811b0cf49b2947a810f09840148017003a00846b8827304e209941358d891af235d46b987731b0205ec6b68771057a0bfc17c823d1ade1a5c30e803303ee361429f808701be2472043c597011a021c648864523964b2c6be8d87076647b43898d7f07ea41ea3b8cd7104c209ac6b986f1804e08820bdcd7104d635cc1308027044209cc6c4843d1afe110c6c2801d0ee636041358d7304e235e406682eb05fe35ac276817b0de21dc475c8d7a8ee709cc6c48001086e24c23b4c3c722f91c7613e80ad0556110c96643a383f6001a1abc27d224d05b613e861c801744140f540018002002c6c083b91af500060058d810002108466140019ada000402a8d6b03062472000c00b1b0203041d189031ae205b40008d8703fe29548c5400186ae35f40008d890b5a35dc49a83c90fc103060608d6c8747165c1ab8d7d001636044818d7102da02a43b4871d074649641b38d7f1af601649468035126a447c36d875b03fe0e446bb8d870ae645d23b4c90314aa35c238ec597126a0d5c6be89031ae205b41e48d871af607fc01a86db00b2324a1abc00b1b02240c6b8816d083e28cc6b481890306062c6bc8d6b1b0a35b413880550a7e030488f808f0ed2446c8b587730766113c0008d891176165c6bd887720a61852005c94d146635a46b680b9030635ac02a818b1b0a240c6b882710016) (ReplayFast.packedGroup 6 0x385a48fc31700f2183412f48d9862e182c9fd48838a1a36b22d4c043003a004c2d4847f27d516a6021801d00264fac48f82bf11b24ffc02185a901ca24fc02280431c6e220c171906d0636488271bc045003a38dc16282af22c938de02280430e521d3476b491f857e38dc48f93f727ff135400253f7808a010c85c848ea7d703f49c54ed7a42e0b8a71bc0b311e21fbc71b8ed6a3c7136c00240dba3c6036c0c193489e2f3c5cb1b9054a7af0a048714f6ba54a4aa20d3c609034d18d67b582c50c5e18d49eb52578bc21364a81866e9b6b08141644a71a66e495c2f84a1d82d61a4420c414d94e228720a4c149029a052c7194149800205246da53df8bde3fba37ec6fd2b2a2f742ea8a768dfb2f9437e8a809b7b08946de4757880a00e41d6836901821d5c1c84d9f80a601646cf53d589f210ecaf046178bae1c4487b4423884609a430b53cd861e0c0a867c3db219d4f1e1488ae2a72f015c02980591ba145ce9cb89d6a23b4194249474186d205e6216911c825305e48b982ed0e821bac09453c5a73e14e26b4c6571ad14ece352961ea75f19149d3c47b08f200b29d0c60d0dd94e7e352869aa72f3b9c28e8bee939726f44e589bf1dce3e0a9c9c4b10986297a9c8c9fb0bfe27229c2cbb12b222eda98bd1bf01564c5a9bfc6a50aad3d267a485928be71a4434485fb067a52e42f9869aa6fb00fc0ee4c078a2a301a9bcc4bf09314dd65cc89bb032a2f629b8cb0117ca2d440878498a26b44d44e4851718194dae21e83eca417017c90540e1830a0bf4070534f812a02a423352f3a5e6197a9a6d15f05c92ae68148deb1fb640647c68f4715714d060e592f4a66b108c9e648219042000298bc0c908cd2f6e5e784b917b5373e02b80531b9d4c2e353832d032548fe9dc8517247d2f4e5e78bd3099e316a97fc6410b794bf603c860d28314bde18b89fca5df14b47a752e78686587a970ca110b854b2e23b80f8a51b123c31f94aea5171ca404252898cde12ac8b5525183221314b064aeb8cf219ec57552418c92266a91ac691269938ee078916a8e3f38ec89646b980d61c7c35c52298c8e4dd290ec34f22a61d343149378a4371a743d0851f2c09393e2618e888b9f173c3018e4ea42b19542e68660a40b177498b479d988a17fc5f740858f3a1d340cb808521bd47b62b382f8810b02142a351cb80b609528dac5ff162146ae01080f8a3230724978518f971e17fc5af518b8e0a4e626c2c12301e636128c4c1232ad644b229fc53f050a42e275bc3c71d6d000e0a68002a30703ac0768ae6a2eb14440a986f70de6430c86693a68e9f0d343a6874f0e521f5c914516ba70a3a22490c92101da03ac58e4b5996b2145c4ce51418cf644ca89ac5150a3a27d2898d41b168138e671c82071c51449e71c810f1d2944663208d748a8b0ac40e485449cfb3b740888e7ca18b19042e14d85a18a361288acb6b135603cc579427184e209b47ce4bad85d235d24d8c9b1175a063c4f9510999064ebc4fe507ba0f61402882c9f7166e30fca278c88a1d3047c92050e38c7a190c6c150918c8216f416b869aa11b195c5e848278a1a209a436c3e710d908d630082349d07143c741507f884655ca7b4c0271ed141d618a93c6a0a3182420c501d89aa567278fc0a71e3d3ff628d921c800705e40014909878224226bfc0c91afd3fce35685569fa714ec3824fcd819246d2251c05b2311125e21884a28333125c0cc4c238d4a308a41ec053107905160c181449f4f4ecc2f54f9b867e585a7c1c64b2435188633c86208dc30eb43704f7d862257c27bdc2bb2ba915162fe85449ef319349024f738c8e48527b5c64b287d3da600b95dc9ebf1804aae4f598c0a4df27a0c60527a93c7e19a930a9e231344a794f0794aa567a774c30d29cd3b8629b94629dbf0ae4a474edb8a365142761c6ad269d1ade27e86b69d5f01048714eaba4be03ea484c033040a2422753c2ff012a025caf48f7301aa22c236fc1810dbd3a6e9c9939120a13a5e4a1901c9d0f135c35485529ceb03dc07a8ec09ccb182422c8410936306440cb89b09cbb13449e290ee9c9f191c3e692110f56189499a4e47a9c238c630693589c4f190ca6f84fb274138862b985e49c2f44c47624e1383563822315d2110cbe18ac9a04e1189b2497a701cf590cda3cfa0ddc1ef037537fe26b84909bf3135c08580d301be1242254c4a90cbd3786a5d82b7067a4faa6ecc511024654d26ddc60d212536b623792e7151e13c26d4c567295d364607692b2820f18349114105820e0414885488d8ca222326c6c51b01da4dc42434d8986861a6a6c3c5db12453616079851b02a535ee2c092fd1af5360630483e7082d35fe21b84668477019428e9075047535f60e181c5166d2f26324864b17912f162b7822094ab134c25f84cb1789223e52a888f1b1d35ee15882c69af3145ca534d77a8c2499a6bac2df05c20a144854d739e4204447534d718c9648ca6b7c647226935b60e487ce8ebb00e41c7875d00d11f3e32687cf0d0a1eb439891ab0b0135ae289864d27bd35a625b92ee998707442de4caf896e3b12649c4ad05313246ab48bcb070e2fba61bc0f729c530b62368657256518de2af86590c6d16161588584984714c45d0c6190d312e5e353835e828704f40a181870a012956031888f1d3608ac7574a3380c6)) (q (ReplayFast.packedGroup 6 0x1461b47e1800a1f82760c0051d81432e002911281130014044471d800a1c72842c00525d1420600295d8a0df00149154873800a21ca6fbc0051bed3a8e0028ea2a0cb0014a0f4c3d800a30f2827c0052c4d4116002960a9efb00147be4fd1800a53fa79bc0052bbd3cae002944a9e170014ae94ead800a56e274ec00527f90af600282bc9d1b0014a7c4e7f800a49fa71dc005251d38de00291f49c2f00148cc40ad800a02b2649c00520dd00b6002802c9793001483244ef97962e6427783370d46193c14e8bdd1376146c58080f31792041c5568bd1039632469dd9284979313bc5ee8c9113762c0407980fb031e38b2277c3370d46193c14e8bc9057e13bc7238bb917ba19746498bc09ae335b451e44ef853a0cdc5ee864f0d46391c5e08be309de2f5c29693892a1256da5efc529297526e62908e16866f2f4419b8bdd17be2f344dc4bdf8a262f624dcc33709822f9432b82bf28722c0232ec60317810cde14e8bdd066e2f445e686a513721974296943c97b7181455649b997ca195c25882bf287244c49084337800a1a9414e8311066e391c31e8fd12b065394a2584e310031a942ad4337853a0cdc296958d10024e2219bcbd11e6611b419b8bdd19223c1c15f92ae866f143428c8bbc858f14b43fa95b50a090a765e582c7053a35c44dc833716a22f642898bde866f4bb419b49b997922f6c71b89b917ba2f644dd82bf160203cc5e8846d095a2f3491949b98a36144c4dc4e3797b635c45a8829d0d46193c3588bdd17b22ab43028513057e4d045804bdb853a0b1c2968f4f063635c4351864f16a22e645e88bdb13761ac45568b0124de28f25edc51b17b5388e8ec85049ae32d446b88bca99272f643e6877f19262f426b8cbc10a322f7e5e88bdba5ae2c025e9c8990ab10a7614e8be497871834851429d97ba0b1c5e5829d0d4e2f0c29685350a6e2f649f88bd10a26195c19986fd000a23d415f92110c0a2ab4189913c853b2f2c14e8bdd058e2f0c28f852d17a211b432b86fd17b2144c9f882bf0cbe4844a0b860526ea2ab418b8079244d2f0e84686fd17960b1c5ee829d17862f6428993f1057e48445e6c5fd17c52f0e00288f50ff63d3c14483452896581a538c2bf2265211630891f8853b2f2c5ee8bc9057e2f045f288450a321f343bf829d17a1266e0028c231bed249e3069412866f001429694ad281a0cdca2595f491cb088470482810d351c1e18b80792c4605a41ec94c08cbb143438342c79796249c472865d17ba2f5c5a8899b155a143458082b101e2072c163872f0f064a145e8499b8d46193c189860d0d6246844dd925117b1249e5e588e50d46249c2e28b5117ae2c040789288924f239432e8b51124e2f5c2868bdd155a2c0430281cb057e1f3a493cbd70d46193c3588b99160226ec0c78d8491cb2f2c5f28b5117ae2c042658e3a9127183403c825c8cbb19745e04781800a2e5c19b962706c919765eb8bdd0cba2f8c5e584ef87b6143c1c5846f1126171441d84ab1cfe1e043bd87bf219a17c4aa184ee91270e2c1ed8e8d2a8629c232ecbc117963ccc5e482bf16a22f745eb8be317ca15841ed846f07161464957899b101a4e8c32e908090cb413c82284ed1e1521163018bdc907f00f42494829979a2f0c5ef482389ae083a409c52d0d4a50f2400c47926d61fee29692788e432f6c5e942bf8cee2f8a107c52d26fd067e07884c525160b12051c005270e48f410b93a6814319e4842409381f203ec06c848e808f0bfc0a04037806e08a40cf8067227e083a022c0c9230d010e51a810a800b001402382e71d39007e311862d256500762368d70800b001441f40138d5a0c541b24005857e001402387210086028c04982a70d5a004c6fd882880270074072881301ca011400f801303ae028c04982a7102e171402386ad062a064c0b288631126249c18d8329023e045c26a8845219658e200ec0a301260a9c02386ad1bf6007c00981d7003a1fec07c8801038638da021c047008a010c05090a10c7a0ccc17240a1808e0c4c39080a1003a004c2fd860b10ca0904127934710462efc0b380fd2bee4c02411c82910463c8c4004865808e1ab443288e51bf70ccc0c94927808a218c021892b014a382c0fa892691cb011430680470142024c00e801300fa09549a493c890cb011c1898013003e47a4472472190ca3ab4009801d028e03e40218f2b0e4237ec0888e229e5703ac44947218026011c00e814701f2024c022872100fa183485081f7196d1c86023801d028e028402280430e4204f415b832905c91c86009801d028e03e402287209d4b1944752472183ee1c82756c865003e004c8f4804703ba3a9630590a09d3b4dbc0234e3d8cf235ba432c0a301260a9c0a3801d0026007c0eb80f910ca38dc409c8051025219644981c310c938de0228e3d03f63902417c653234116a626d8672808f16a402391431d3a38dc41f81fb270220ba71bce371d593a7600f82bf002607740238e9d0b5138de15f80470b52007c7958ea51c6d3cae9c0883f008a3c7608d88629d4b47bc74ec5e105d123c674281131e6d20be41f8045105e044c7c081f71f4920be02280431d3a07dc75240b3905e3c740fb8f2a808f16a405988f1008e0ba48f183d29d970c44765522188da122276bc60b212538de02188909b5b19e4b12493f896e) (q (ReplayFast.packedGroup 6 0x2f3486c49b5884e05c41078b5113762c045eb937f031e03ac091851f22e91a7e0919070893f144428e8bbc884f2e6414e842717ba1a7c35188f309ae05c432484ab057e112c9ba849f17b123ce2fd8bdb108b0c3c878469f8d3e13923e1cbd90a2e2f9437e8a708d3f112c5ee842709560a7432982bf0d4a2f945e882f120da063c3ea87df0f761d4c1a6831b0f86521c2888bd70a5a489434f884517c51f0e2fd922317b51e4628789b4889705c44dd4427895605c414e842709ae2f745cc89bb0d462d445ec8b01147a145c8c88084884f12ac37e8bdd16a22f9433287d50e522c043958a3c8837194caa6841088134c2c196938308362314096904e82e305c4204829d0ca61a9c7238171062a0a7432986a70d26183c2048171062a0a7432986a70d264c2c12094b88837093c985440982e2102420d8672814b029478d81131d01106e2048171053a109c49383150d4e194c26b879101ee12348908aad0896231408f88f30d6e104c20d819306ca0c6c33682d1102e1f0a479d2cd02e11f0e51d8a131446072c3e1444b82e2102418a8427124e1a9c037844b06ca47741af444b853a05c4204842700de1e44493865301ee123489083150d4e112c50190e088970b44336835308951ebe1588f5e8f0300343d7444b902e28f2213c40902e219cc14e817108121e4418a92d301ea1a9c3298693091a112c46288f306ca0d7caf484270a6a1e043074427884e0a8430748f382e20b9c204444b853a1e4407b8171062a194c353844b0d250fee4798a9707f60fdc6f14a97a02210146f348f39bd240941ff90128f2310240b88315053a124c239847702ca0034af4940c889749c46fd44278d4e194ca528df72a1218643d790c121a510260b8829d0d4e109c22580f50f22102423988f28f5f1ebc34e4409853a05c4213844b01ea1024a834791853a05c421383150ca61a9c5e1806f0f221a6c501d1b306c11e46199817088130c5432986a70d261e4446284092bd243dc452c5330d391026296960708124892449d5e921ee14cc7a74791a5f601bc20795f50a6214ccb0480ac88970c5432986a70d26541418a8bbf02ca103c249800d2be9109e14e817108960a743c88473084d1e4614e879101ea05c43538893114a23ce46295e9001a1a72452c29d02e20c5432986a70d26093c6fd4893853a109e21395068f5f4894af44791884e541414e442782e20a74213844a8cbb43dc462444b862a194c353954a884f0a740b886a7062a194c2138692888f14c429983351d59109e97d8333259a4ccc2988533209d05c60b88b98834b0c4415b833d2b0656043b64171884e2f6414e865302e206943518e47114a2f72213c171053a069435182130ca6208c26b8bdd17a22f5c9bf8e470a3e2f045f185611d061e443df85f2872b193484141a582e253845cc822302e20c4414e82bf17ba2f943248b0111262f642688197088e0fd419e94bb29723b2c08f820917ae2f345f1850b1e4636c41ca87af0fe2368c989842704ea0692223c64911e60afc32e8bc11e4614543d787f11b464c4c133844b088e060487e48938622194c15f86a52342224c1788e3117a217ec5eb8bc1097e143ca4348f781ca49aa284c2b7067a52ec9af850891cf12fc5dd489388e656320b8cb9911262f740b886a3053a194c5a88b0117b2065c45286b1155a072c89587290e9a451c51e48a58c921a8c15f865d17822f4428a84b90f460212449cb9902e20a7426b882317ba1a8c44985310a6637e4580933b10f628f445281c9155a076415280a505223c4a452d42d1d59224e26b937e90f70d0c9d9479f8a161e7a0b8c6fd02e21c8443d829d092a03945a88be509322c0243dc17109c91fde83b8b3c89df0c5c4494371a33a095a139d35f02c905c637e829d0d4a3e34072827302e213bc29980f50d360dc43a4c2872b350dc614e84ef1f1a039413981710bd614b429980f521ee042c2988ead05d20b8c806907d06e21d245a143719e860d241528ff484e703fc45288f711ce4de443d41718dfa2f7427785330a6214b41a18ead17b602b434b829d1f1a03d407b80e50d4a194c2f581710c8612345e48a110ab6521479580c72bc2087413981bd26ce0b4455c427397b6280c1398f4b17c909ce581912915fd05c62998531068602b4057852d1d5a1a5c87b829d0216194c4608e1b0fee0b5c16592ff1e163d0c7db8ebf206646941b3817104e60dc40bc90228fef0a7432986450aba4fe499587f70956123a3fbcafb16a6072c54b8aaf0fee2aaa57dc2bf16062bec57e850f22653e362778533053a0ba42f586fd0ca63d0c249863f0086044475f4a858c7e190c9704a03955e1f2454244ef8d4a1a742778317230e05842f586fd05d207641528ff51bd63e34100822b1405461e2f586fd05d2399c08a8f4289df0a7435286530d2613bc2f586fd230e0ba407a810b1d7e4dfc2559370a30f0a7435286530d2613bca7883430d32439c8a1c4370ab12d4e3a18b531af62c0a873c55921ce02b2277c18517a615642078ebc866f06140b2429d853a13bc19b913f85ce53aa19bc3371795447619686a729be550434d46bfa6ae1afc6574e179fe620042998e168dc7195c6b7449f8dc654bc24f4081818a0202002c005223944f6002920aa26300149d75113800a4e9a757c0051d5d39d60028e74986f) (ReplayFast.packedGroup 6 0x17142c883cd0ad2469c9bf412b9916293c0958f791ee61d4c1a5820314b229f433b946f1f06298a915cc390b8a08c432d9200a44f23cc8fc920b814e010a900c5910b2a1904344869111e61a6c13e828722ba0b728fcc8f323f21a6a5a5c67b0cee2d2a8fcc28705c92ece51b85cd1765322e60c85cd0581306664585ff18311f8607a80f70fc13bf62b385c52a2e163477e8354989b2fe428a850f18aa4a0462651f58d5a42228f7d1ef2a3630ea8f7c5132a39478e5888b3d07b62cb28eec5191809445e88b85d517c62d441068aaca22f445c50651d994b212c45334bbb8ec614644ae46bf949e2eec35f5189aa4a07440d34d75a2ee0d820e8c6410c7e19446ba80d30216029c0c481d08d7f29cc50f8a590d7e299a8aac1f304f2095a87ec6910d120d7a63ed0630b9a310c2898c7ca1df09e48e94bbb8b9a2cec6218bbb18f9418e539851314b12f868318a0c95bb322c3008adc8b97172c51e85cd17c1172e2ea85cb14f541b69c9906c9af717ec7bc4c39a96208c21aac65101fe35ea1a8c35106a930962b385c50b1930262218558974f1714afd865101fe163431f8d7a97470edc55f4aff81ea124a52fd35f15fd04ae52f812b0a2614542e68a4094bf2e8c8c485190b9a3022527ca5f149e12dc5d14a5f898612c462a85cd14bd07462b581f303a12e8e61c85cd14a5293e61385cd149d2d965b084b716c900260048ba709622e8a5f5d4b91d6236c2452d0c12b851f9e1a288a48daf12fc2658c248257144c28a8bea819f134486b87df0ea61f743d087d50dea1f5c0cb86470a2e43bc2a69153069a1084061818104ce43f436b91550c0e019490086eb0fce36b40ac80cf025546ce301963c910f143c2b08886a33b4a9494f8256960719ec581443b9d9e10ec7635199862a04bc498807f11893b1e2398ec6a3232f2432251898a26146452351878a1e273a8b7c65b09c91c4e857934727d21c4a894c2dd05be07c40849194a243194c2398644a1a7048c4065083873641de3298bc9210141b652784b714a540ce1a180aca0270ce419d80aca01b01dca0c4529856e14a275dc1111d753ede23a848e9f1b0adc95485298a5205ea7a5c25726fa096a78dd3511b5a273a6bdceaf09252d0e28d95188ba30e742e04579a6be45ba219c433142108c632d82310b8d1226649880084632d0c2bc85d10cb603fc37e82310912296426a8d718d5a21ec96685330aeb324c2ad448996861744533865b24d212fc24442319686196c37e857924d21744533906d0faa1ca43e984bf05e2196c24482e914b213542ba8a2b1ae225b46bd82310a2229ba6b8c2b709aa03fc1888f1b03e235c278dc0ff1ece0b8473a82728d6721ec6b845758c8e4c143598574891311b407886571d8a1f543be84890af650822bad12b0aea534a2bcc65b0af2171a789d2cd088648e24dcc50b137115e65a185d10cb63c4c7408a7314ce145c32b9269046303ac118857928413c4e5a185d10cb629cc4b68a671e363c4c52c92690ba212dc32b90d70faa1eec3e986470d4e284c53e85610be647545154f1b9686174453984b70cae196c07f938520da065c3ee87a10e4a29bc78d8a590ca611cc92480e51cea49a432282af260d3c6e5a185d114e63c4e32d84b7177649a2765d22d1e153a0626884bf18b1386e2388db48477181c11d4de7a09e0d826dac511231136c635282b7067a50f4172853326be042c185802726c9368e28d923a9b23146c28689e69af71354755924c998709ec13e8cc29687196c2e380ff168621ec63086570cb61bf46b8852b09aa31cc61f8663166d35c635288010aae2f6e2998c928a5714b4b038f4f068a324a1f4c52b0a024b7cafa83e928892d0e5a18c7a979b4d7c1724bc183de16fa5dec44321092d0e59b8a771686318432b84b7177a32bc5c587d505624c1439480e529a22b645c5867b24d63054799936c977b0c44a5d811f026a1b646394bbb8a2651a25c4c61b0c3202b25a1cc7b14ee27dc28b8b43166e2e248a790af023e03ac0c881530dee430c6da4b8996860adc5c483290a5242ba5c4c9f7166e29dc5d8819509a203ac715921d0f8e080c78a4b53a8ae4d825a1cc7b13ee2e2c59b82b118c2195cb084b038cee2e2257fc0d305511e468488644893f127c3c889b695fb132c6c844a58bfa129257dc317157301e40b34aaf8d5a064a17bc20d05ed087e950821e95570adc0c5818702f60b9254bd3e905c929c6196830d259a48e485f93469427194c84442f787b611c409182f709e926e625b89b88d6711ac3594427a67e13d214ec20d2ac505c62138a1302e22f744dd8b01053a03ac1738333124653ac5cb85c516a20c4c55681cb1af615845f14a13884e05c450989bb0a2e14445ec8bd7147714b49664a2381ca5352509cbdd053a05c45f289bb14262c0214ec42717b60c4c14e4a13846226d625f8bd091e7383434d47c38f4e1ee4ab1429d884e1a9c14e844b8bf643c2213c9b5084e05c414e82bf08961a8c41d85c50f862f745ec89bb11e6145c6b88b008f87109c225883b136a0a7435185e7056e0cf4a1e869b0a6616bc6fc82e4889705c42258bdd13762f945ec84d1179a1f0a225c29d136a109c352820f08962f744798be516022f445eb80eb097e14449de49b5973205c415f89b516a22f745ec89bb1602145c15880eb1407)))) (q (q (ReplayFast.packedGroup 6 0x2bf657e913281c3190c07087f48b8338242e047ff8ffe44ca8c8cf5d069240ea610cec1232127364e68511184138ee1a0833f1c7548ce1a08ddf0d392bf6095867b0c4618b433b89a915fa2da2601c12b226527ae60189eb0a1e271a601c5110a3a300a4f9d4a913e61474605522b865a23ca913cbbf01aa2312900c1352006551c01380d72911387ea9e83d088f315b41cd84791c3d466604a9198942b28542878a1aa3cf1a243458256a3bb14348ee51879296492c4a242ad84960ab28b9c5890f4527169d58c448bab271428e85d4a2ab186c2de5117898631fc2ff8c0ca22b182493050b99dce42e428e8be78a222f9a87ec50b1385263687e898d0a32262a87ec51b0a3a2c1285dd0bb13aa14644e350bb8a3614745f650b98cfe3b9c8c389caa153479c1b0507b8a3a27da7f3c4bf16493f665398f73896e299a77ec4d118fd3b4e2688c7a9d1b3a344eb851718753a36289851b13e9315e62b8c44984b2ccc2618b1a83f307e45f7851d13ad301e0208494980303e40024ba78316062434e4137861e00a400b8c3d1d1a085409b80ac962b500429c4aff8cf619dc5144a478c7e2bfc83749afa86e0f4a34fc46f0d3d26b6a908b150a322c2a4aec9af0a3614644d646df980e291c28b895c885f10bc36f49f3a95227ca524ca490a3a25aa5d1c11f1019130632d84c09627183487849e793ce272428789ec93cf14742888c0481c314b40708f4e938b279c28789c48bab144460045cb8ca218248d045898cf619dc5c7434b838628f2118cbe30c022ab20fcc51b0a322722095c12b0462196c07f85c503f20d2c305889b0b2a1634af581d50c7e41bc2c483330b95162631f849303a2034c17483558d4e47e21a5c2310256196c2ea834b0b120ccc1a18345253e47dc87c82e9021642e41aa45898baa19448fb90f916261a242c492270c860d52589c5d523ee2e9a1a5c65b046204ac0fc85d50ca2159c8fb834b1dfa0ccc1a2864305d2010c8b2912527150d2e44d94c70baa03fc2e291f716263bf402094810c8620141a545d58b8a545c9008591066618fc2e5c2e903a2124a0fcc23103f2182c61285ca83f308c4769812b0b9630948fb8efd0c86194432d85c50ace43e4a659125092a13946118a1108e61a4475894b9112607bc0eb803f02d654940fc849f0baa2e8a0fcc2310256172c61286911da617142b390f92996449424a865b09ca308c8fb8efd0c8619445088ed10c223ac4a5c84ab2a4a52ac0de81f897472e8c4b64ed3846252c42e54a9b8cf619dc54d4dd5a12e1a62645c63f0a5a41ec3fd4c398a32143c55e488d862e22323c8c6570caa2c8a3abd2531d791afe42c91a70d31173695291548a5719545fc434b8d121a7434d86190a7202540c5846505ca21ac1e8412b8b9a08c4095834b0d7e172c328879101fe1d5c1a1852b1baa35ec352888d062e30e22e6c6bf29fa1d5c1a280ff06860d2c2e58c93025606f411885cd1af6322c7bc84ab100135ee3058651234209449d045cd8d7e53f41a58791025606f411886511baa173410784ab1ef11afe3c88757066604ac11886510cb617142b388310d7d35c688a82c898fb01c420a46bf81fe43e40eb8f0b03520ba47a9434b8d7e17141188ed320d21e4409581bd046203fc2e291f720de0d2ca7e8c7d1ae10d2e095879103ae06a407f823123ee41bc87c8757067a06f42e294cb298e52ac1a547918eae0d141a1812b037a08c407f85c5003607543c885cb29fa173485484ab1ef231f43528c9307a2469c2ac4791846217140958757067a06f432885670b1a54942fd868906961e442558d7a8f23006c00b85c5041e4dfc34b847d0f2135ee3ab8343068a03fc09581bd06660cf411881d50b8a159ca92858d0bf60d2c61180ad003242ec152803f0cb60ba46bd8c93019535ee32d84e3222e3f626b8cd7b0b190d2e323906906962bc48f787a315bb1f547628b248eaf04ac11886510cb617143ab94fd15ba35c43528f4f0a5a1a6c6ea860b281e57acae882dd21460ba26ead1f721f2075c23e81ae9ae31d5c35f4bbba69a4b3256ec5cb037a08c42e2801b03aa42a42e68add1e9e469c2a783d095bb12ac63e8f788b9b2b742e68be08eaf04ac11880ff0b8a159c3ab8bba925f413c18983608eaf1d5c352869b0c223d3c29687e710f608c42b3812b037a196c2e28019002e075410d858d2a4a185c2fd8691125e52ec61c8d712b3621ac0fc84ab07a63c1a6b8c12b046207542e285670b1a1a443ab86a50fce3d3c296801710f61a6c00c821b0c2e24bca5d95251872194400d847d0c8a17ec30880ff037a43f416694cb1ae212ac0fc4c399dce45ca3abc2310ace04ac32d80ff0b8a41a4270875717772c4c2c64bb381be0b7a589c6890c161a748fb90f903ae3c2c0f7934c8eaf08c42b385970cb6171400b801b007e07542c695250d121a4434d961f0c324834a5c875707ae0f4c94e846506c221ac04a959a8eaf08c42b984610742445c7ee8dd51fce1d5c7ef4a63a36a2cf2527c65716250d2e83491ef1ef1080e01f804102d507e63238f79167a2bc4a4386250cae4aec574820d151504ae91583330cb608c461c85cb0b8a53f4717831b176604ac174834501fe0d0c64986510b221654101863f0c8215ac0e886910c1612ac5d6950f054a4d7c0fc8a5902ca03c45dd93e48407) (ReplayFast.packedGroup 6 0x558456953c7a78e2a02254c6570951512e74e8418a03f407c53e535d80be016c048809d26b9510e053834511e550fe0958afca85f14fc0f9542d868a40caa10c54f1e560d0c7a7541f868a0424172428b86860a2aa0dc241155d29d67ec8a69097229d24bac97712f642cc4ba53c7a78e2eda2e8c6190ba11f0e3e19324855b00fc1564a45948a559aa07d40f14ed4a8695088e4866b1a9c19a961e87030e04137541781ca3c6aa07c60314953c6e9248f1aa52b28343038a4a948b142c28a8a449b233644288851b14a12a6633c867b15313fee78f9294929b11644a64ff99ff23fea20acf2b0829502664785fd1911435686a931aa8034d5420b53ffa0460ec480c53fd851a510a4f7d4ad0c3920a64f788288c430f6c31053f985be4fde8af869c990b135c3f7414f829e321400049019202156a5c8c67b0cee2e429f8c6dd03c21a6a9f5c4e3041d4fa60a08185030e1a72742c5372bb5039e0738e29021e3a1285dcc7b0c063032773d419007a096403d841101324fe25f3d0bb1dce1f543eb8be69c7f208471f497f832e25fa62ec6570caa31729a4c64726914e8e312904c957b4e8c28d850d13d925f64be851b0a222af29a4c7d711021f325b8d34908212d965b284b109862dc29efc6790cf612fc5b7497d92f214344be53d7970e144c5b553c9831e054a4bfc18f12fd17069db85c0a77b14bc0565039ab4a56a2447c10f111d0f8e1f18ae2a06b40d41dd9038a06f143428d89daa06b40d41da90368c57188c31553ab8c0a261a98ad3152226140a03fc07f02d542a68548f3a80ff01fc04a90f6a64f190c9d551279912180c60f49efa24e4c9c62049d993de30d428889d8a64f0e141c48c16a24f0e1c1c48bf0a1530ec479e505d8a222ffe28b8bfea09b1924a175039876240e25bec6790cf62df21f1c60519110df61f1837c97eb12fc2688bf491c3360c12a43fb80c2016c1fd88e09fef3fdc9934f818ab6155c064843508c5383e0fb8fc68787449c08a81111c1d0efe1df83c31f01000e8048f0f1fd240ec73d80031be93fe61dc83b31ff10efe7c083bb077e412a823c41124b2082a80fc5fd14ed3b265398449149536de7a681111d9136566ca81111b6d403e2b381d09f033e041dc83bd20b92f3e82290a88e432f3c3904c5b891e52845e44bcf979e316a7e5d00f203d3f0e7e18fca9f4b3d740888ed89f0341341e090469ecb3d940fb81fb1f013d967d282011ec94eee2dc92969f0f3e1c1d98f888ed3471c3b44ff783f63f3c9ef8ff69fdb3fb41d88fea9f8707ec8044fc19f820ec47e1509f99ca3cac3074f17a38e427c508420b84163c5a7c7c4ab07760ed46f982011f1d2b2e25e8acaa3af10d42ab50598192475a74bce971286416262dc4cf097a316a9d9c60921e14ebe2308e9aa75719041be53a7a34a4a5ca52501fa03e40524f7c51b0a1a27ba80fc3b1203d4e8e619851113ad47768ee9592948f528452353a197e614444df4f1b9e3605fa3c0c4770f01279628a850f0a3a279278dd4a10c124c64a0c803f000a4ab403d8099018e0fcc85b4be79e362f9c4de4b0992f214745584991932214745845211a4221474287897ca42325dc2888ab296af2d5c28e850f13452d5e5ab85111339388e32b8fd30a22143c4df413d8fce204c29687fb1c4610f41f682c7005204f26c8c9630a1a257a617c7bb2a7617c24e9cd91185e14444e949c38a22143c4e1486d856e21b478551fda4ee3b0484046ef923e13bc13b8d82885347f4ab1836b08521bba833c657096e4842234c4cd2b9a11a4833539388b223aa9c4c43908214e069c0962ca70f26140798ac0924b19843ea87d70f5224929c2c17f255a4e060ea8004a6eb15742c9470781ca1c1a9b8c05f00b60972954c56125524c9285cc60122653c6e2ff8f1a8e1f1a0c85c426fa49617c48fe826f0e1d0bee70482fb0d354dbe28a89e4a1d3180454849919316143c4c84aedac0a43a49dc4ae795ce144c576536793321444596535781c219129a4c439079d4d0633b8561299a1ad2947c677251d4cfe33b864728694cee3049309a61238ba99ac0eb04020b22999c1bd01ca05fa551c19115454cae4a0920310494c4e0c79288a60f0a4456452ff879617aa97acf692b1d4ba612e940904bd4b8630092b2a5bf03dc07a906ea57705fca5780f701ea528483752b38a2e44ca957c67722652a0ea3a880f038a2a0a550c5ff15414aa60de857ea53b11b43e5528f8c02493a945c11f277143f65e4821726cd270687e89c0a51326cc0cb89f4a5030e941ba848e826f008409b4cc384f2330a555c33b155549fe32694d281474c5405147738c461dca3cfc4b70f3d49e6356855a808f06140234f6980523da23f3c6a50fcd367e02a8d9e85f70bec9eb51d58c9a475261bc48d186d42fe17f90be845f19341174dd98cf63762938c6772575249632489248917180c245479b8a161e6a450c5131141023e220808ea4c309a499a4f9b814e3e6a370c0b70dc12476304891c8c6f192431b47738cfa1dca519c28d1465066e05f819aa3870f048e141778a1e05da18ec1fb063930f633d92f496c353d461e457f89de5664b11456386fe158c2bf4b098a222c222c7c6090b1d132e26584bf16c1494684c8410a477006c806401f825644cc00f8c3088770c6c96241019d8e0fb405481010875)) (q (ReplayFast.packedGroup 6 0x581c1a191e48b9b457c2ab4579856e2f34182437186e21732295c4e315a5127ea558491a3ba44ca080cb5f0a1e2e02067d1d70ab5007e00f81010956497c08084910a56033c0959135093d14ae33c8677284e31b224fcd6f0cae319a248c101019e007c040812b0ca2196c35287e7027a07449ef8491100a4c0406c80f90fd20ba43219165003250ba248c491093e35bc32b852a8923191c24886610c4e195c32a8fd313be2dd48698c648923191c3eb8bd51b5a26da080c0cf003e04ac33285790fc2040424847e18af204ac33280cf003e020432d89a109231f8424849a1856e19444d091208fc3191c3f08aa7167a27cc4d8d4db24911f863eb905d1b5a31da2bcc0cf0256194435287e7027a074444087e083a30adc19e869b23f215e402140cf803e074434185fb003e020409586650faa1bd4a558a63183219545bb85930c82033c5aa833d26c258b408f80e527224f245cf40cf8cca1f743d087d50e5217fc4d8939118fe2ed44a583ab22764cd40674b779832195453194ab0bf61944352922316ab4e44b09918e95a717a41749030892354c4323866522662b4c3ea41d18956020432d85fb0b2618fc24882e903a12a9e33b9488936317fc5f18c7f136257324d0c59f26be2682550cb9d15422a9a569cd5b1381268617484e68f3b0c3c19e8f6b2971007e095865b003e26843ce8b230cee31124d0c9bf13a11a7e33d867716d1007e5dc812b0cb62d545bb869f0cb62d5404789a1003e195c09e8ad322664f8c33d867713512dde187833d2972085447986a520d2196c5aa808f16ee2e6c33b8f8297372cf49f189fa96ef4abc7224b55973626fe09e870e8d3f12c434f8b230cf619dc5bb469f8962445c5aa813d137e1c9c39890cd0fbe198432a8fd318ca277c34f8bf8937f39342ff8b072c3a26fa726cb3d2c3a27824d0d1411341319e32a8c669c8b2cf49f189e096ab2d542ff8b769beb11b493f4d5388e249fa4d0c9a127c62ba2047c683011d309e07d8677132e32fa5f3c6470cca2f9c00f4bb982562ee44e894ab1646188c31786770cc22cf43ea93990e524e1ca688a6512da368c52b4bb9825604f4a55865b0e1e556c591cd6f0cae195459189df291e309a00fc01f226619e433b8b2b27a230c206dc6470cc22f9c6b7408181021dc406d4b5989aa15d249ec63f25be124a06dc33320ca036c18a86a706c1036e19980da89cf18fc88c43318d4e4b3478994430a71036e04080db0ee20cc43539239259a3c4ca2188f305064d1c080853881b70cc4834833113a2020427385670bba481477185fb01b650fa273c3310d4e48e478989d102da18741418361268e0c4c5ac433181021ab427384ab127a0cbc1988bb9100a4c0423b8df4927b139c25586ad01022ee4980877124be18fc17c8d53010224f45dcd5a509cf1ab404084e709aa2014980847717720cbc1988df581f200542ba4bb98102139c980863f05f2135492f87710d5a2ee46a9d18522ee05b49e2962097730204273893da60218fc2c986911279139e04084e724723c4c13e87710c39139e273860b0626518c12b8bb92bc615ac2c94bb9862624f6356836089cf1ab432d94ab066604f41b0830d0e1e50fa040c9b50ca2196c8648081062a1a9c199923904fa139c76b8e0d054e45dc82c94e1043a03145cb861708e6581ca8344e78ca224f427348739e2642bc096887289cf0204864923904fa196c6fa8d7f02560a9c06286650faa52ac32d84e72472191c5df940329923a6c6a98bb90f4537d63538f80918b03dc0b54617862a0d4c462816b01ea185a066c4e30ab5020673d856705f20202047c79d2a32298a040ce7b0ace4324095865101b60ccc91c92cd066a147c15380950102545c2d781010cca1f54394878d00860b9432182af09260394162899123c62c94a498b2c8103432473d9059010252c491c833501b657bc09585730cb603ec2738df5011e16bc380936f1c8a396473b8e4d1ce208a41d980cc9e93570c7a454b18ca239ec2b387e70cb603ec27180431c1539ee83290c89beb03ec7f48f991bea39ec114888a9f03138c7c050658d4e0ccc91c827d1c1937ee24a80f720c91d2ea55874a8fff1a9c6fd474ba5a21d2c3ff50c98d4e0ccc32d90c928151f864f3913283770ae40dd421d9d62087436e821f01562a1206dc2b706524d1c8578eb101b60b922c8c5e90b2218fc3f084928203040492442e3ab82457c171465da44e1972473c4d311cd52a61998b96a94f53845788a87166658f458852dd8d4e284a536c67714d92ad655a85150a162aca744ca730a2a292a569caf1135a35ba55dc2f925be58b254dd4e1153652ac3238ad325ba2aea55acacd1b5a2ad2547d515151e3a229f1c0f325b24f8c32f548f81e648a2959c4c32565522689a9132a8eb182c32890a2a8df2c7c091898e82031c0c080546996363a2459654638c1619444ad536f81f61c0400053518cb61c3a82ec7d71b5a1f5433b935126de1e8a24fd3a10976127a4dbc9b70976276a5eac7d70faa191c6d6935117aa12ec6274d5baa6241743d149b589a626d26a9c2bf1aa60ecc6ad54618a6602b2a2bc18701590dc695281ed06e12a5e54b9360a8a34a94a944b59a95650fa2c8c5e90b2126964d28b5896bb2d7454e544f84160f440b8407f82ca05ac01f807e83cb46fc27f81e4a89b) (q (ReplayFast.packedGroup 6 0x35bc9b086270cae1c145d18a64901b2b1c56686571c790f36301812b167a19dc6b782f78cae2c92179c49d05e61474287851913a2204c4e742f385e604ac30191031e461274357838b07c228141e68a570cee0bda1e6c2b7067a4f3410a9361277e04ac3f386a51026324c09f869b17ce30c454b802914c212ac59185af07990bce4c6860302560bcc357457793d61c14949449d825620342bb8a250a1e26943b989e524be12ac24e84988ee704ac09e8fd313d619842b08772944b15dc40686030256191c7918a7101ca49244408d6f0c4e195c5328a2512c2434c52e4a9b81d64de22bbc5770a3a143c28c89d1027a273a2bbc80d0256180c3e48f230c8e1abc1c585770d3e35bc3f291330f72295c8368a4f8c4e191c29d86a5027a1c141ed9455210d20360958b3d15e2293c4068993027a2642406c6030256191c6b791330c4e195c255925f15d22c7ca37880c949f180c4c692411ade0e2c5274a998ca62a624d2c65316ae269454cc47319164d5a17bc12b05ed288e301892594e2288c89946af8c8e249431286232581173e26685ce8b0b0e1c2c245cf8c06173a315c1cb0d5d173e2e783870c55269e4d38b3692ef2c2428c851b12ed29c691486230c5e4e62524c0f119210f862b983e093831a94b0d42fb93ca27020dbc1b705f5291615d941e837715bc0dd49c38a16270a20dd1210835286e2ee8e1e94330aec894470d8c921c32497c65318410246048892e884f1444213442f84ea10ba504c5fd1ad1281e1998bba90e729c4857465da5f6385a023cea7008d122e28c848a81b70204353812b01b60c549668a09143219745229093049e56f4040812b01b648e4504827d143219741508873062a4b345038a1b1e2614e2522cf131412020409580db14321974150923904fa196c4398315259a1a9c1998a0714364bac84281870316138436d8fa50b5e0b9415d954694373c4c97d87e71d59281e29b92e50e39197691c827d0256196c153860f22ee5384062865d25ba48e4353833325de422450384e10db616bc6b04a19a4722824789816c94131a9c199812b0326036a503c3330d4e3da4844863d17750bde836913281b7020417b8a19281e036c36f8a1515fe35bc32b8a6693e708f42bc40db81022864a0792cd0a3e3c4c19982f70d4e1f9c9778a09140e286c4408a450cc235bc4f980da948b191c31386571fa625846ec8a249433020450c8f331e462914966851f166639744cc4a4594324b3428f8f1306660bdc35380810fce4bbc5038f331e46286e3238aeb132235bc31386571fa62ba46ec898e94330bdc0408a0913e2285450c8a1b0c463b4c8994a1b960635ba50cd0bb259a147c72e89f6942b3c4c966833306261a9ca128aab1bcd2826966851f1e260ccc35387e725de17545038f331411282e0758db494132df43238d6f0c4e195c7e98b731bb22772503d425125d27ce3ea87d316ae29244dbc56123a9269e3018b1085ef020417b89a715ae26dc79189dfa20628324dbc993143e2b5c4db49a786660bdc04092ef15ae1c4c4d389df220648445038a990dc5277e17b833325de269c0408ad71e45269e0408ad713220fbc4ef8a190cae269a389c33325de1c4a4efc1c5152126de54881c507dd26b65048a07141619dc83349a7932238f450d42f781020bdc4d38a7701022b5c4f88b37171630f40e18ad8934f4b3491c865b061a4d1c85790bf0ca622b407d934509c232f217bc081166e04f43898b8b0562175456c8c87182a27dc63082f718e51c4e19982b70e2521564d38b6716e612c49f147738faa47543e94757a5f60fa49de4529a64a306a248c0811e650fee35682130652506c9a343ef8ee64e8c6b743e1870e05c2179c38b1635087614483608103007c8f6801f0ee226d400f83e10ee204ac33287d50e521f5c2b386510cb602041748529043a06eca5582a52a2e164c34882f311024d24248887b0fce308c1f7885513ce26b402e8015004a1d5c1d08e9707f526b61f789ad2bee26da4d6c5670ca2124c5e380e52b8630dc15782c50b5a2fa459e8ff7142921562b381bb204e3e2c80a848f092a48441fe847501ee215483b42f3803e0f843b8812b0cca1f5439a87290102159c32d82e90a5211cc890925f24920abc07282c509ca1fd4977811f06360bcc5794529856e0cf42948f6687c3007c3b88a550cb60204174801f2956159c095865109c634d489991ef0fce010c1f0474b9d9228f22c8c3112915097661c8ab10a1a2aca0e8c3112971007e00f81d1062e182c040865b0b220be41b886410ad60ba416e83432bc6097412b806d055516460e880810cb61226174879c83a3074474084888a7f070c7bb4489891252ac0e8801f29c204ac3a58665127a1f543eb87290a7e19943ea87290c8e492489080e5055e0b14a5344898b22074400f812b0cca1f5ca70848929562a6c8f791331ef2070c57f459183a241a229fc8810921127e852913c8923191c8998b7b16522ad4aeb8a44891326b45438af122650746040865b0fce127c0e884d5100a4c043f482e90c8614fc17081f3004612220e8c65b2072007c352888d29561f9c095865103a21f844408490893f007c24f865b0b22017402d8ebd281526de4988bc893431a9434c91e50ab1127e00f86a5111a1f9c09586510cb607449f58f071102127a3f0c7fb25de) (ReplayFast.packedGroup 6 0xb9c5d14a03940605c45bac6a31dad280e1588a0b17b20afc4dd8517032203acb0c912d17ae1cbc37c87a116ea280c5ee4b7588e626ec305941316ea2e62505cbe3179621f45054be3960205c451e86a901e244b4397878317c612ac8b58bd117ae4c6c51d92ef13762e6418d888d24de2ab25f1c0f1041e2f5c8b584b317a1282e5e886a909ae2c04107937f17ae147c2388be3141626ea5f1c171147a2e644468aad17be2f8a6c5c77d0e52362c1e6c51b079938f607581912c312f7e1488bde9c4706f49784e21856e51442bc458f8b1e02025efc1c3046a44e4aeb4af797be2ec2552cacf052229ba43dcc230fce21ec0564a0583aa074c01646e987ee1ba41b592308eb70a1c48582cd04790e461d686cf0eb6446c1b480c10722165c710480f829a065c502880f15ee070c5524bafa51206449898bae8937065c24d47f78f921fda3b5d54d0ed532461de8c909c3f12dca144e178c9a4e72705c5ad252d0bf617e927c9c03548c0d74dfd82323c9c0898dfc912322447054de595860a445d24de3a38e1afa6ecc4b914cd368678e8f649aff09341524bd5942210cc5ea4d6994ce4c1c5d44d5b9fbe0ec47ee4d35a28e2ab2648c3b71e8931c6055917e98db4d54a224555a34a38042aa43eba6aa0faa633c27b21c1039e073820707853196719810f1d1d31566f283b11bc530e673083b11cbd30de6bf8ea29843469494b8698983303248764c0b886e52925ffc33305c64b3200fc17f003d2fe6158912d0e6218da5f6c48d079d2fa67d6842b1f692f9e246938a8ce3176c3384bdf94ee0a4456c4bd5887e15625e9d35f1d792afe5e68bc9260106ee10b81ba93df136433943af93de52920a4c1491dca05246d08e1c8553543cae890e0829f053c15483af157d0c0e952950f06052f3e2f0892286fb0e7c1be4bcd8c1615ac0e98592979318fc95f8bc8977b193c5de4bb3976619125dec6a30d612eee9288ff8977301ec01f8e2e976b10e470084108207040c16f4ba3862a52a2590c65716412e762398b9c9743195c32a8c54973b194ca4094c297370adc5ef4b7f8c96193458b4b7d823e2dee18794ba96ef19248d94b75a4be12ac5764b73990629ae2898c4694a72dcc529850d14d52dce285957a96cf13bc48f8277237e23aa5aac1c928612cd618994a8965355e45994b23975e144c5d24b0b85222a42584cb0922222832584c1c50396287a57fd16521f64a7c16f80a702152bbe321848e95d318145064ae58b5658ca410c001104208ac7284ad78fd205aa569c70316fd2b3601382b927f12ad691c83331e2605b41ad4ab3808643040854ab18e064c62553cf130a724b3254cc53725992a0e07c924894db320c28a8c1e94cb193c530c63f0c863d4a52ec2b7061e539419e88f284b300fc12c49e5966a4e3c58e4137a02604da17dc9e505f506ce15c80270366281a4e1cb3315e6297459242fb85f6270c5ff4a5d8cf6419a527c33d1f192906352820f0a5a27442ac462b8c0a18aa512c2b706220cf45ef4a058ae62a0a4fac60d049a0bca4f8cbc5276e16fa4f5c2171d6927463f39420939f18f435849cb80be472a3aec48f25961252058c0b10eb9271e2e183c90b7926fe23989ad8a6a583a4d3d41521ed26762f1904693371a9c196958329be2ef434d49938a6a2e824c8c9651d5d2636a01941893170f2c4754989a8d62c6a4b7c0d32a8d197697d86ad062a57d4761899b08aa2f3a223c447053e19724b2c02b2795111e97d8ff3155e083c985844690ab094caf9480d830e2f4a3b9c1ab11c91b8e0ec80da8dbf266428d8b1a8d5f116426a855a8c4f2624106896e8c4b4eb463f8edb188915f60e4896a893b1274285851113e91276637851713d91246014813e87df269c1f742f381020bcc60a808105e612744f8812b09222cdc4fb80eb14e11276179808120f6127409584910dc615f224ec2f3010219ec24e8c708afb04ac24882f30102191c62f86770fca35bc3dc8625149d127609582f30102204c54c849c8aef196c36b9104893b215457742f3893a0bcc2bb84910c4e3c8c36f8f23025629c407292492a6215f2313c2f3162115f60958d6f0cae290a2bbc49d0ca60bcc09580810aee0adc799857d22061f9c3528a99067a54c434d892524220c3c54b93611f363834835823c8afb04ac59e86770af915de24e82f30256020479986271532220449289a51c461dcc33085110faa15dc3e9462782562b9433d857d95322c1c4c886e28aef271c4c589b713391276179812b093a27442be85770cee17f492091331e4629c42418a408aef15dc4e3457d93162c1459e8b0b0cee17f4959457797da3b6c605449d8cb626fc179812b0cb612742bb89c7027a19dc2fe89ca8aef15dc7918a7101e629022bbc5fd17da368c5fd449d960a2cf433b85fd1f062c1a1e6c0f3059215f4a1d42f385e6127419e8603079a145428e857713263c8c4b245778a1e1454301812b0d4a2a647e9869b13d615dc33086110ac20ff490343cd85e6127419e82b70c0604ac04086af070e05c41e68f2314e203949248805101a26349b0811f0c4e4db436c8a6c8c4f180c0958a7101ca492431386790cee313a313c603025629c407292491e46191c6b787e50c4e4334532907114b92636301812b22063c8c4d6480d8c0604ac8818f23067a0adc3238c6d101a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c416c85c70c1a17ec53b92ef14ea2c243fb42d98c1a1a3411886a70b8e283c53f8a791442391c3d78a2c84ef1a9c277891f0c1a588c4759075211e09dc74290ca84b708c418a86a703b201e43069623211e273c1f28e851336413c3b9825a84e3025c13e8a8c8487103c2429252847f13a41f942198776067a034c41f080a0eb40344129984a279206ec3b9033d00de01b8f2081734af44c840b7809a067a04dc3c1033d01a605b845100d100de01b81151c92459c6b9403782363ecc55d8fb5022a39246b980b91a0e190c32080dd1b8a00c416c82b705723ea47d58243006e3eb45f4920b15b63ed40ba80b902963ea40188fb5047e026c7ce82710251026e02982191c12088c7dc806704ea1aea01bc0d31a0e042c9af809b1dda052c1b58faf06e610e484c8eaf138e3d8470480371f39090e7d5803107564ca41dc90991f6245f49af8faf0e063bb40a3836a847f3eac7d4803100a62ab48d7876122361b3488f806704ce088c1538fa081bb2aec08a8e491ae602e406e81831dda01540c48fa9014e00f402d8fb502ea034c15b82b91e1603e41b38147262a08fc7ce827105da04a45b784ed1f5e0dcc7d68be926524a9a094c2ed00aa149c094423f9f520864111823f04863e841ad937b0692066c5188521145d03766b980dd02152aee55d8f2095cf0f440cf4adba6be3bb2556cf21012a2ab255dcd73022a458c7244aad9ae604543f48e4894d733043494a538c9e1a8c7234989a1f247dc23e435796523a344c4822329c20d5a289d34d28190d5e9eb90630a260d5c4c48bdf1645282e0e187d50fbe1ca45054357a3de418c5298357155a4c345944a5384623a321abcb2906ae2dcc7468651062a1aac8ad91ee86af0d5c556435daaa238da1abce8d062a0d5c9318b7286af2dcc4c481cb04463a34a7093d70562144c1068357063646021abc357051a0b9c1ae4357856226240e583570469289e11a92f90e31144e622851318fd26264c491ee82d305a4104920e93132aec5138a6b1311289e4c4944d16a2144c3418b1b1e46418a4c4cabb190651345138b511d1a1a0ca7689891e46294a513d44d16a21a0c56d8ae71e46289a56dcabb289a2d447468adb0d062ccc79188cd11ef23dc24c4b519d1a07945564adb82562dca55dd44d1d1a2ef48f745818b0206f45b34aad987e144c63d4a93923e384c9964a0b85921d4c08a91468f2f1e5c5058816942f257c0758a16937712bc7ab43019cfe44f49e241e5a4d60c5c55c80d500ba26ec03c81e509de4cb450291451b0243dc93d928683cb49ac18b8ab901aa017403c865103ca28146c0962326aa0c049fa927c83cb49ac18b8ab901aa01740f2951120de0be20f2c91f04ee0c5c55c89bb0ca204d40f28d82937719445e1464b832a1d4c37d834f27fa4f6231ac64b0c691fae74e88ea87bb142c3f5879307b918ce326867724e218cc86c494f8c9a4ae242ac85503b124d62d78287253d1c1e26d937e890f11bc2868ec50faa1df43c68707090d14f627e853c86d70dac1ff89352ae201a2447c64916fd208644788211c7d251e00c91ba91eb0224604485183b234041a5c34b129d130610181d686970d2c4a3948d15250d2e53c894715b50afe99d808084630c5432886a722b5067e0cf8be50256067c5f28b01057e2d4411881bd22561cc43ef908d0cc108c615f8b51033e2c040b8823113762f9447a808109820d2c18b8abb0b962f2c5ec88f72c7d130604082b12256214439884ab0fbe4a3433082f109810d2e556834b16010afe0b882311376067c5f288f51732020418894bb29da04c415f4b99846226ec18881710ca252e415b8b9923421a9430594e524192e6611889bb033e2f94a768bd7062252ec08f8bd90db22f4251ed4af01010afea88860920de164a118cb01028e067c5f2823105e606f415f80eb136a526a492c68528da35ba3b7c2f10cc108c60cf8be5046234d215fc19f02562f92118c19f17ca04ac0a38a3d17ba1dbc18d8925057e19440cf8be511ea08c478d92ad01ca2f2424784ab093219945a887d5056e041c9b086f5023e4f24a4c8b990d5a2f62492c76f0636144428b8bd725de2f6215fc19f17ca0afc4924d358256067c69a8be48edf067c5f2812b0ede34d65e5851b1c891dbe0cf8be5025628f45ee81471e36039451e8bdd1a6a1824328819f17ca29c4288851717ae2f6492f82f109564c143b78b5112b62e6269aca3d17ba051c0cf8be511ea08c40958d351e364ab40728bc9091e12aca4d8e4d837a4cea722ca5527c534d60cf8be50d062f2c0798a5527c928f62b98170833f067c5804a0b98e205b20cfc19f16a21a8c0b8943d067a0adc51e851f227e2e6450587e710262f445eb8d351796331c6fc85db05ca0aa495280270e2134d623884b30a1a51cc524877b038643345568b7d09e1282e5ec819f16a2282c07581a51375282e351819f16a205c451e8a031796282c0cb82c90e5e1ca437c874d1a6a2dd45bd928b1375282e15b833d02e206f40e18aad061e47b49044a038a2603c426293e10109067e3518b010562282c5ec8e4517c6280c5cc8bcb0a26067a722c9bb14162f645018bcb01da2c040458bd094072c045058bd9057e19345018e451376145c075912d0e6208c43424e4594062ab41588a0b17b228f4a6887290e9a2f8cae28b9897c7) (ReplayFast.packedGroup 6 0x1f4c3d4877d0f760a64588812b024213a411a8b3d265e073433b8561264a4aa41c683830d6a2a44a7081a115e6083414e82b5002217da11acb25020a2c6c2588ec50faa1df498d899882432cdc5928105163612c476287d50efa0a645888b2d28d219e428694771522121c3804105820a2c440908b330a2a08d417981bd02560a3c1f78b36851f041411a82f3133204845998897051e074c50f8bc905b2067cb218b3b242a1f543ee86f50f420b745969249052654040728aed15f10b76082828f143e048416c819f2c862cec90a87d50caa04ac5888b330a2a191c33c8b250f3e387c1fc87a285b304845998105162208d41478999143e11a40ca8af90527182c32990a2851f041411a82f323ee0a3c33c8b2d29022a0a147c105150e04ac5888121166614548338b24846b04ac0828b1102422ccc28a8235150e270c090831105b22cca11ac105046a2cdc0408653112e074c0ea8bc9051e0adc7e885690c890a3e0828b1102422ccc28a8a63138508d60828121166608d4592812b01b606f45048b3c846b2c9457c8105162204845998515096e3b143ea87dd0f42065c4dc8547165a147c239923d15e619ec5bb41cd967a0706095929282433f9c0908b2d08e6041409586650faa1cd464587f525de204c08f831b224221e45794121820a2c44287867905e2298ca434105912e04145968a41020a2cb411a8b3702422cf4095865300121ac45488e4715e608342b0932f07ea11fc32d8b3309a219943a187d5039a1ea43dd933708521f8c92f4105846a2cf40958677265e041459984d10a1644ca082c235166e002459e812b265e048432986b11522391c5798897041a0a4c16e86110d360d0c1a2831b0d32147c57c8895203a0bc42988b012b622c94abb9293015a0dfc35e8471094e00ec0e080af051e12a4216810485bb08342b08647053a49c43de850b0fae1dbc5994293a4722c2430887c2824308d459b865302562cf40908af9178621cc91c8a9115e618441068b090f8508d614982dd1666134409586650faa1c5c44b893d295e06f40f28a91167a538457982312a7208d216ec609052649d444b893d2a4a196c80e887b0bd10a4e1498fe706d50a4e1ae8b3d0c12194c14990e921420b721b5c35d05e204ac1b593a50cbd0dae9b38b2d06ba3c6c07286091332194c558941900c605640ab818f02462be44ad8af286bb3c6c59e8999164a2ccc26880e50256194c32388970cae197c3ea87dd0dea4a3c3d08a91255a2f241ad8b2d15da2f0c57c435b8cae04ac3cf8e1f088a0f6485b42dd82422be2149c9990ca6048457c8bc3025628ec43989c30a2e2cca13bc4ab24bd06060c78998824326640c78181166604849b3820f0a5a04ac255843b1e9d04867f3818116662c94178899900120fd444a90d722a61f543ef878d0ea60d3418d82670d3a147c2968b2d0cf211c4a49948709e2129c212836d0bf6048c09090f115e60c3c54890e905260f7a0c0c9990a2e06545928009195e24fc3ef851f0ea60d34061c31b0d39002632388950d4a1a9c5998af904ee134409586650faa1f743ef86f50f421d4c00489990a2e0654b0292c50a9a0d3c0c082670842030c8978709064e4ae45928521165a11cc5769417265d00263528b3304ee1344095800885b353b4a5d957f165909de3528c2515ba0b74596867904ee1a941ab864705b10b7613b86a5184a0d5c323812b29da199457987d50cf60b663d1827b967a4cbc0f290e884ef2c6c4cc8d8d1649002659286a715f2002418d92c680131a9c57c81970d4e2be433287df0ea61f743d087d50f7626e41a78b2d051a11cca7682770a3e152c22289bf0d12196c876800884ef2bcc35085010c222a4c1ec8b3d152243a4971425b832a4b14332831b24361f7207cc03d01aa056c07c421fa30a0b620b4c31700f205a427742118176084401987f282530cf42bc407583b201d456c8b3705d2087a03ac25b02522c2403a8a9129461f2203ac12904b609dc58481d9054a09ec57c8b0b00e909ee094825b220509de4ef8a1e84b704ac094421f854a2bdc29f8a7682530a949e381d9069601d61748f7680130114094852d29c2147c12d812b00ea13f40ad8411249211141ab80090cca1f743d08543036a44cc33d8677170906d6a678c7e80eb0114b008537015a096c03a8343036a141c23d911303da566a0dad6010a6e02b41a181290a5a538412d8075008a0f9c20588d31e1606d40b2868b0d360a1c17482dc836b580478582a504ee1a1c34a821f0c8a0a2c0da912503e200b42b8933b075203d427083ce84b75804022841704b614dc27e80ad02ce1a2c13bc3430d360a1c17482e284b7580412d81670d161a7434c8289068a02b212dd30f2c02011409780ad06861d243504129ac020c5c0f280792c462ae409a812f09fa4634056820303ba06ac996827d04f61a82004c8cd025200242928c5717be2d92022c6a7008a580412d8277211626b418a836b2c02306416cc6a7054e4114ad940458d4e1a3430682d91c8e190c23d87ff22ee46149588a0704f20114251835b06b90dae199836086b728749a984ff08250b6616c90f500de1ffc064841309fa4b32176ce9f02223c5216ccbe32bfe096c4d68e852bfe411435380ad2c3e0b6411885e50d360a1c0b6881685b326b474295ff015a1a9c822961f17c6)) (q (ReplayFast.packedGroup 6 0x147c32e8a4a895325b4117c51b045d121e28c822e870b0e140cf422fa27e121c515422da03e3a945f041e782a225b40c781e7045a29641178a2b09ae038441d937f14de147c29982b7067a45d46fc90e1023e0b942d792a5061508beb0c822e845b079c4b6818f045a28ac6c2822f81c229ba116c96d045e1d3428d822d1492299a117c96d0efa4c6c533422d92da063c1a7834d0636299c28d931b28b20e0c3c282af045a1bec5a98a0c83cf25b40c7815114e6079c52c80fb098a38ac9da866b1405079e4b68a730a2e063c0a8822f0a12171451582b703ce0b2439787290df21d349dc90df023e0c6c182868b0cde12ac042422f92da29cc28b818f02a2142451582b703ce0b2439787290df21d349dc93d921be047c18d9361141a08bc33c8ce319d632cc537866d1d55079e28b864d037a12a41a7874d0dea1ca49ec82c50c5e08bc3d18a0d061e079c53e44a9837a12a427f8a0c8a1325b428b8151225a1ca43518dd9010913fe28b864d056e0c3c53e867703ce1fc49ed923e83cf17ec80f81e721e238bc333928c8953145c115822d296505464b68a81143e03ac27f8a59025612a451b818f02a229cc28b84d10cca29c424c949b243a1f7c2fd822d145606f4506830f0c95054654081510faa1dba0a8ca3712da287c54086f50e520b24162912d037a0abc3148a2b05e61984b0a83f50fbe0c6c3a9834f04ce1ae40a8811f060a4d8434580750d5e4cea282c0eb0a2e5262254ca8112da04ac966851f1cba12a453944ff92da287c5a18a80895325b45408a67097e0bc4356812b0cbe287c3ea80eb0e3e1ca43be8a2b05924c6c18681bd14b2036c589922f094f2c2453b44a392da21f489f8a591456287c28d8487a5ae299a242c5db2a2d11ee0de92f288d3191c49244518bfa4aa221dd12b24fe06f42ae8a3c88530b9c59a44218bfe4b6a20fcb3d0cee50d2205c6a314b91026186832d29d60adc1fcd52b0af10fbe8ef92a287cf497ca4e9248878339e41dc8e6c871b06f41794383a8b218bca2d42c7a95e083e174900e827b398c3368e7681c34bb4520813d01c20f043f087fb0c36083c9769607058e190c2978382858f4bb4b03820f13a20e343f0960701c21fec30d852d0d4a1a7461192ed058e31b40c2868f21cd0e363f0820f0a5a48941e096070ff6186c97686a50d3a14140c28c9309c503863f087fb0c3614b4352869d25da03849128505030a581c64983e681c31f841c685670ca214b41e087fb0c361a9434e820f184628ec97680e12c0e22347e689d10fce50f41638c6d286e324c96182cb05ae43ac349858b147a4dec9e38fed147d03863f0838d0ace038489080fa871b1f843fd861b25da1f9cb038c93071a0f9e1e093ea871b14b435287e10ff6186c3f392ed287a581c7958c23058e4b0c43d80c7041e0e34712865308e6427c05c88e087bf1c0461c43c18fc2083c1e087fb0b5e19b43f3864f25da186cb038f2b1916010c296882314ca1404a22940327150f063f0852d0d4a1fec30d87e725da581c7958c8b041e136c327869d216a0b2c1688bd50b7d0e3606496068707324c92484e286ff35541d88d4a86e7082c0cf436d9d2e067a1b5cf5507623d3217bc4d905ee31e21aec30f0a110bde17b84ab09b20d74635850b28450d7626c8b4109aa136417b8191032e0d7497b836b176e4b741b68b930a1619e415890d901ca0f74635436d954e02a4204436b832227f21aec2f7032e064426c89fd29c2142c33c87cd2186136426a835d15522d3caeb8a3886bb1a9c553833322ee064a17bc4d509b2320a06fd47d067a0adc45180df0a250b7635388d485b311cc28192492902504215ac5db0cdd024e40284d50082024a14ec45916e10a4e305883683434d7c04b828303410a3e321847715fd090e6e181f71b9108de15b8a96846b181c3e641cd8656232a0d0d01328f5041628d93e281875494a50893c8023059c49880c7048500260958b3d00222bcc0828b1b00c62cb4286846f034246d413d80091332048c17b86610faa1cd43c691fb09e217b428f80c305e906860828b1b00c62cb42868679226635bc1788c24830304ac3304011967a04140088c25166604ac58d8063165a19943ea877d1c9e06040d0827b0e0106860088063165a041458d8c25025619943ea850d0cf254320c0c1050022309409586650faa1e340c08b1b00c62cb4286846f23c652f20c0c105002230940958b1b00c62cb428686790c8e19943ea87a3020a30940958af9166646d413d89990012096a008c0110302182c18780110ca246820c0c12b020a2c6c0318b2d0a1a19e4874812080c7060459e867700c6298c095810516362c4428c8c252265060659e867700c6298c095810516362c4428c812185e235ba031c10516364fb4082801100c6048436f8b3d0cee04ac328913321d20024083412183ca5382031c12b167a0044328810500c6266436f812121d2060459980091786096c57c4181967a0414095866500c61b7c09090e90fbe1d4c00886090ca2428457c92ef0302485a090cb3d0cee300a031cb2515e62cf400881e51522083413d812b0cca1f543dd87170cee182432881051636195c4508b3323ea2be409083d900c504862fa86110ff5018e0f28a910c12105c0319537046d00460828b1b0c8e225459b8b25096211b432b8ec50faa) (q (ReplayFast.packedGroup 6 0x44b4515913f02a108b602480e503ce29cc3978783045a14bc52c422d80920394045896d03ce29cc28b872f0df2054c08f81590f421c9c8668069045a292c1178401080e152428f8ecf14de048c27594bd145508be3988a1f011625b40f38a730a2e1934342867714f908b63298bc300d3022c03441039dae182c9438592811708b40818a2b03ce022c744804901ca287c19e81d121c20b0410486110c6629f2116c1e701163a2402480e5143e2a0409582c114e1040e0f3808b1d1201240728a1f0cf60ac416090d88117040c1168a810d46040c50f804901ca28ac0f38a73045e29640458a66845f040c1168a81143e01240728a2b225a1cc4158867b14ce08bc92b925521e629dc235863714f508be533819f045e040c50f804901ca28ac896872f0f42079c53988431b7609ac304893d1426164c51b8b9d032e14b2135c10314ee287c02480e5145628341588a7d25220ef47af422f83ce3764539422d945601240728a1f03ce29cc0958f730931040e02480e5143e079c539831104d6040c72390f10c9e29641ab94491501040e353810314a62a02081ca1f146e012407281e714e6196c17484d1032e1d3c18d82b70256040c3724049845e012450f864d03ce29cc421835b14963a242148a67045a503c24a9249095629bc33c852114fa3a0c3c787d7195e2a0489f9533146d10a653381e714e60124223835b252a0c4450f864d07ba53b453743dd8cf20f721adc049088e0c441178653143e19340f38a731c8e1124537867906b62a0453383dd24d62ba453b81a70cce12521adc1e714e60124223844914de142c50f842902560d6c53b862b24d628321adc1e70092111c2248a6f14e60d6c5334449a48e5382223c151009244fc034ca3712da01a450f4049845e287c0f38a730092292c25a8a81088e29bc92684d9033e1184224853f12da06440758e328a7f12d4540822f088e29bc92684d9033e01245258a2b0cf6287c32681e714e62f8c51b945f281e2dd494a444794ce11c40f38a730a4201245258a1f0c9a111a25ac049145610a40f38e89143e04ac33d91330cca503c3ea8e2301010126515822f143e0124540812b085219943ea87290e6a44ac0de817f14ee2c240b481508853079c7ec4049845e287c51582b103ce29cc9ad819f14ce12d402481bd05861cbc39487a1085228dc3518197010a1c9428b8a6f12da2ef45ce442985ce10a40ec8d87051e124a024c22f143e28ac158817f14ee14fc49185c508520124506453f845e05fc53b8a1f146e14fc935806912d914fe0f38a73045e287c5158ae9161230f4285924914dd08be50f822f1502079c52c83572a3108be52c8a1f03ce29cc351822f140628da297d26514cd08be52c822f17c625b2117c22f143d14b63928a6e890f531c24345278c762a12108c20104210df62b6837c8a4b0c5cadd40918d5a0242284c0e1112513fe2b78bc089cf52849c244bd80122d0217ec18505f912bea939188894f5804a2544a3896230b2243d0ad1435108631c84e687170b34a28422d979a4e02048c0950121084e21b8c0883cf287c00c896d045a28dc034c0eb03cd00e601c80688033006435280e114de084c1c58a67150211c4323842114b2588426a851f0ab611645258447a10e29f2210c01904260e2c5408a1f05e203843318a6e8427038453786a5033e108454082f1143e084c52c850d098e435c3ea8a670e521df49e090b314ee292c99d94c5037a44ac5154213845a108454082f10c8e067c0708a6f0d4a299c23884bb21ae1f543e987d70e52084c2fd8dad1496183421dc60900e9084e5408a1f0426424c515843b00e910860708a6f0032321452c850d14ce287c96b8a2514550e2e26d87ee8033006452c838b143e0384537850d14ce4b5ca708a2a8717121c00c8a590d52287c4468a77203e0e2c5de8a4a871703c428c838b0c69006600c84870842079422344218032121c53e8cc70b8a287c26b86a914ee128c52584a7092a299c2398a6f0c8611ac2b08677143e0c5c42180e501ee10849928daf037a067c8798a7b095e2fe451544af8c86514487e44218f4e1ec486687b90e6241c4210912d023e08248538a2a894f135c24744a394fa29dc2b0901f0d520c5c329822d0b0241cc71887b11bfe28ac3989404890f08b41744019845a283450f82e90d52331c2e2801914ee2c2457484871496128c072925d14de19e428787ce89474e5416483870e5a067c3d690f324ce29ea243ccc70b8a1aa43298e4714560ac4024cf5f14f9006666384d70d5208b41528147108617842ed819f14f6299c22384bd07263edc6fd8609251a57f400c8027035212549fd9157200217347e081611ab601243698d94888f331c2ed8a7b0bc2067c53384bd0726135c35485570ab6469444c8f511bf23b32116c48709462a0422384ab143e08b452c82f10256197c3ea8735095228ac38f92f301ca06f406d817f02d2129a254c3fb29c1111e2518a81090e287c1168a590256299c25f865305e21254072871f23ea111c51544a38ce6135c52c822d143d111e93c86ad088e58248e988d4890f128c0a8422d94ce13fc54084a909fe2a0411686ad062a121c5259587033e12bc0788927245e28342c18a7689ff11fc8ec84ff0ec625b227fc47f23b20bc4095865f0faa1df43c68a7d062a28ec5378883151e) (ReplayFast.packedGroup 6 0x14c02b80f11e821b7c45b42eba7f6135c354864f112a1c6c17588570e4a23e428792f512210bae175871b0a32143472386f682af1aac35689510c9e19cc26b81570dca0c5439c8857108e03c49fd86df0e36212c28c8e4710a51ce632793fb0d621c6c39bc91b0a32241a372c6ab12a21b9444a81570d5a1cdc18989270e921ce239bc05500a61ff439b885a8e93193c28c87438e361a4a39cc05500a6204447d8737a1aa3ff2372c6ab12a219cc26b887f102a03ac36f86e482af19cc26b815712351c9691789190e12245a0abc8950ce612ac0ab822300a6015c07886df1e8248dc39b83150e4a146438d93fa8e6f44fc40347258ce6135c18a8725116e480449b4725862a1ab491786f7914e480447f41578a3603b437b90c30efe055c07993a882af4c6c44240ed8a36015402980ed02ad1c568fd878b1ff91c26029805724961c547ac46e5a27e22aa36fc73724311b5e02a805923f6418448746ab92a244fc35546bb8a2e145440846ab8d56015402b8941104a22f44a58517112a484c30085ff0d76219a355c6ab0c9e0c543498941117a1c6c44a85152432241c39c86090f7e461a35ec5af2ba11aee49389068d73234407088d68d67196c03a46af8cb604ac88184bc89672c742598b268d4300548d545838b062cca34ac83318c912465b08491060d1a16306923a857b00b415e8f2e8cc751fc0ee465fa5420cf434d465d858612f2325cb0915b10ff67d2811307f9018e899862f00c512d625a8b328c6f07dc7c84635a64e3c2a319c68521b21cc415882c9145a070c54f462baa32544a031c2c300c517d64f594e08bdb5024b0181e529ad17369a2888b038a0daa1b2cb1906c9160665d86928a3b06a49be43bf877e067a264c14d0322259a24fc49f232d090e121820503fe36e2258c64f1bc5127eac491a6890303ec94386b123ed112604b91608853070c0e48ad887fb046c74a438d8992067a13bc1c90b9235da0e0d1b9250d04867e083bb076a3ef2049cad3074100ee74089b502420704ad2901d012610a433b803b02560ff41c68276885317fc25f8bf687fb10a404986a5038219dc09095a5007612ac09590930bf60ff2214c0932b4a40740e08677024200ec255812b156e0ff66b7865718ba24a4359427788d22c846b74093ab4a407435281c10cee00ec255812b0cb6101c0de8093111a52ac23484bc83830484ad28277007612ac0958efd09a612c40e0819f0cf2101c24a81bd091e18fc23b86a5203a2cf40498103295611a2090c4bf02422cf4269819f1dfa569480e8277096219e401d812b14462fea090c1211d010e0618794bb067a52e4a1e8187093e1a6a090c5fd0cee00ec095812084ef09dc32d829d81c21b6a0e0c4bf18bd00eead282770702070401d850f053a12ac34184bf17f6158424a80e5160e22ec5214381853a0e042c041c1853a16040e08381a03a26d20e0c03b0a1e239c01d850f053a12ac2c0812b0382101c24a81bd01ca0e0416487310fbe198432b865511fa1acc6264381897e2c1a0e0c03b0a1e305201dc581053a112401d901d090204ac7e986610faa1eec3d4868309624aa421495a6807712042c0812b1fa60a7425881c10cc21f543d493250076191c25587d3268215843dd84bf163e2fcc88191d505660ff41c044b1897e313a240c29d0b0204ac24084bf189512067e986610faa1ca42558407037a125407282c9097e2c7a14ed5ab0a1e14345f784810b0212ac32d86d71e0e1824a63829c890330a42c0812b096212042868fd3252512c68ee856108921a0c09584b11856195c33090790faa06f43dd857e896304ac56191030011112625f85cd0892144462844498892263c98689608893173425584b10bda14744ed89dd0a1e11249d0451d8bda14742888bf30892312a2f6d037139912c62e684ab096217b42888c330a22279c2248c728bdb275c4f3844913ed173607085818b021274255925f06ad16061ab84ab24be196c39083570b0212ac09584bf1892143c5fa8fb7092a4bf40728b3329c22b1c5c3910305623b4c9cc94c71741160e8968b868b0312ac32d850b24be3c422bacab11dcd15b622c856d100115be7b280488adb15b426d86a508b218f44e086410086171c2f28575059615bc2c0809d11e5160631e82e9059a2f0c0ec821f0a8515be352809711e60b2c2ba456d8ade15b422c869109b62dc22b7c6a50ada1a3c6f185e508b2513a2b6c45913821a942b6856f234218345598075066647e22bacebf1e860434733456f8ada1a3435285c70bca29ac08a8ce88adb193c22c86a509b6152e6f183ce8a9316b48cb94a488673fb421988768a8f09f46334543902e012229fc5e1216914be0fb82051f3d14b64bf8aa312e513ae745810f1c5913467f681fb006d12d68958b86893309440b0949e88933c6c94680410eb9111ea8483ec88533f140244407a51a0202200c31327650e2630185151ad90dae50b80ed01e2255a1add345070e0e244de80eb16090b069bd804884d7135c9bf85331bf21aa45778575045f0d0c8fc41e789b647fa045cc9106d501260a88069011625b402480e5143e079c539913f05ce19cc51584ab225a1cbc37c87a101f606442828e3d13de047c537819f1d8e3b3c84c851f1286152a0a8c08b02a108b6045896d03ce29cc0c88069143e022c02480e5045a)))) (q (q (ReplayFast.packedGroup 6 0x1e5439e9219100e03b635183808147021400080a3021a03b408b881d0a1a205208bc5110a362442086c8890a22200a076c9510146135c9bf851f0d460214327800101da043408389e6821b201c28888b281db2544000805500b2486436f873b01ca1e4c6ff846b09ee03ac40e40a392a21a8c042864f0002015402c871b0146135c911937f0a3e03b43ca84f3103a222445980eb0dbd03b638d89510d46193c911800102ae015402986fb0e7a066c086921901da200a086c05500a6201c076c18f02a9028e02a805901461bcc866873301da254435180850c9e0004444921911660c3c7cd8de1297652e4a1e8db123be1d6c32f40a38002028c41240eda3f613d4238890e814703b448d4085810a028c4a8800102ae0384351880310de21d4599830f2406065409986f910fe1d4490b8116810b028c4a8864f000203843518085170e0c3ca5d94b9067a0adca1e813b09f60fbc10a865f0a2616d4479408592a21a8c08680a30c9e055c28b871b244622bc44f92030dea12e4042410d81462544000880701c21a8c187881f021a04ce8788b130d761c6a086c1570002202c070881f12a21a8c50188148147006405180e116661b7c07080eb1665028e051805500ae480c379873324320bd418d810c822f480c37d87a5281a147c44284ad2c0904364a892030df61e94a06851f110a12e4b0240a389d200040ab80550d72202c43a92190e761be42824019904a00064a8815700320002036c645060a4d54071847c8003000403694e0800301b43518001014650349f8805500ae3bc41698e7c81470004036805500ae04340518edd00ae0154779805500ae0a94777834911b5028e000806d0146043441e818d2a12014429c81170b3e01bc819411791a6193c02a80570c8a0b2c778410d8d464fc2000c6a300da4fc4051811702661adc351864f00a6015ca068dcb05a6363c349815d000204346d541338146045c38d83570d6e5424327805100a6015ca0694a5295a06144c089a70266372c165922d23fa187208bd5090d46193c0af815b0d261c6c206938d06ad028e351806d0c9e028c08b81ad02be056c0c286930e360d5cafb8492835b01b4351805500b2015c0d6411780da1a8c02a805900ae045c0d6d3f11ded045ea06806d01461a8c327815f02b60034349871b09260d5a051c6a300b2014c02b93f11ba101b602c805300ae01b40518117035a0bfc6e88d9f281a52b437895e885ff54240d680a300da193c17f883d177a503417e83ea85ff06b408b80a30c6252920d6c117014601b402a805300ae06b40c3818d1b3e366431890e0835b028c08b806d2a9e06b2123c2cb21c106b63278d9f21ee49f400680270c8a14e4029805900ae37440558443087e2f140d68948822f294c08b4241862e05aa08bc0a300da01640298057022e37446cf82ff025a1db20d6cdef03e6371a08bc0a30f6a0fc41bc947c814701b418b925b177a0c5c32780a306ae1a8c3a140a380da11cc327805300ae1a8c950883d272e1adc223869d26aa0b2c6e5406d862e193c02a805900ae01e408b86a300da1a4c123871b112a3bdc1ab84972a123be49c68ef501ca100c36f88a680db014432781170d4606b40368073062e3b849ac80a3048e14d4183833f015906b618b86a300f2193c02a805900ae542c77b82470d25066e44f921910e9045e351815b00f20c5c3278693048e066c0d681170926492423a83f0835b118402c80571e623f8438d85411281066e0cd84d9022d066e24a811786ae1c6a00cc05500b2015c00c831727f6066c12382411dee056c72a8f31035a045c7f141ad862e1aa40d642418c9e1aa435881ca8337193c35486b111b2014c02b819b107a4e5ca1b8dcf048213f46eb935f1b1e12844964241a72e50dc6e786a900a6015ca9f953d1b9a374c2a983ad09b623bc46f41cb81c2542a0cdc3170d52066c0d6c4d70e71066e354855700a601640d68d9f062e4fec1228dbf0482377411181cb1bda014c02c853b028e36cc100819a8397193c420828105fe23820d6c31702ce0c5c32786a90d6206b409a953f2a7a3a1c39c41ad81c24fd4a0390f68033006426d87f9039606b400c845f09b61aa42ab9331070e056c2cd84fd0a7a0dec9ea80d528fa18522cdc05900a637c408d8db2870f136c22f93310d2205ac92980170d52155c0c382eb821622420e5c1ad0032136c35493fb0ff2155c0e5815d030e245444841cb8d52136c2ab83112b16072c0b09253002e457c44841cb9292015402980571b32367c83e90531b2e369c2d0859b1b3a0f1c6d241ad8d52561400cc89505d61bdc9fd871b0d52193c00c86ab0dca06b47238906835b015402985190a1e215c48b88e31222072c1c381351dd606b46cd46e58d5248bc39b46ab8d52193c35586e5245e497c483850f12711b964a286a90c9e1c24723925f120a014c02b8f590e321eac28788e91eb620e2355ce4710a6497c287885c80330bac37b93fb0e361aa435586e500321d2237bc3110dee0c4437287250e93015402c885b1096486436f873b01ca1e4c92e885d243e147c9bf47258622006645e805500ae436c0e1801885d7135c17583110dee1b9443f46f7912a03c436f88bc85d7135c35493fb0e36225417586e50d57146407886df1096229c91786aa8dcb015402b88571156436c0e188348d57) (ReplayFast.packedGroup 6 0x31d40f185c514de2e041c48b55180a294c24e422998ee17f4aad8c6f186635ac59641e3965a0ac42af864d14de1cac62887270cb21ad4235925483732cbc6298b8325ae30d20c0c56d203a03ea096c181033e06e408182b7025906e60dc92cd0256147c0f18c6f045239744f64229965a1a9c1188c7314de1abc9869519159e36ec61941e382562cb40dc8b811fa6314425f8a9b14de4bcc4f681c327262b3a0dccb810372036c637837b165906e65c08fd3165a04ac62880db097e11ea0c0c1e304522cb45c0819f06563f4c35281b9030231cc17f8b2c830302040de912b0e621f7c0c041b99fa624ec60286d10c0e020456781bd157e223409581b886572e045968c6f06561b44040837b837a44ac39887df195e3142195cc0518de145461e81bd010231cc17fcf2300d108a60f1822902e22cb45c08387056204ac17f8c33065627b4ad688f686573b6c079918a85ff2cb45c082b1203a31446378657096e23dcb0889ec8453078c5968b81033e0ac4a638c75025619549cc866101ca1f54394912b037a05fc63b8c33256a1f2a0f1c37b0656078c0f2830f033e531c5e6833d056e0c0c11b41e386f60c3c1958171165a31cc49d812b056e0bfca5c8c7718de08542fe81e3093a08a21bdc37b070f04ac185437b8656067ca7094c718ea195409586610faa191c4f694d92ab6493c3d18c6f203a2af2195c2f50d6602040de833d056e2b3c6028bab0c0e0cac7e987e703021f5438b91f7154a55bc388432b965a31bc28a8c51096e3de2185cb2d159e440c6394307807644ca17fc6a5061e04ac19e94b90d36082401d86110cca1f543dd8c732ac631da17ac65b06b90b66163817e837319843ea87292256268c0dc8b6284731a943288a3d010219042b48e652a9a3752119c09701323ab2114c30f2972085410b82b7067a53d430681e314e23c8c0728229000a4c64806422994a23b6c4b14227856e266a0f1d5830fd50786a708872839b1a8c34e8acd05520b8a0dcc0f31db60b2438292aa835b0c449fd419b810254445238a3c82f703c49f0416982d208a41158d1682d333bc1138cf082bb3db451982291eed0556aa380fa828304ac490413ba95e1792099ce9b079e067a096d4df223a0c346ef4117886a515a053c315014e0cac09681cd02ca059c0f1929b26e5040e3f3923906664b3478986ad061a4d1c15b94e5227a02445f540ed828204fc00b849080b31724a23405781ca05a202ac94700820ba475281d680a712f4178941c80a31544246854f0c12194422e845519ca126402880c305b22472028c609082e161c028805305b25062029c15d1c0d01460148ab10033040c87c400180a20004095894b24961ef43eb801880a3015402b80ed0faa1cd4028831b067a0bd445e4051928a01444a480ed0faa1eec39a86f50276016402b8155022e159402985f70c2218042ff869b10ce241c352813282ab2514028894901da1f543dd878d0e6a1c5c37a813b00b2015c4a58895033606b42b288670bee17cc18785ff105e241c099c1e52655014e02c805702a9014607687d5128a04cc02982b7178e078402881b9056e52ec0bd82610d160b9401393f680a30adc5e3846b0f1a015402c80510a3e13ec27b893883e3085c5e44051856e2f1c028878d0e6a1c5c37a8f4f03e253842fa8bc9035907c6995813a83730adca5c81d106161a2c8ef869c80a7000409d83470cb606e45e382e92b8e4edc02941e18ace1944055861b03e245542e185dd142106e6000813b068e196c15d81b9276e438c053959a8373000409d83470cb60ba4029c05500a6015c7788dcb01f23cb408a8e528267159c328805500a6015c19e834302662f1c6c191a90596372c77880f9271504ce1a18345067a159c099800102760d1c32d805500ae28f4afb910d05d23bc2099c00106860d1419e803b0cb604cc07083570e3608cc16881b909ba08e40f08291979a578a11cc05500b2015c7f189811df506e62b380010256016402b85dd2a4a17440dc90c71fc908ce000803b0256196c02b823309ba17740dc8fda8467015402c902713023c120d6c05500b2014c48d894b112a066c8fd8ffd2432219c49c8825117a04d49b14157a1f20fca09dc0010146055c46d41338f1a1cd402a8059026606b490c813a835b1e3439a88ab243204ca0abc1570faa1c5c44a894b03362854433419b8002196c02980570c0208e40afc1c302a1055e45e87d50e6a4864004800082ab15942fc413ba3f622ca099c05500b221fc8fd8888822f2cf490c88b8821b03ec32988dc81db0004051c12b003300ec332400182ae236c00c800110cd006600c88950386012200cc89500320216148804880330064029805704661c6486180eb059100064a8800100b2021435180a301da043440e881f1006206428590610e361e5439e9219108a201a086c95101461a8c0428157021a045c49988d124061bcc3999219070222ca08bc15711b6028c4a889410a22015402c9203032a1bcc37c90cd0ea20f54279410d80aa0164029888910ea2ccc442819508e2109a076c0a3010a00040ab805500b2014c076888910ea200c599887f08de065421340ed821a028c4a8808502ae03b409980f3022e1b7c4594133922230ec46386d70f16480a08bc05500b2014c38a410d81462544042800100aa016440e881523f6)) (q (ReplayFast.packedGroup 6 0xbe40408407046205fc6d486091c5e3f5c1e58419293e025c19988f285f311cca4094750ca2530a161c6591be90afe1a291710d3909760958306846b24f451e41f98256100a0f7c679236d07162ed924283772c5434e416f9666320456a8a27170d057e1a28a450a25040631482c30f2103de440913313a625f46c881c50fed038e4c28105158101fe05187d50e5219442b3800901ee0adc322810101c6088c03f815f010206f416480e51312400c05187d50e5202040de82c30c5e1f5c095864703f208d44e4810517dd057e12e807f8ace057ca9280e3044601fc0b7415f81ee159c15b8a3d037a448407182230812002409581ef02be279c201415f844652aa071c0f70ca2159c15b864502be038ca12816582ca2f22071c07f01ee159c15b815f147a06f489080090256196c20481bb03de0be42fd80e283df159c51e865b06220ba415f81ef09810be6908840281c7038c2c6415f82be097603681bb80fe549c0b7c0f70812196c071c2e901c5057e036807f001203dc08086510ace0adc32280a30faa1df4394812b010206f416480e502be3de4587810521f247dc23e900312e9057e4bb900304b9038e32d816f057d01b62b3842f01ee509432882b702ca44c4187860b0c8a01fc07181e502be0be4036833b067241ac795830922b21062036c30f056e01b421993cc82cb074c0dd415f83ca0c3c3058651056e191419e94bb00da41ac9a7841081c701fc0cf8567085e03dc32882b70102074c03f860b0c8a196c0af90af01c63c5c4ad840c82bf159c07b8651056e01fc305864524860c3c32d81650b621034174815e881b13749d7416581ee0c3c094415f9d2e33947e541018956159c00480a30faa1ca40808a3d037a4532080c07f14a903de0b286090ace002405187d50e5203dc9f3912a81ef059408081e5153a03dc004865b02bd03de00480f716d6028c3ea8729084d0e263008b8e82cb002405187d50e52059404081bd22562d7a0b2c00901461f543948081037a44ac07b807f0efa2dac5bc90b3033d040607b800901461f543948165010206f408041658c12159c9f380f70012028c3ea8729020344ac6b840f78012159c05187d50e5228f40de810101ee0b0c16482af01ca448478d80a30faa1ca40de912b02562d742344101820203de2b38a3d03a6002405187d50e5206f489588bf1792159c32880f70c89040608094a100fe002405187d50e52159c51e81bd0cb6040487c8b9d23ee03dca88802d26d207bc3048b9d21f2506403785672a4a1944249876b216e1da4a42843708ce47d420641018076002405187d50e52159c51e81bd22562d740b281011ef1059689080f78c860abca41407f8012159c05187d50e5204ac32d94c7147a590c0b2889b0bf6121c23d807f0c860ae491681d680ff226c34885670712531c8908bc708ee01fc17480f7088d11ee51e81bd22560b0c157912108d32d5c2014165ac8611a42b38a3d037a0e242ee94c70012028c3ea872902ca0adc5e3847b21f247dc23e8491216204d4161862f12ba028c3ea864715421e8a248c6911135121e1c49643229e11ee15b8329061a0fe20b2c0a30faa1ca40de912b08f6132c0b2447ba2562a545a38b4516920b0c303862f1011059605187d50e5206f409591f705864a1c3149471037a44ac1649183133e0c540b2935f078511a61a3914f0711111e8fb90f9259e075c78581ef140d10ce8ac8416885f0754a5a8080884f03c4164440da59e3c6c17495111e6d100e23486230c5e441a1fbc13f28ce03b21f8c6511e910fbe2668c3a87db0b547e5400180021d020bcc00102f10fae000842e87ab000493043ad8002442a1cdc00121fd0e262b385730b2e0eac2ee838902561dc4418858d0d121a44338839b2bda52a41d68037278e35fc7e781eb0e161edc42685d8875b159c2ee858d0d220e24a54877110621a24338812b298e07bc87c93c71afe075c7f5803f1bb60eb47f7848713260fb21d6c3ff183d0e6e2b385dd0b1a1a44418948a871317741cd8389075a159c2df88310b1a43bc34890b51fea52a49e343ad8bba0f441cdc5dd07120e6ca63943720520eb481785b90ace20c42c690190d120fdc3388a4d109a2ffc15243ad8b721774a6383ab0ace15cc1e286752a2e20c480c8e931bd638541ff884d121a45dc044439b87121774a6385670b7a3b44a1b839b078a19d4a8b883121de3a4c758931f1e8e2b821cdc5dd205e159c2de94c7286e177481494c70ace20c42c690191d621a241fb8f470ce230721c4c3890ace28f42ee94c70b7e20c480c83d121de3a4c758931f1bd643e4a228e1920510e262ee94c7073a0e6c1c4902f075615cc80c83ed006a02f4374902887130f1401d9030857f159c15b86511ea505be0cf83890bd60afc0b743898b62449461c8115215105be0cf82b728ba4f1c03a8651054a10ca001c16f000600ec565437b925623c2195c53106010bfe7639248830b06140c3940c84d719b474b422981123a8a0f1c2e706660732096c5af05c5013602c804d14dd01660968c79033e078c02c8c332b1624ec1354059965a078c0f38c732b1631d453781c901e208a416486830e5a1eb402c422983c62cb40f38c7314de07245248c5083c71a8c5968c6f03c631cc92b8c3314062f3c5d541e398de1a8c5968c772ab608a426c90f31076) (q (ReplayFast.packedGroup 6 0x3849a84181853a100a066c6470f46100c575408f8076023a05fca632256463a047c003036a038444080a30fae04ac32d80bf00da023c29580e11af608e2047c65b0c8e1c3c04787cc817f06d4070888101461f5432d8647017e3ccc38787a2817f02fc30696010376060205fc65b0d4a03343069601037606d435280e127d21f9c09582230cb6274422c845508ba3cac9bf85e31b120d0c18095cf207605b47ae8173201202fc8c8829a8377308c35292e70c1a1f9c070887b1e5601c48f88414836b000c17a4193856e27ca0c3c26b041505760f192cd02ba248c2d7923882bb0b9c19982e282770bdc27041039eda05746de8dda81ef07641604087854608b2001c08728ea000a029c65b010204ec771401f836a130ca894003810e014c0c38003060e163a001c19300f6021c0298231030e007c353810327e24fa4095865b0ace3c4c199923901ee23cc0b68239012e17a45dc84e30006067a0c9c08700a608c403d818701f6007e3048da9147a15d400f4187810e014c11891f7030e45b478d4187a1f2021c02986090ca201ec70081d7007e506204ec6790a45014e0438187010206f432d812b1e260ccc91c807f013a00ec0b68aaf0e02014a04ec08700fe0ccc04086a711e648e49668333013a0a1c87c91f7269a190ca3f8f0a830f01ec0818881030e0beca55825c830f01ec043808102063fec18a91f7259a52a430a821d010e020494387ff055a058a081c0870ca20782048c69d08861a6a043c087062a01ec3538f1306664b3491c809125f62abc08187e703be413c10d86e281230c240488087259a0ccc789831500f61a9c9698193210a061c57d80db23724a1c15681ba86130244966808724720ccc789831500f61a9c37194e125d6064c0ef821b862a45dc10f8e3700de452430a4091a472021c03d80910436538436e821da4720ccc18a86a725a6064c8bb871d018a185a10dc653259a0c5403d86a71b762a9c06d818704a6059a048cba3010f021c04880f780f60cc2076c14d0969021e04880870d4e0ccc91c88f303021a9c371831303bd0246199807b010e0eac02c86790c8e1a9c34e80910a6603b4a5180a30faa12743d140ed8d4e00ec095865b062619943ea872901da0bcc58980f700120544380949681ef04ac06840ed8d4e1a74048818b0d4e06f401d812b0cca1f54394869b0cb61f1c1e1893506120afa048c6a70d3603b418980f701222e2207bd303257a27d49b840918d4e1a6c30c869d00f6024429c40ed84361a4437196010d4e1a6c34e83351712528c076812b010e01ec35390a500762d6407b421b8d4e1a6c34e8335025601ec043821b1712429401d8b590cca1f5400480d10e022c248f5421b8d4e0fe2076c07b061a0cb410e80ed066a537c774818707ed03b610e832d061a021c03d8ee90dc60c84076813f1206009c10d856d1e3d0c8610e832d061a1a9c6ba421d8d4e01ec10e82f907010876186807b0d4e3e6c9154087810e48e2068c9f70012041461f408781a2021c18986a703be3c4c30e41df84fa0872043c8a90cb604ac043916f0e4207647ae84c91f31021e06892391e2605b406886a7184222a40b8903f0dc60ccc06886a700f61f9c96681710cb6021c1b0869113390346454865b0d4e0344611832106460ce43488321004600540ef960105e50ce6353832106660ce41fcd2b106c10ce60688321184622a432d86a706471b8c19c855b09c6024ca27432181a2308c19a831306661f9c04880ad260627d496442f998460cd419694df27060244a3041b7a09e0a8417c40d1915205c403d865b0d4e0d1c19992cd2472147c19183f927d20c8443582e5036e134c06843218d4e01ec45483f906464b341998335068e0c821fcca1508110c860b884d30a3e196c9f489f101a31394095903b1db23c3cae78fe901a22e1c1368e5d06410c8e9668f1300f60c8a19ccc23066a117479582f98a6637da03dc339259a14dc29a807b01c2196c35382f9062604ac05192390fb618441fc860d16262f0c96486db09c2413c07d8cbd132e12949a243f986660be41898339259a14dc29a807b0d4e0bcc95e8de685f30ce417c807b259a147c070812b01461f5439483f90076528c92480e50b0639744b382c90fee26521fcc0e102560d5c01d94a315f90ce618a92e5259a14dc29a8339209e1ffa19cc07b008a1b8a17cc32d1c4e0c34070865b0d4e2e5c34d812b268e0adc710812900760fe410b86bd047a194c2708d60853b2a1c8958b5c81c7038c4d4860112e1038e15880e329a218044b540e38076038c4bd8979253a260a03dc2f90ca21a9c03d829d0462223484491990b1604ac7b4928702160f0a14ec2f901c2196c270829c86130abc32e429d85f21c0409582f90cb60a7407d8cbf28ea0c2403d81bd01c20d5c899949b150d0c2617c80fb00f606f407083570ca2196c3538bc30c120a7499e812b2bda309c1848e590672101ca4d8a8909462a2a203c12b080e2cf49708626880f04aca4d433986ae2ccc61d8b8725b24bca184c12b06ae222c85c8996860f196c03f813a80f7194404086a70c124cf417c865b053a08c45e185930c7e15ac2b389ad25420c1c199869d0d360c248af8ab52ba2381400b861d012e01ec52f8dc11eca2552184c0810c12164c2b3864106a90c1e07084e085f3038432d86a728ea) (ReplayFast.packedGroup 6 0x311c93480f11962044465540f38c9e19443298c4724d203c4347863b05aa060c0c581090af2551c2818b9301f606044ec8cad024606e2074c64f0d1e1a1c329868d19d2044466b81830212551c07d892114d5033e327816d0ca2033c1a580f3015a3c4c15540cf82da03a407980ad0c9e1a1c32981290956033c36d40f38c9e09e414f82e901e504a6327816d0ca21a3c32980ad02e244dc8dc92872be6042c0948921027105c632886870c9e194c6808cfd0b8e13841ce88f528c903a6074816d8c9e194404b8095013203140df82a102da05c41a58cdb038f050408a87e9196905c63468170837f025432782e919c2045407187e910c106862df85c6832b19443278b8d15ea072451641818c9e27f2074c6510c72193c8bb9185054e03a413885c682f7193c60f4171894e036a0b6c651257a413c0ec41578ca205046628cdb021e3aa465841418ca2194c08a81111956070466440e381c6333209cc111196104a6327865319ae050465540f38c7a45a2074c6510c9e2142071c11119c1034632784bd019b072411640b5869632d204ec2d51989023ea0092fc80d315941614059816a08ac14b405381f63e141ad8e42803f023c1ab812b01461f54394877d00a6016400f8069167a03cc1e68a7080d3023c02980a30faa0d5c99f401f811e007c029835700d219dc0ab857d167901a6047801f00a615cc05181390fa90166047801f00a615cc05187d506ae04e433b815728822cf2029c12b019a014c02c809d0011016632d84bd01461f7c3a9865b011e000c5d28053187606541a6834f04ce1f6c3d987d50e521f4c095805901d231140348c430aca0a546f2865509122dac89581c7063e49fc0df81f50b461694309836f0759014e00f800913ae023c00f80a30faa1ca4095805906ae191c029812901a2038c3d1412980b20cf415b93bf02521a6c04888f3034247e2094c0030cb61a2c174948a80a7007c05187d30faa01640298105861e1e741c5812880a71ca408281bd00a615744d589f90586278a082d12b1355027601d810480b301fc02c817102da028c3ea808f06ae191c20f80a30fbe1d4c3ee87a10faa04ac047805902e202742cb8357000605ec61d8ba50b9e06040ca960521ba096c2a68689088a11345f78c4507d630ba0c0c08f003e04ac1ab89d516aa257a0bdc0a30faa1df43d4812b011e01640b8809d003e0d5c9e08105267227820b6c01f011e196c04e83572209016600f805905e606f40478f3301461f541ab86470f46055e33e867703f22cf202cc01f0006028c3ea872902ae034402c86b282af023c00f80a30faa033409cc3570cb6191c3d185fd0c4a12f2068c67b0c5e19dc578910105890336047812b003e033202cc08f06ae007c05187d50f1a01640ab80d080b30cf415b93cd042a2dec08f93bf07560f6409c93dd0a3e13f4279805882730c3c30681391d3a49b45c44139a46604e4343954c82af0cf415b93cd042a08240478b7b277e007c05187d50f760eac1ab864702ae1844ab18b3d02da04e402c86790f4631145a193ac82db183474e8c7d1711055e19e82b7279a08549df860d27ba2aac74e841081a304ac066c8ad01a1027626383ee80db2c0c3d14063abae012200fc08f00c6538405187d506ae196c00f84bd01461f543be812b0c5644cc31694730d3d007e1ab8c25003e253c5b24063811e196c36d80030cb6018c04e806d09110276047835701461f543be806329da0334095809d226503363168c3128e62caa04ec65b097a54644e24063811e0d5c03180cd0cfa0272066c0a30faa191c8b94063819a023c05187d50e5204ac1ab81e5010206f405f8062819b023c05187d50e5204ac1ab815703ca02040de80bf0199055e440808f06ae027605187d50256196c32387a3097a3ccc0bd88f716d5023e070808f013a0c5c97587e702ae0604346863d036a08cc0b6834303c202b20b6c3170fce1a94446869b012223cc8fc828302da50cc0854181813a023c352831725d6055c3f3888d1566060405581e18a6226820c0c09d011e0c5c97580e10fce06d411986a50006196c0568d8906860a1cacb41578fce1a9407092e7184606d4756409d811e1a9405187d50f1a0274a1e83112976147c08f8157030213c4a7b846f1855060604e808f0d4a038405187d50efa04ac02c830b1866314485994c51809055e004808f013a0c4409586a501c247740ab922f070e440c2868c3e813b028c0708003013a00240ab81e103022eaa0f0c0a30a1a2e940c0ca0b0091055e561850d159d027605187d5011e0384323809d15d61e8c13d8a86813b02740ab80a30faa1ca40958081037a06020abc0e11102028c3ea864702ae2a741c487a282af027430480e111020bc405187d50e52191c89581bd0f461f4ca8992b526ea49fa04ec0030d65023e05187d501c2191c10d808f13ae0274619408f8436078c0ab86a50006023c0f0922f063250f428f807f01461f4c3c387d50256038432393f30012041410e86792bf1087602c89db137627a20abc6a50006023c0f0922f06320cf404880e10472055c732421b8d06023c004821b0c023114a8c800884372b0c5648da3130d078e05187d5011e078c33e8683001215dc9d586051b162b0a0f1c08f014603843ea8647157a1e8c33c838683c3002404782f3037a0784a5581f883c3))))) (q (q (q (ReplayFast.packedGroup 6 0xb5468e8ccb04ea05f40008d1e8067003c00a86510d1a013c69180590a3a347c20c80331939016600a804f0c9e33c4102815080671014095817a801f00cc00780d1002a01646928cf11a3e08142bd86510c9e194c42f4059801e013e10380a68067003c328864f0dfa034400a868f0d1a0f14019804f00b210dc02f825f04ae031c31e868f0d0e1a7471d93b680bf0f140198eb100b210dc02783c5001e03fc06880150ca21a1c3278653003e1a7403a834b068e41146788cfb19b633bc67f80af018e098c103817508560e6c00a8169193a325c1128c9a80b30f1400785c50ca218e43278058809f0f1400785c50ca218e4327804f00b316ec2e3404f878a00cc00780ff01a20054328863d0d1e1a1c327868d0d2e0a1c1b0807504be095c06381b1022e0982019c00f0b8a194431c864f0341003e02c83ab00660f2c06880cf002a349c68080070d821d7c007864f0ca6013c2a784e0809f0f141e58d551a960da41d5868f0d0e193c329868d1aca10ac1cc83970942335c0c487e914d6013c144801f1056324c270404f85b60422019c687006610dc21a86988067016406886510c9e013c6b08cfd078e00cc2f2404f80b2003c068807d009e033c04e83ab00d61b043af910f00be0eac00a80bb1a42341468f836903ee04a205dc3ab040243940918d0906d206641cc8d11085a1a5c68a409d801e0b4408d8ce080d7005408d8cdf19b6001e100800680bf0eac67d8cf906d206641cc8cff085a1a5c681404f80fa01641d5800f01a200541e38d271a02033c10080bb009e1b04361910f0d9a4394689805f1a320844435806b1ace17bc6ac405f850a340400a8d270d1e1a340d8805f018e33a412f8ca724e6467c0a58cd880bf017c8de83fc80d700541e38d27135e213c1fa806b194d01f602c83ab001e034400a868f0d0e1a342cb809d078e42746938d01019e080405d804f0d861d6421c83a91ab2006c1b380e314d6120c1c783f507fe329c063807d24a60cdc73f825681c7194ca01409d80b20f4c2cb810e80b3003c328864f0bd633a40888d3705a6335a007c09d001e165c00a863901c604e41d583c5079616fc6aa8d4b1a4e0da410080bb23a21b04363875f0e460e6444e842b1ab23594030805919d104e68bc8d37002a1a3c343864f22b9048e00a8d2121ca342a071c09d01a2194432792ff1a010276007859701a2005404e8123075604e46788d0119f633f40678cf906d20504360875f073210b468185af01c633b20a0c01519e20e8c676811319ea0b546644139801e027409180330272005408d8cde8273080402440338756165c00a8d611a4a354401982010176351c02783690d821d7c8878399085a358c2d78d0f025306743bb4123813a194432781230bd63582091c19f07760ed46a0409d813a194432783c70bd502766b0811b19d1003e343869d002a043c69380d11a02080405d8d3f019e194434786870c9e33a41b0800f013a1b1c3918747044601d204ec04f0756469202cc0151a4e34fc1a482670c7a1a3c82b874700b234641118ca704fe41f406381170609003e0b980151a4e099c10080bb1aaa0274027800f0d8e10b421287231ace356482b90531a31043e328864f0bc904262cc886881e73d2c0ec40d181a20054328863d0d1e1a1c32791b905d20d9450340e992ca0e82068c0150ca218e4327865312ca346c0688d370bd617941e383cb0756165c6968d3301d200dc2e181fb063a109469788cd08b24daa074c68f0d0e1a3405a81190b01038e0fd826503d20e8a068c0151a36008e1038048802b008c00a409d813a0dfa00ac015033e193c3298f0709c6351c1de8d60819f00d40198cf8813b0edc3c44023a2f2005604e801500be008c02d8913256102d60208870814f193c0a8409d813a038c0538cdb019e071a053c0a7013a193c2e280b505d21944329810906960344079810f024612ca068c0a7013a193c05a865102120d2c074809d0ca2193c1a582e901a2043a091c64f0ca6072452d8a69149a03c4236848b14fd043e328864f0ca6318c60b8c411672146496b822717190426329801e81e71a1c327865309564c4436d40e9931649ac67380f302223352071c68f0ca646c4af940b581c603a204ec0b50ca603ec34786870d1a0274658858102220b54655409d821e045404e8ce0816b194c07d864f021202d427086db19ce045465e41098c7a193c9c5915105d102d605386870ca603ec084855b07921564328864f0d1a062c8af80e9004e005c8f482e9024609f42219195209e031437680db124202d2091c6510c72193c9d84109814e194431c86870c9e0f2c2ab8891031602247d340f38d1e194c9af896e81c7338434786870ca61a34071811503061604069815481d3338434786870d1a038c08a87e90b01029e07980a7025633a4074868f0d0e1a343f4811514d503ce32980a70d1e1a1c346812b01e603ec3808a6a81e704ac674868f0ca603ccaa3818301d103ce0958ce9021203a60888cd6819f336c3478653022a050465a818302120552053c0cf01d245143478687014e0d7c0c480e2814f19443278653188e49a407891450c7a1a1c1a980f305ca048c07d8157014e0654896872f0f0604e46628205022604a209cc64f01e20654896872f0f061944102811b025329e4534857b2441048e328864f0ca6) (ReplayFast.packedGroup 6 0x94a03dc001035d01ae000869280bf0004322403d80be01ec035803d1c2201d201ec06b00be00f403d845b013a01d4558935b09b2527c05295890d125062052c09d007a01ac03d805f00ea495423b864326b6251c350845b08a60aa403a942d0a2501ae03d806a813b01ec04e806ba4ae0ba4035409d80be00f422c807b08b6114c03a935b24aa13642358075009a294c351809d0d220584b008417285a0f643b6940d0a3e062c0ec82a5014a0dec0a6880f1ad212e43cd409d80021a4cad1840f0f023af203dc05f007a11644f7807b013a497c0ec8aa7259a000c0c5834b0149027604e803d08b64b44053800108e64b4401e83cb00f6017c22d81b303b248e410f80492ba2205a053d23915322e2204ec05f00f600f44f793cf08b2029a047c1d90a8501ee01e808f00f6520401f8c0707962472047d28d079638ba03dc05f03ae47dc15c81a9140d01aea63803d095e0f2c247828f2519017e01e845908a6116c23f83f50756011402f84d9078a0f2c17484af149e01ac0a3807900f6171c80c90231bd60da4058407b89fe023c2e0932c80d71834b0082e9149e12bc558806b09fe023c04e807700f600b204ec4ff05d212bc8f085c104aa1f1ca158492811f330c8df406b85d2171c5d78f4280bf497c02f8fb725f9017e342875c808b00045e1403d807a18340228b7100be13641e885e528ea000401e80450c1a10645b884d900be0f442f284e700ee23acb008bcd1802034c5e48ab100d62eb2022c045298e00f4306841900ee1d14b0088eb156201ac3ae84d9215a0fcc1e880ab015210f402580bb091a03e404e808f215e0ba205dc493290a001204ec001091a251c110808f05d20c4c7028f4a811f000417085ab2101011600094c7007a183420c807100ee58043a288eb249211cc7088fff07ca21b476f802d01a604dc8dc804505d201eea168a18808b0c4c8228b1305be0b941ac93b723cd00f6000808f1c220274a63807508f2492492f84ab203a4b444df92cd066a14dc03d8045247221cc199851f22c602b405d803d17220d2c9e794a301960a340b78d7913f902ee00088dd1e1616d4172409d800202740478e1124924b4405d86092bce4144a5782c7007a01ac807893d21560d441aa40bb811e38442f28075008a48e4558885907a102765ce808f800202ec04e808f298e182482890b716e20fcc05580a90096030494f80d109262984451835105d1034601f848d019f0004a6140c18c125284a57817f127a3b9a05dc08f016b18246c9408f813a023c91c8074813b495423a84d9011e0f5c1e785df234e5292047c001011e495426c86432a9a104434495890a95023e04e808f203a0cc42d683cf013a407419894c70169029ea5180a6816b528c9e780a7800604ea04ec0a7013a000401e82e900ea0b64a63828f2985029e249863f0c8610ec20d408f811e0f4485690b700e902768288074811f000404783d707a2123485684410822104c8f9868900b600f48e681df0c3a3b0476f9082811f124c98c864308ee0f4442c85b9140d01f600082b729c201e4a76808e80d7190c41f8f0a80bf0f149c4404b8fd2012c085405987ce12f2027c0010d5a1ac201cc4cf033d00d600081068067083c92440158926083c007c001061e0adca5c81f10c89002e220917a8003193c0a88001006a002c328865303f6070465b811519b9002e01c80150ca2000401a8033001e193c6918d171a0a07fc69385eb1a3e165c00a804f1a4203040058764809f00541e48d25002a19443298119038232e201cc001001e0054328864f007207640d59159044647a40178041014e013c6918d05193a347c65c81ff23b610141dc8d270722067c690811907923492027c0a7007206ac8f48041005e19440ec822322b200cc000800f0c9e081c0fd8d0d1932342465b8d1323b610141dc85eb0daa0e443bc8d0b023241fc2d683c91ac500e6000864f02a200d601a820103f633b201ac01519e207dc682403380020054328864f0bca171c6938d1303f60542000c0150ca21a3c327868d000217942e392a51a4e00cc01a8d0104ae08045064035802a1944347868d035203ca019c6510446076400a8d271a02089468c4007897a10a402440018c9e194401c800103b2013c0198597001e00d42d785eb000e0eac02c8d4e800f033c2cb86510c72193c2dd85eb0756017c6ab8d4d1a0603048c9800680bf01241008cfb00be33e201cc04f0066003c32885b10b7235746b38049040234dc68091c30a3a0b4416a8d4b194e34fc01c8cd680bf03043b28799084500060278033001e194432780011a9e35542d785eb1aae0eac02482011a5a33ec28e82d105aa35046528d3b19a200e6202817d07a90006019800f000216bc01acb3115cd0006111804f0b2e003c32886390c9e16ec2f583ab00b200046a6803501821d843b386cd0d92476c0038ca90a3a340a000c015001e2b4402785970ca21a3c343864f0d1a12f40248201000233d4695851d016a328401c85808003088c32882d105aa00046648ccf0a3a02d464a8cab007303ac01c400184d219440008cf71a7214743708ca2800309a40be83eb07aa05e400087d11a920fd41b3951f1a85016600a8ad11abe351413480011a620b4416a8d3d02fa334a027c0330b2e003c00a8d271a4616c42d780bd1a4234a41d98d1b05a2)) (q (ReplayFast.packedGroup 6 0x153c7a794a50196011c07d9403028e45f484a801101f2023c071805f250e551407e82cb05ae00bc62a8fed1faa00dc9bd86d2811f01dc2a78f4f01c2011c26b9403212a0104a5280cb086e190405080d10b4e048c04740d180ee153ca528437075d02863208bc7075d0046070804700ee135ca01909501f6153ca528437295a3d3c26d804106820c440d692d300223cac17e805f075e159c307405b8d220042023c0a100ee153ca568f4f00b6011c03b854f294a02840208f4f019603843548183287a058c0a2938b0cda039c506404780ee153c05094ad1e9e011c02dc0d100b62742068c163024e0174795404780ee153ca528437014201047a780cb09b603840c1846302d6058c0238311028a14248fb88208143010403b854f1e9e529406584d7014242d4380804905a20a8a050c0770a9e529426b84db0cda382c05040cb86663f32050c3df033d01de3f7883b0d52028403b80d1184101de0508049008219cc15287ef00ee1aa4ac484b10d7e190c15d82cd059e006c79c817a814301240208673054a1f9c03b86a9026602840cf958908be115c0658da081a3308c2d68247026d032e15481ed268502863f7883b01de0fb416882cd035647e2043c0e1030a1424464813e80ef1fe441d80410ce6076415281e7033e43e435482b5238237cc03b858b26fe14c40438463012e4a7c0648120810f0384a0c4077808207640f386a9056a038401f80cf274e04cc92980c70b96126424a898880831aa403b809d00ee021c3f7883b01a246e405094a521c2063407080cb257a0b448e28531021601045ed8281051501068dc896501d2010424a847d01fe053a074c1dd00f6149c2f340d1814201dc354888d010e075487087ef05a61d740ce40a1819601dc043883b01c21aa405082b503ce182c44681d303aa161c21b87ef0c3a025c231841718b603441f882cf112102860748697019614cc28f8087107601dc30885c501c21aa495e89651d6e05fc0cf85e7171211740bb804901c202820a7c48f033902868dc813f12ca4af402681890142053c23580b882ef0c5c95b806b040609145b040a1837a013409f89e70312053c02082bd1e6602847998b3d190e2e3c2c28c1a8143028460a8b5f0a8a2c42050c17707b6187c0504189939227dc4f1888713f505fe074853300ee021c41d80cb12ca3adc95e80e10d5256245ed894d031201040bf418980ee021c074853323720baa074c0870d52155a065c0cb010e01dc41d80e912ca062400594a483131aa424f40e98d520ad40f393a68197021c09940c983f60122043c4d700ee032c354809d01fe136c2a780e9294a10dc0cf80870cda24d40c4846301921344024418981961834b0089d081ff0c5caf940878312135c07d807709b6032c2a780e9033e021c73683b11ce5021e07f80cb0a9e3d3c26d84d713a242d416880fb01fe2264114808681d352949d3917d1c1616cc41889648197136c06593a7052601dc26d80cb274e308c07440cb89b6068203bc19909ae136c03b80cb0192026404a81a9074246b4a0188b109b6067c26b81af0cda068a0d7c701032906a60cc84db033e01dc06580c9030d06860c3819e833301dc06580c90ff1032e03b8547019619cc15540cb80ee032c354809f015214c411485588197136c0cf8547019600941d0819908c6061a0ccc0450555032e2a380ad036e451203bc6a900ee0954065816f294a450c4e5807704aa032c0b7937f0e0e06644e089d108c505be07085330655032e0d0845f019620ec03b8255012e025404c87ef26fe05bc20586a90352383487041a98522179a0b7c6a9035206ac34b82d10a4e05ba0d5d0e10b4e16bc02182e48353038415c82cb0bae4d920d0c8010197135c04c809500ee095407080cb0a9e3d3c0238525035219b40d041a9a94a42d41d785a70086068a0d0d0b505a2150a0cec0fb112106660568e7f2ab1065617783c08313135c380407780ee272c354818900e227444e085590a6202b40ca8d89050e150a0cac66d10f650b40e6418980ee136c35481830ab214c40cf8187274e4b9c0cf8187274e04dc0c49091032719b42d882c0831318742d6886b0a85060e26d854f018e302c231417d89b61aa443d819f0bce3084105407793964dfc299853102fa025c43d86a913964dfc298853302fa025c03b80e1060213bc0e58073111a20ec2f387f9078e05fe0ab817e83030c3c7cd417d815a031c3fc40ef9f1e3d9203bc9cb26fe14c429980e10d52156c07780c7015a05f41d5846300ee1d7443d83ab0fde19cc2aa818107da0b4c81a81831be601241a48b951ec9060e431804883030eac2aa86a902ff18d4117417da6fe14cc29886a90ab6031c056883b033e1784ac484591b1224040ab8287009205ee6fe8f6480af44ac89681bd00ad05e6070804c800300040c94175800222920b8c001090105be000865e82db00043ad4169800221520b0c0011765055e0008ab28173000405c415580024a820a8c00111c1052e00086ee8283000451a413b800247d2021c001008504e600091c8826f000450841298002256a046c0010119048e000823c821f00048d041098002233a083c001121503e600088c081e7000435840eb80023dea071c0012b850346000954c81830004aa440bb80023b7a058c0012141029e000933c814b000493b409d8002) (q (ReplayFast.packedGroup 6 0x48d44e88fc280af09443cb4033813201c422e9234801f01e43238f330baa01b2004c01f001e015c0de80d100b200cc07080088067007c02c807f001e015c0de801501461f5439480030cb600cc25a4009809a19e400f80a30faa1ca432d8647010e02fc004912b134a1e8a02cc0d1003e003c02b81bd0cb62e7401d84bd00fe028c3ea87290202279c0268679295650e202bc65b019a0bca007c015003e000c32d800f00ae066c9688234801f4efc49e800f05d2164202bc1bd003e028c3ea87290006196c25a86a500fe2234174828f008f51fc067401581461f54394801f0006196c04b801500fe032c04081bd006602fc04081bd003e028c3eb812b0cb6191c0f78059009900ce0e982b7061e00cc0234015812e036c02b801f0076028c3ea847f025601e43238b37002a2e2c03688f71e65015e05187d50e6a1ca403c85150a160134a768b37182a015c5c540db80f227dc03c801f0076028c3ee87a108fe04ac00480db2c0a318400a86570a422e2c05c871e81b7000c03c8bb0812f000c32d807501461f5c00f864701a20204a558b9d012d034600f800301950336304803d2611032e01e86090cb6067c095807f176a17a417493fe80f301e430180091e46012205cc0e5011f4924026407980f2023c179812b014606f43ea87a90a51023e05c80cb003e01e40478b9f17fa0fecaba90af181a55f402640cb811e196c1a3835d017302e40048079003e028c3ea87d317fa306c32b89b6817301e45af4095812a08ca03cc079036a023a03cc0cb033e002405187d50f761ca43d4812b011e088c03c80cd0d06158c3e481bd039e02e42b0857f01a2036c92482ff01ca0f6416282b304dd036e06880b901461f543d480cb033e4ce45b540d181461f5400480790e5244b40729249003d02e600480cd02561a0c3e480a30faa4c3433f87350e52023c05c80d101461f543948009171e44b4072924900f102e602b80b8819b036c0668c6881b7028c99f87d4819b033405187d50efa032c0cf93c1097601e4004867d13621a7a066c0a30faa0334a8685fd171d033605187d50e52002489581c90ae6407c4a7407980f2002405187d50e52023c066912a80f3002406d81c9003e023c05187d500f222040748a290bfa0972074c04d0a22256206dc12b01461f543d49325171d01e6306807901b64c64a0c40db80f20c5c30680e523d606f4974802b2831034652b8d8b12d5032e01e800901461f54047860d019601e4068926b01ca47ac0de84ef042a036c9b1833b094d036e09a898c81a3023c01e80cb0012028c3ea87350e52015c3dd87a90256114406891eb01e22da2068c0a30faa1eec095808f0196002439a872900ae1ea422880b8819700f4380800901461f548f581c9045a023a05cc1c9145102c695e935c812f07bc026408f8d5e028c3ea87a902562c249928ade80ef140402640539d9e0132027c6571aa5004e75287ff053e0a8497d83150162093c0b3801324f2045c7f9401380260a8414f83150162093c0b38053009a047c12685a9009e12ac26a80db1912311c64790cf183d014e97d812f0eae324c27d95f48027014c00982e7062a014c356807706ca02742f5854280ef014c127813a8027004c12780b080a70c5402786ad02ce20340298315244e059c5df92fb095242f4afb83e9209e2abc19780b902a1014e008804f062a1ab40b480db02ce203491386fd0bd620a40858db6802b014c00a8c3f061e01dc30690f1012e023c3518c7b18c232247eb804d16fa1b6203bc097033e023c59b86771e6630540658c89025601da065cc7b0c9a44fca2f8bb081431834087408f8022023a04bc0970142023a03bc07718c1028635190f2812f102c047cc89010f000c1ae40778cee31ec28a9066802b005430582b700de102c0e28bc680df007c623404786065094007833d127a08da019d4250066003a00ac047061e00549a38329254a15e200ac0470816011c037942517920052037c60b061e0adc0374053861e0adc6438c450c16011c029806f83a6085ca77934706e1014ea128bc900ee139c01e805301ca323c25e8e4d00dd01de023840b284a323c25e8081037a01bc072938080df4f4c0514053891e0c3c9d984e728fa19ac8074047a84a0adc0b28bc68083183405840378b56017a017d017202213b477f401180ee136c0cf8011030e00dc03b802f09b601048cb802b0036011c85a81d70a864eec16890e0808f01dc01784db232e006c01591a5006e010433685db0b62076c1604037805e004403b84db033e061c01b8025232d00de2a3802f0a6614c405680c500ee004426d819f09ae01040c391a5232e00ac014801b2806021c0b18037008e075c242403780ee135c01784db0022067c0c391972806469401b80410cda176c94c81d90b9a014a01bc037012e01dc008931d00de18240be406f80ee004426d819f082242640c3403780ee135c008931d005e14c429980e1015a00dc0378413143a500c84b403780224c7401785330a6202b401b808f00ee19b4017801109b6067c26b804103b202848d29099082603140c940a183b203ec7c385cd2735023e01b807709ae004426d819f0082011e0ec80fb032a4d141b585cd0ba63e5c1dc8f92806f182403b802f0022136c0cf8837234a061a017c0110d521562008c07709b6067c26b804101c2) (ReplayFast.packedGroup 6 0x293c00382e8801301d4003c0330012001401e80450082001ca7080131dd2537c8ef95068083159c11886091e364d2c08640078d4e0014019804527e201fc01e81d9000e1bf42f58f75009e01fc0028033008a001c001803d0dfa1a9c9f881d90bd63dd4095854500d900ee0078076806b00cc061911502f61392004c035006600143538609001200f4200863f008e502a01ac03501c2171c25e800300922d5403f40358b8e12f4001801f009205dc0364033897a02fc037803309c20d5c81c803501f600d407880710102064471a4035a5ae007c036403382f204ec0bc8679000a1a9401984590ab214c401a80f329c200ec73280b5047d00ee326800302420e0c3e680791e52016201ac6a5000a00cc22c85590a3e05e433c864d01f200d402080c5028a004e00286a5014e060c3048012806b03ec07c86a5000a00cc22c85590a3e40e401a806f000a05e433c882707b23994090801c806b1a9400284590ab2147c0bc80db006a02840778db500b202c40c7803b1c6500ce00286a509c6155c2ad851f0a6611740b7804d01f2012c352833d277e00cc15b947b26be47e2025c04b02f1013600286a501e6538403792d700d900ee29d83f525ae4a14413877b0f0a0f6420e90cd0dce1bec3988e6529ee047400180bd28a606943ba86eb0d9a4a0c3e28158802b050c0264005802a14ec002867b0076025425e813f0c9a0ac499187cd0fca06f43bf806300de02fc36d8299105a000c1c2877100fe01a4097406380c6005429d84bd000a04fc01d867b056202e486c4063802a14ec25e8005027e00ec33d864d0fca433404a81ab07b601fa00ac0bf012a01c40bc850f097a1934002867b0076426c0328015097a018c002406580e205e43528005097a0254032888d00fe000c1ed8083225a1cb439387bf219a17c48a58e82810701c4352806500fe22340018561007605e42388005097a0ac404a80cb0cf6039445880f100de21ec09785c70cb21c3440283e080cb01c40bc80950a1e001425e803b01d24912019c6a518462e24056833f0d350016002806d012a102400f8033054a005425e8049010219340e1823b00ca020c6794033851a0b7408b400580da285400280e1097a00ec0ad803316f6047ca4a80810202054a0adc00501d1024604891ce826b06348e7403785ae00da098d0c522c904a68108f0109da406a04bc6410b7a110487540878c1a129a03ecf0d20be13b482d406580ca0a9408b8c9f047501ce785805e803f5384002c311025201f40e88217041252ec09a811f292201fc00f800300d6021c30893dd0a3e025c098807302b60012098c01f000601fc15b83112976047c09a81d1041201f4094806b010e18449ee851f012e085c0989491067a05a400d892f02f904a603e8311297604d408f833d003e000c03f85610d1204a4a1e41698622524419e81d1042e3df403e8209297604d408f807f003e000c03580870c224f7428f88c5012f17f404b407d8c1a01f204bc1fd02d2025a043c6a5003e000c03f85fd0ac2192409a808724e104a634d851f0c2204a209dc50d00dd04a68688094821f06bc812401f827601fc0c581e50622182c0878087097a007c188810f0251062e0f28094827704d45bd412987b619dc1ca81aa824703544614013824601042e3812f0006004c09081288247000c0918049025e004c13b84bc8253157c00a95af0979031600985fb0252012e040806d1c3602fa009c01300961c02009c0e5177e004c06287fe80270ccc00986ad062a0d8415396090275012e96681b10316012a0d8c0e5092a153c0d88695022a037427541b181ca20120d7d02d09da3c0a0d6c06d248a12f20d5c07120c202fa0d4c435239d021e285850f010d06961d5844e833f0ec40cf41a3876e067a0d0c3bd033d06761c9819e833713a423e419989d243da026c5070099065627c804c832714dc026418989f6013209ac1350099061e2ef8548830b1a8c258418385f21c4a0c0c011034905fe5dd819e82fb38845cd4107850a041a0b0c2bb02c105a6287862081c305a4070804d0a2202020bdc03d033e18242ca81a700aa4ffa0bbc54500fd05a6040851700e105969d384df0265054679e866d1ea1022e045819e80f72ccc5c3814d1879015e03d8662809f013c1068056829f2ccc45a8b868007000c6444145800618ca09fc00314d904be0018c8c8257000c59f412780062e42091c003224d048600183e2822f000c9e341018006442207cc003124103be00192f681d3000c37f40db800651e2068c00329ad033600194088197000c4a940bf800631aa058c003169d028e0018bb6812f000c5f840958006307a043c003181d020600189fc80ff000c647407980062b12038c003190501b60018b9280b3000c5b64057800628b2027c003141d00ee001960280670cf49cf87e70d4a038415b9361030208dc835812311e5007e00185ec802b000c571400f88e60132004c03d0bd25492001c01f001e002400a80030cb601d4058831700661a94225808701c2013435280f301461f5c3e980790c8e02546d6887b16b6304c5868bf71822013a019c07918f5003e004801500f231ec00f80090cb6000c03a803b0162028c3ea812b00921a94070835d001e00f430690f10bd600cc10985310d3100ce070803303761f9c35280ad1b1209f4143861100ae)))) (q (q (ReplayFast.packedGroup 6 0x52010c04b0042005c014847700e601448d1849280a3028c5728420809700440294027804e03aca878160802702fc037836d0b6201440258109002603cc05b874a805f009c0f980f1005d0206a50893d2576079494f90f9051e3b2c7b3407f83b205341764047813201fc04c80bf00f24c641d08065008d01fe05f80790e061f1c1d0836d008e034c9bd80c880e3179c051405389be02fa020cd7d0c9500be9bd884d00c646e2011cb33098a2c5a00fd04d1ada157c59d4019823a01c2009c06905810016002807f002602ac0208081026616b409586988027012c002807f004602ac02c848d003e004c02080bb0c82035c04694cb012e024c00c802f00a6012200cc0190cc5004e84c80a5026e017c8cb809f015200ec73a8123002501fe002801109be01fa046c2cd011901fe0248023000a02ac0208081021e04cc2d881c10b8a049c03f40ab800a008c0558129026502ae0258023000a016409791a5074a4964014801b06ee0dd407e83a7015600ec0548199002504be0258059003f04bc0d0801e825f412c0d1903c825704cc247843f0c8604da094d28128060e92093c2191c1e049a03fc6371f7d0106002804b00fe01041df412780963e5c02c8f948007059400141218936000a08ec5470005046e0f380028233057c0014117839a000a08ac49f0005044e0c38002821f0ad4001410d830a000a080d589000503e62428002807b00f429640df81be000a078c03d233503be01e8d7e81d300f463840e3977a000a070c3af0005037601e914481b70aa400140d3807a4c5a068c6710005033601e8b4a8197060400140c9807a206a062d55f0005030e01e8e90817f1fbc00140bdaaaa000a05cd509000502d68ff80028163529400140aba8fa000a053d40d0005028e85a8002814320ec001409b807a46fa04ad0f30005022e8708002810700f418c40818cde000a03fc669000501f6351800280f313640014077807a2e9203ac03d136501c601e82aa80df176c001406d8bbe000a034c03d0549018e2f0800280b319b40014057807a2802028c667000501063358002805700f45a640058006008c002802b00820124028805700b21f1c92b80fa80b3000c125831700c601640e040638006495caf9405780a63d8c0ff8f9680a300f4152804180a200ac7d1800500ae401a015c051009600ac16a8eb302223cd2015c04b0046001403182d507ae0f442db80e30006008c26c9287008200ac75081111e31018e001827903e64fbc02cc4d907ad00ae1028048800b000c028804b0cda177c02c806305aa01a401e8c7104f207cc015800480d340140898eb280c7000c025866d00c501660288023009207dc00185e100da012c336805900d101b601e82a503b23dfa02cc00300961784334866d00b202743e39093049a2f4c1bd4069838201667ca811b1e310146064802300a2016400192571d521364031405980a2008c024820704023e5c034802b00b101a600185df009619a426c848f0d7e2fb2031cfc702363c92028c05100c6012402cc0030096081c1008f971ec619b42ef81f3059a01640994063a7de008a028c02300920a34103804b00a23f241e88ea9224a03ec30582cd062e226c8ce805981560302028c0030bc20702011c0030046014409e4023807a016473c82a50045016673c8023007a000c02c86a300c64b9cac5919b1c660904032c03d175d018e34a800300c639e402580651cde1a8c16a82d326be392c734869b1c3a167403490411cb6395c103836280d3000c01e8547233605240b181ff12d1019609c83a880c700f473c8c710047008c72d40598006016473c813d043239aa02cc1a11cd5015e0ff804880ab00f45d4405383ee08147e4405182360464719404f80061a8c70581870d321a6c1cf8134809b4e9c001404b80963cfa01cc38d007230ea025c04b022a3aec73180d306da457c84c935f0fd2043c054805328060e82025c003007a3cfc08d81151d7640ac73184d901a6468c943954500961fa48058f891bd2051c8a28ff104021f62025c0fb1e7e04547314047800612ac045866d02a2067c79d4045807a2be2008c011000501060018e031d7619b40888ed4807b05740014035986e000a019d4e908c100be7cb81a11f21007e0cf90548027004c00f809b0342410c2768f08803f026c0d090488027219406e807c800f001c0174009800614fc63d8c5903922922003c19f025100161d48132800700240658071000600cc0038abf000a1a9495684e726762f2404e848f00a24142004c033001200f400240098a76000c0038033000a52849568bc92a0d001e0228005000e00cc007848f007a13940bc800781a20014004801f000600cc304803d017e0204003812f176a004c0ce85c51c5e069c88a84e500aa063c79e40078066000c304803d000e36a408b80b5054a05fc12c8417086208fa009c0330006182401e8bb50bd200d2004c00900da142c07080030066001425e92bb037a44ac39380bf00e20ac433c8471000a000c30480e124ea5284340887b025e4f0c03f4009800a12f403686790562000c01990d9266630f2001c0bf0082002403f800501e61a9418b8013000619242fe804700e2142c1ee80e50359011e00280330026003c02b814a808b001c051404181c2004c0018649019a049c25e87cd218601b4074912c8027) (ReplayFast.packedGroup 5 0x7ac7b88eb91edd00d60888e98805b004429781eb005a05cc1368327064a19ec86c8197166500b64848fba803b001c006804900b200a41e8802b002202cc03c83570636053c255819700aa01dc066801c8057001c168886b0115009e014807900fa027407f401babd6226c086400d800e00a403c804900b201f4016801b01f6032c0158317001a205c44681c0801b001c07d80cb05a2009c05380d9001a551a015c00727de0394016844500b212ac3e0881705a2009c06d80a708d603e428f94a3111e00ac990801106ae01dc34f8120805700441ab8b33187603b496a94728037001c0168029088a004403c8357095601f401582d1004e02f404580a70c7e0a1c28f8035019653ec0068163018e1194056908f0036064c447867929461fb403d4035805201e4024801100ca001c016802f80b21c0471c402d823a026a015c00700b2004403c8049024a00ac032800700b2012440b802d017a00bc0b1935f05ca57cc07f8691109100be00880c7007e119407180ce805b001c16980e6805718fc32181190086039a014c0b70091004e008807d0025009e00382d102da022a012c0fb04461c04012802700d20214024802903b201047204029823602da013c0250e0203ec042822300d20194714402580921c0402281c305921cbc3c1807700aa4c6c03a4021800e04cc02c83728037018ca924009800e04cc02c83d0800f0024051800700da02fc03c801b00a24e2c013954480370024051800700da045c1a18345021600bc02440098146001c03680bf022e0cf418d806300f2223c00883570956006c0108009032e0d343a680250efa1e8c33d862d16d651cc5794025800e028c0318f328013001c0248011017e01e41ab8b33001230ea010c045017e001c03c807700aa028c0368117067a00441ab92d70055006e051800700da02fc08b83cb0826006c0838343068a018c043806901ed006e05c80a3000e02fc03680790c7e0de4013819b032a038200ac0b1086e0382009c091014d001e05180070026045c053812d0115001e02580bf00ba0094030809f018a00ec1d0800680270d14025802102160cf4008807d00a2004c1b6801b08c22ac400a8071276652bc50280828027012c051804d022611d4009401b80960d0c008836d08c200540408070802b012c1a28021021602fc5f3801380fa034402583450042028c00880370026006c0898131171248b40234013868a012c010810b00a2017c15780a3006e02ec03e80d1067a0c6c008802d03ba004c230803515624c641be80f326f60394a16815500fe031c08189ff2aae015a009c021067a012c051801106da013c84c808f0026)) (q (ReplayFast.packedGroup 4 0x2403e810100d200140e080491eca528c9f794030ae2037c008835701ca02842e285890082007c70b802280170024a018011000a000403e800b0042034c2308171007215ba005c001014201f408986be8013001400080a1002201f400b80cb01ea00243218475001e0afc00981990162002c00a80950c32008411f805b0065005600a8132802f000400c80170eb9006602486a10e0600440008005014201f48b6848f0c86003c15f80131b4202c4044800b0265004e0d4800d822a04ca004c001091d00160038001014201f4168808b050e16bc4794001800e012402c8011005201e4006800100d2001400991f7250e00243488273000e016403c806923ee4a1c073400983b2006c0044013800e01640248029000201a400683d10056205a002c0fb004a00f44458e38800301f40028105067a50f4555830f26c6022c009818900010016008800500ca0064002807d003a0924077806a803b001c014807901f600bc0244019800e00a4002800d0092016400883d1005601940594005800e088c0068011005201e41ab804900b201f40a380f3062e0f4401393770056205c06e811d003203c405782430062019c56b816b0d9e1b2c059806b02ce0394a0186c522461cfc3aa8f33286e030c08f80d5000a1afc0cc8597003a0b94157802d006a) (q (ReplayFast.packedGroup 2 0xa002c0a700120014000915f11d9003e03e9443000200240ab8890801b001415d814105c9002e05e800500fa190415f82e50182055c00080a1002201f403188f3089204ca004c0090002002c05a81c100fa0404a0193ef000a15c40ba80df2a8a2394007825501d2047404d800d01c1003e000800b016a) (ReplayFast.packedGroup 1 0x40048891000e000c00080a100fa0b4c5d3808b0b4e010a001c00700060b4c00080091121000e005800d000a0004050800f00c6004403e88f30892)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33037 : (runProg 6 (evenMask 217) (s33037,get4 s33037 0) p33037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h107 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4058 u90 90),Z7714,(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R Z5060 u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1934,Z5726,Z1934,Z1934⟩,⟨(R u62 Z2781 62),Z7042,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z297,(R Z4276 u90 90),Z297,Z297⟩,⟨(R u71 Z1169 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,(R Z5848 u117 117),Z2147,Z2147⟩,⟨(R u62 Z3189 62),(R Z7188 u80 80),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4524,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1490,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1490,Z1490⟩,⟨(R (R Z2342 u110 110) u125 125),Z6394,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3498,(R Z7355 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),Z4931,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,(R (R Z5563 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2582,Z6896,Z2582,Z2582⟩,⟨Z3712,Z7518,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4096,(R Z7751 u28 28),(R u65 Z28 65)⟩,⟨(R Z1075 u117 117),(R (R Z5086 u84 84) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5753 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),Z7067,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4372,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z5236,Z1222,Z1222⟩,⟨Z2207,(R Z6062 u28 28),Z2207,Z2207⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7210,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z603,Z4584,Z603,Z603⟩,⟨(R Z1574 u27 27),(R (R Z5384 u90 90) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2402,Z6506,Z2402,Z2402⟩,⟨Z3548,(R (R Z7413 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z819 1),(R Z4970 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1813 u107 107),(R Z5608 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2632,Z6927,Z2632,Z2632⟩,⟨Z3762,(R Z7578 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7801 u98 98),(R u65 Z69 65)⟩,⟨Z1106,(R Z5138 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2022 71),Z5777,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4414,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1296,(R Z5273 u117 117),Z1296,Z1296⟩,⟨Z2253,Z6162,Z2253,Z2253⟩,⟨Z3351,(R Z7265 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z649,(R (R Z4663 u56 56) u120 120),Z649,Z649⟩,⟨(R u127 Z1595 127),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2469,(R Z6602 u98 98),Z2469,Z2469⟩,⟨Z3608,(R (R Z7449 u28 28) u80 80),Z3608,Z3608⟩⟩,⟨⟨Z871,Z5004,Z871,Z871⟩,⟨(R u4 Z1837 4),(R (R Z5660 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2664 u123 123),Z6955,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3823,(R Z7608 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4228,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5159 u84 84) u107 107),Z1129,Z1129⟩,⟨(R Z2077 u120 120),(R (R (R Z5804 u56 56) u107 107) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7130 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4472,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5308 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6310 u28 28) u80 80),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3390,(R (R Z7299 u80 80) u98 98),Z3390,Z3390⟩⟩,⟨⟨Z695,(R (R Z4912 u84 84) u107 107),Z695,Z695⟩,⟨(R Z1656 u80 80),(R Z5542 u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2512 57),Z6694,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7491 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5025 u107 107) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5699 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2706,Z6990,Z2706,Z2706⟩,⟨Z3866,Z7673,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4068,Z7728,(R u1 Z13 1)⟩,⟨Z1023,(R Z5066 u84 84),Z1023,Z1023⟩,⟨Z1953,Z5733,Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z7048,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4283 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5198 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,(R (R Z5860 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u126 Z3201 126),(R Z7193 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4544 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1498 u125 125),(R Z5365 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),(R Z6418 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,(R Z7372 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4938 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R Z5573 u117 117),Z1726,Z1726⟩,⟨Z2593,Z6900,Z2593,Z2593⟩,⟨Z3722,(R Z7526 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R Z7757 u28 28),(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5111 u84 84) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z5757 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7071 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4382,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1232 u120 120),Z5245,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2212,Z6098,Z2212,Z2212⟩,⟨(R u126 Z3302 126),(R Z7219 u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z623,(R Z4600 u107 107),Z623,Z623⟩,⟨(R u91 Z1580 91),(R Z5390 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2425 u63 63),Z6530,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3564,(R Z7420 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R Z4975 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2642,(R Z6932 u80 80),Z2642,Z2642⟩,⟨Z3776,(R Z7588 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R Z4192 u90 90),(R Z7809 u98 98),(R u12 (R u4 Z156 4) 12)⟩,⟨Z1113,(R (R Z5144 u84 84) u117 117),Z1113,Z1113⟩,⟨Z2041,(R Z5789 u107 107),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4432,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u12 Z2257 12),Z6178,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3359,(R Z7270 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z653,(R (R Z4699 u56 56) u120 120),Z653,Z653⟩,⟨Z1614,(R Z5512 u107 107),Z1614,Z1614⟩,⟨(R Z2478 u64 64),(R Z6618 u98 98),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,(R (R Z7464 u80 80) u98 98),Z3613,Z3613⟩⟩,⟨⟨Z879,(R (R Z5009 u56 56) u120 120),Z879,Z879⟩,⟨Z1852,Z5666,Z1852,Z1852⟩,⟨Z2670,Z6969,Z2670,Z2670⟩,⟨Z3833,Z7625,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4244 u56 56) u120 120),Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u120 120),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3115,Z7140,Z3115,Z3115⟩⟩,⟨⟨Z446,Z4483,Z446,Z446⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5331 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R Z6342 u80 80),Z2295,Z2295⟩,⟨Z3441,Z7309,Z3441,Z3441⟩⟩,⟨⟨(R Z703 u110 110),(R Z4916 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5547 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,Z7500,Z3661,Z3661⟩⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z5031,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1908,Z5710,Z1908,Z1908⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6996 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3875,Z7683,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4079,(R (R Z7742 u28 28) u98 98),(R (R u1 Z18 1) u3 3)⟩,⟨Z1046,(R (R Z5075 u84 84) u90 90),Z1046,Z1046⟩,⟨(R (R Z1971 u98 98) u110 110),Z5738,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2825,(R Z7053 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4300 u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨(R Z2186 u98 98),Z6030,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3208 126),(R Z7198 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z4559,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R u126 Z1536 126),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2358 62),Z6438,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3522,(R Z7398 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u12 Z771 12),(R Z4944 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1735,(R Z5582 u117 117),Z1735,Z1735⟩,⟨(R Z2610 u98 98),Z6906,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3738,(R Z7541 u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4142 u84 84),(R Z7764 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1095,(R Z5119 u84 84),Z1095,Z1095⟩,⟨(R u71 Z2007 71),(R Z5764 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z7076 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4388 u107 107),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 Z1242 57),Z5258,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z6110 u80 80),Z2245,Z2245⟩,⟨Z3318,(R Z7240 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z631,(R Z4614 u107 107),Z631,Z631⟩,⟨(R u91 Z1585 91),(R Z5397 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u127 Z2435 127),(R Z6550 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3570,(R Z7428 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R Z4987 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),(R (R Z5640 u56 56) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R Z6939 u80 80),Z2649,Z2649⟩,⟨Z3783,(R Z7592 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z194,Z4206,Z7823,Z194⟩,⟨Z1119,(R Z5149 u84 84),Z1119,Z1119⟩,⟨(R Z2053 u56 56),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7107,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4439,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),Z5292,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u12 Z2261 12),Z6206,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3376,Z7276,Z3376,Z3376⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4723 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1633,(R (R Z5529 u56 56) u120 120),Z1633,Z1633⟩,⟨Z2497,Z6638,Z2497,Z2497⟩,⟨Z3618,(R Z7470 u80 80),Z3618,Z3618⟩⟩,⟨⟨Z887,Z5014,Z887,Z887⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R (R Z5677 u56 56) u107 107) u120 120),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2681,Z6976,Z2681,Z2681⟩,⟨Z3854,Z7639,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z289,(R Z4260 u90 90),Z289,Z289⟩,⟨(R u7 Z1146 7),(R Z5172 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z5824 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3119 u123 123),Z7154,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4502 u56 56) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1469 u30 30),(R (R Z5336 u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,Z6358,Z2318,Z2318⟩,⟨Z3449,(R Z7333 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),Z4923,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z5552 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2556 u117 117),Z6888,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,Z7506,Z3670,Z3670⟩⟩,⟨⟨(R u91 Z961 91),Z5036,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1922 u117 117),Z5715,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2740,Z7023,Z2740,Z2740⟩,⟨Z3879,(R Z7692 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4087 u107 107),(R (R Z7746 u28 28) u98 98),(R u65 Z22 65)⟩,⟨Z1070,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1070,Z1070⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R Z5744 u56 56) u120 120),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u127 Z2868 127),(R Z7060 u98 98),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4306 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),Z5227,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7202,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4575 u117 117),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R Z1547 u90 90),(R (R Z5378 u90 90) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2365 62),Z6486,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3530,(R Z7406 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z778,(R (R (R Z4949 u56 56) u90 90) u120 120),Z778,Z778⟩,⟨(R Z1788 u3 3),(R (R Z5595 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2619,Z6920,Z2619,Z2619⟩,⟨Z3756,Z7562,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4159 u84 84),Z7778,(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R Z5125 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),Z5769,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),(R Z7080 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4407 u117 117),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5264 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u12 Z2249 12),Z6126,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z641,(R (R Z4639 u56 56) u120 120),Z641,Z641⟩,⟨(R u91 Z1590 91),(R Z5406 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2449 u107 107),(R Z6570 u98 98),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3594,(R Z7442 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),Z4995,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1831 4),Z5653,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,Z6946,Z2658,Z2658⟩,⟨Z3801,(R Z7596 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4216,Z7830,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1125,Z1125⟩,⟨Z2067,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2067,Z2067⟩,⟨(R u57 Z3032 57),Z7114,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4458 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1379 91),(R (R Z5300 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2282,Z6286,Z2282,Z2282⟩,⟨Z3384,Z7288,Z3384,Z3384⟩⟩,⟨⟨(R Z678 u30 30),(R Z4907 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1650,Z5535,Z1650,Z1650⟩,⟨(R (R Z2504 u80 80) u110 110),Z6666,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3633,(R Z7481 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5019,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5690 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2690,Z6980,Z2690,Z2690⟩,⟨Z3861,(R Z7648 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z293,(R Z4266 u90 90),Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z5181 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7165,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4515,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1475,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1475,Z1475⟩,⟨Z2332,(R Z6370 u98 98),Z2332,Z2332⟩,⟨Z3456,Z7338,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),Z4927,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,Z6892,Z2573,Z2573⟩,⟨Z3696,Z7513,Z3696,Z3696⟩⟩,⟨⟨Z974,(R (R Z5048 u56 56) u120 120),Z974,Z974⟩,⟨Z1927,(R Z5720 u107 107),Z1927,Z1927⟩,⟨Z2745,(R Z7038 u80 80),Z2745,Z2745⟩,⟨Z3967,(R Z7705 u98 98),Z3967,Z3967⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4059 u90 90),Z7715,(R u1 Z5 1)⟩,⟨Z983,(R Z5061 u84 84),Z983,Z983⟩,⟨Z1935,(R Z5728 u117 117),Z1935,Z1935⟩,⟨(R u62 Z2789 62),(R Z7043 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z298,(R (R Z4278 u90 90) u107 107),Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z5195 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R (R Z5850 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R Z7189 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z493,Z4528,Z493,Z493⟩,⟨(R Z1495 u125 125),(R Z5361 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6398,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3500,(R Z7357 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),Z4932,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z5564,Z1720,Z1720⟩,⟨Z2585,Z6897,Z2585,Z2585⟩,⟨Z3713,Z7520,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4098,(R Z7752 u28 28),(R u65 Z29 65)⟩,⟨Z1076,(R Z5103 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z5754 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),(R Z7068 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4374,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5240,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2208,Z6066,Z2208,Z2208⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7211,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z609,(R Z4594 u107 107),Z609,Z609⟩,⟨(R Z1577 u63 63),(R (R Z5385 u90 90) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2406,Z6514,Z2406,Z2406⟩,⟨Z3550,(R Z7416 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),Z4971,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z5610,Z1814,Z1814⟩,⟨Z2635,Z6928,Z2635,Z2635⟩,⟨Z3763,Z7583,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7803 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5139 u84 84) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7085 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4422,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5274 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2254,(R Z6173 u80 80),Z2254,Z2254⟩,⟨Z3352,(R Z7267 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z650,(R (R Z4682 u56 56) u120 120),Z650,Z650⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5509,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2475 u64 64),(R Z6606 u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3609,(R (R Z7451 u28 28) u80 80),Z3609,Z3609⟩⟩,⟨⟨Z875,Z5005,Z875,Z875⟩,⟨(R u4 Z1838 4),Z5661,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2665 u123 123),Z6957,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3824,Z7614,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z247,(R Z4240 u117 117),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u120 120),(R Z5805 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7132 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4475,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5310 u56 56) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6311 u28 28) u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3434,(R Z7300 u80 80),Z3434,Z3434⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4913 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1657 u80 80),Z5543,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2515 57),Z6698,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,Z7496,Z3645,Z3645⟩⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1898,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1898,Z1898⟩,⟨(R Z2713 u120 120),(R (R Z6993 u28 28) u98 98),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3868,Z7674,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4071,(R Z7736 u28 28),(R u1 Z14 1)⟩,⟨Z1030,(R (R Z5069 u84 84) u117 117),Z1030,Z1030⟩,⟨Z1954,(R Z5734 u117 117),Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z7049,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4284 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1177,(R (R Z5199 u90 90) u107 107),Z1177,Z1177⟩,⟨Z2161,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2161,Z2161⟩,⟨(R u126 Z3203 126),(R (R Z7194 u80 80) u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4546,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R Z5366 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2351 62),Z6422,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3506,(R Z7375 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z4941 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R (R Z5574 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2599,(R Z6902 u80 80),Z2599,Z2599⟩,⟨Z3733,(R Z7527 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R Z7759 u28 28),(R u65 Z33 65)⟩,⟨Z1088,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4383,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5249 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2242,Z6102,Z2242,Z2242⟩,⟨(R u126 Z3303 126),Z7220,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,(R (R (R Z4610 u56 56) u107 107) u120 120),Z625,Z625⟩,⟨Z1582,(R (R Z5393 u90 90) u117 117),Z1582,Z1582⟩,⟨Z2429,(R (R Z6538 u28 28) u98 98),Z2429,Z2429⟩,⟨Z3566,(R Z7421 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4976 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R (R Z5629 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2643,(R Z6934 u80 80),Z2643,Z2643⟩,⟨Z3778,(R (R Z7589 u28 28) u98 98),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4199,(R Z7810 u98 98),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1114,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1114,Z1114⟩,⟨Z2045,(R Z5790 u107 107),Z2045,Z2045⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7102,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4434 u107 107),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R u91 Z1368 91),(R Z5283 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u12 Z2258 12),Z6190,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3372,Z7273,Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R (R Z4711 u56 56) u117 117) u120 120),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5517 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),(R Z6622 u98 98),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3614,(R (R Z7465 u80 80) u98 98),Z3614,Z3614⟩⟩,⟨⟨Z882,Z5010,Z882,Z882⟩,⟨Z1861,(R (R Z5669 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2674,(R Z6972 u28 28),Z2674,Z2674⟩,⟨Z3835,Z7628,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z270,Z4246,Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5165 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2083,Z2083⟩,⟨Z3116,(R Z7147 u98 98),Z3116,Z3116⟩⟩,⟨⟨(R u12 Z452 12),Z4486,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1447,(R Z5332 u90 90),Z1447,Z1447⟩,⟨Z2308,(R Z6343 u80 80),Z2308,Z2308⟩,⟨Z3443,(R Z7312 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4917 u84 84) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5548 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7501,Z3663,Z3663⟩⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z5032 u117 117),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1919,Z5712,Z1919,Z1919⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6999 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3876,(R (R Z7689 u28 28) u98 98),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R (R Z7743 u28 28) u98 98),(R u65 Z19 65)⟩,⟨Z1049,(R (R Z5076 u84 84) u90 90),Z1049,Z1049⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5739 u117 117),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2837,Z7054,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1196,(R Z5206 u90 90),Z1196,Z1196⟩,⟨(R (R Z2187 u98 98) u110 110),Z6031,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7199 u80 80),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4562,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u126 Z1541 126),(R (R Z5373 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),Z6442,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3524,(R Z7400 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z773,(R Z4945 u90 90),Z773,Z773⟩,⟨Z1773,(R (R Z5584 u56 56) u120 120),Z1773,Z1773⟩,⟨(R Z2611 u98 98),(R Z6909 u98 98),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3739,(R Z7544 u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4150 u84 84),(R Z7768 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1097 u30 30),(R Z5120 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2010 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),(R Z7077 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4391,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),Z5260,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2246 12),(R Z6111 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4623,Z632,Z632⟩,⟨(R u127 (R u91 Z1586 91) 127),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u127 Z2437 127),(R Z6554 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3589,(R Z7437 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4988 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),(R (R Z5644 u56 56) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2651,(R Z6940 u80 80),Z2651,Z2651⟩,⟨Z3789,(R Z7593 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4211,Z7824,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5150 u84 84),Z1121,Z1121⟩,⟨Z2057,(R Z5794 u107 107),Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7108 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4440,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),(R (R Z5295 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u12 Z2262 12),Z6214,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3378,Z7283,Z3378,Z3378⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4724 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1637,Z5530,Z1637,Z1637⟩,⟨(R Z2501 u110 110),Z6639,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3619,(R Z7471 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z897,Z5015,Z897,Z897⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5678 u107 107),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2682,Z6977,Z2682,Z2682⟩,⟨Z3858,Z7641,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z290,(R Z4262 u90 90),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u123 123),Z7156,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨Z459,(R (R Z4503 u56 56) u120 120),Z459,Z459⟩,⟨(R Z1470 u30 30),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,Z6359,Z2319,Z2319⟩,⟨Z3451,Z7334,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z713 7),Z4924,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5553 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,⟨Z3689,Z7508,Z3689,Z3689⟩⟩,⟨⟨(R Z966 u84 84),(R Z5038 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5717 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2741,Z7026,Z2741,Z2741⟩,⟨Z3881,(R Z7693 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4088 u107 107),(R Z7748 u28 28),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R (R Z5080 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1977,Z1977⟩,⟨(R u127 Z2869 127),Z7061,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4308 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R Z5231 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2200,Z6054,Z2200,Z2200⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7203,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R Z4579 u56 56) u120 120),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1553,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2367 62),(R Z6494 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3531,(R Z7407 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z782,(R Z4950 u90 90),Z782,Z782⟩,⟨Z1794,Z5598,Z1794,Z1794⟩,⟨Z2620,(R Z6924 u98 98),Z2620,Z2620⟩,⟨Z3758,Z7566,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u84 84),Z7792,(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R Z5132 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),(R Z7081 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4408 u117 117),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5265 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2250,(R Z6130 u28 28),Z2250,Z2250⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z644,(R (R Z4640 u56 56) u120 120),Z644,Z644⟩,⟨(R u91 Z1591 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2454,Z6574,Z2454,Z2454⟩,⟨Z3595,(R (R (R Z7445 u28 28) u80 80) u98 98),Z3595,Z3595⟩⟩,⟨⟨Z859,(R (R Z4999 u56 56) u120 120),Z859,Z859⟩,⟨(R u4 Z1833 4),(R Z5654 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2660 u123 123),Z6948,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3803,Z7603,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4219 u107 107),Z7835,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R Z5155 u84 84),Z1126,Z1126⟩,⟨Z2069,(R Z5800 u107 107),Z2069,Z2069⟩,⟨Z3071,Z7123,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4459 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z5301,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2285,(R Z6294 u80 80),Z2285,Z2285⟩,⟨Z3385,(R Z7293 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z4908 u84 84),Z683,Z683⟩,⟨(R Z1653 u80 80),Z5536,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6675,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3635,(R Z7483 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R Z913 u84 84),(R Z5021 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,Z5691,Z1879,Z1879⟩,⟨Z2694,(R Z6982 u28 28),Z2694,Z2694⟩,⟨Z3862,(R Z7650 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z294,(R Z4268 u90 90),Z294,Z294⟩,⟨(R u71 Z1163 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7168,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4519 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1484,(R Z5352 u90 90),Z1484,Z1484⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨Z3458,Z7339,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R Z4928 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5559,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z6893 u98 98),Z2576,Z2576⟩,⟨Z3707,Z7515,Z3707,Z3707⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,(R (R Z5721 u107 107) u117 117),Z1928,Z1928⟩,⟨Z2772,Z7039,Z2772,Z2772⟩,⟨Z4054,(R Z7707 u98 98),Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4060 u90 90),Z7723,(R u1 Z6 1)⟩,⟨(R u4 Z986 4),(R Z5063 u84 84),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R (R Z5729 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u62 Z2790 62),(R Z7045 u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4279 u90 90) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5196 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,(R (R Z5854 u56 56) u120 120),Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7191 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4539 u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1496 u125 125),(R Z5363 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6406,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3501,(R Z7358 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z4933 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z5568 u117 117),Z1723,Z1723⟩,⟨Z2586,Z6898,Z2586,Z2586⟩,⟨Z3715,(R (R Z7523 u28 28) u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4111 u56 56) u120 120),(R Z7754 u28 28),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5106 u84 84) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5755 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z7069 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4376,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5241,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2209,Z6074,Z2209,Z2209⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7216,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z620,(R Z4596 u107 107),Z620,Z620⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2408,Z6518,Z2408,Z2408⟩,⟨Z3551,(R Z7418 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z825 1),Z4972,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u107 107),(R (R Z5614 u56 56) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2637,Z6930,Z2637,Z2637⟩,⟨Z3764,Z7584,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4190 u90 90),(R Z7806 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R Z5140 u84 84),Z1109,Z1109⟩,⟨Z2030,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7091,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4430,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5275,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u12 Z2255 12),(R Z6174 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3353,(R Z7268 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z651,(R (R Z4683 u56 56) u120 120),Z651,Z651⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5510,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2476,(R Z6610 u98 98),Z2476,Z2476⟩,⟨Z3610,(R (R Z7461 u80 80) u98 98),Z3610,Z3610⟩⟩,⟨⟨Z877,Z5006,Z877,Z877⟩,⟨Z1849,(R Z5663 u107 107),Z1849,Z1849⟩,⟨Z2666,(R Z6961 u28 28),Z2666,Z2666⟩,⟨Z3825,Z7615,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4242 u56 56) u120 120),Z267,Z267⟩,⟨(R u7 Z1135 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2080 u120 120),(R (R Z5807 u107 107) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7133 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z440,(R Z4478 u107 107),Z440,Z440⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5329 u90 90),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6322 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3437,(R Z7302 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4914 u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1658 u80 80),Z5544,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2518 57),Z6702,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7497,Z3649,Z3649⟩⟩,⟨⟨(R Z940 u3 3),Z5029,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1899,(R (R Z5705 u56 56) u120 120),Z1899,Z1899⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6994 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3873,Z7676,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4072,(R Z7739 u28 28),(R u1 Z15 1)⟩,⟨Z1032,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1032,Z1032⟩,⟨Z1960,(R (R Z5735 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7050,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4286 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5201 u90 90),Z1182,Z1182⟩,⟨Z2166,(R (R Z5866 u56 56) u120 120),Z2166,Z2166⟩,⟨(R u126 Z3204 126),(R Z7195 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4548,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1530 126),(R Z5367 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2354 62),Z6430,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3519,Z7390,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R Z4942 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,Z5575,Z1732,Z1732⟩,⟨(R Z2607 u98 98),Z6903,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3735,(R Z7529 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4126 u84 84) u90 90),(R Z7760 u28 28),(R u65 Z34 65)⟩,⟨Z1089,(R Z5113 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1996 7),(R Z5759 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),(R (R Z7074 u80 80) u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4384,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5255 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨(R u126 Z3306 126),Z7223,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,(R (R (R Z4611 u56 56) u107 107) u120 120),Z628,Z628⟩,⟨(R u127 Z1583 127),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2430 127),(R Z6542 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3568,(R (R Z7424 u28 28) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),Z4980,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5634 u117 117),Z1819,Z1819⟩,⟨Z2645,(R Z6935 u80 80),Z2645,Z2645⟩,⟨Z3780,(R Z7590 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4200,(R Z7813 u98 98),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1115,(R Z5146 u84 84),Z1115,Z1115⟩,⟨Z2048,(R Z5791 u107 107),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7103,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,(R Z4436 u107 107),Z387,Z387⟩,⟨(R u91 Z1369 91),Z5285,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2259,(R Z6194 u28 28),Z2259,Z2259⟩,⟨Z3373,Z7274,Z3373,Z3373⟩⟩,⟨⟨Z657,(R (R (R Z4712 u56 56) u117 117) u120 120),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5518 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z6626 u98 98),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3615,(R (R Z7466 u80 80) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z883,(R Z5012 u107 107),Z883,Z883⟩,⟨(R Z1865 u98 98),Z5670,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2675,(R Z6974 u98 98),Z2675,Z2675⟩,⟨Z3840,Z7632,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z287,(R Z4258 u90 90),Z287,Z287⟩,⟨(R u7 Z1143 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z5819 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3117,(R Z7150 u98 98),Z3117,Z3117⟩⟩,⟨⟨(R u12 Z453 12),Z4490,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,(R Z5333 u90 90),Z1461,Z1461⟩,⟨Z2310,Z6350,Z2310,Z2310⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z705,(R (R (R Z4918 u56 56) u84 84) u120 120),Z705,Z705⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z6886 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R Z7502 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5033 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1920 u117 117),(R Z5713 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2729,Z7003,Z2729,Z2729⟩,⟨Z3877,(R Z7690 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4083,(R (R Z7744 u28 28) u98 98),(R u65 Z20 65)⟩,⟨Z1051,(R (R Z5077 u84 84) u90 90),Z1051,Z1051⟩,⟨(R Z1974 u110 110),(R (R Z5740 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2847 u56 56) u63 63),Z7055,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1199,Z5222,Z1199,Z1199⟩,⟨(R (R Z2188 u98 98) u110 110),Z6034,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u127 Z3245 127),(R Z7200 u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4564,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u126 Z1542 126),(R Z5375 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2362 62),Z6446,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3527,(R (R Z7401 u28 28) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z774,(R Z4946 u90 90),Z774,Z774⟩,⟨Z1779,Z5588,Z1779,Z1779⟩,⟨(R Z2612 u98 98),Z6913,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3741,Z7557,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4151 u84 84),(R Z7769 u98 98),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5121 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),(R Z7078 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4396,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),Z5261,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2247,Z6114,Z2247,Z2247⟩,⟨Z3321,Z7244,Z3321,Z3321⟩⟩,⟨⟨Z635,Z4624,Z635,Z635⟩,⟨(R u127 Z1588 127),(R Z5401 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),(R Z6555 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3591,(R Z7439 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),Z4991,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1827 4),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2652,(R Z6941 u80 80),Z2652,Z2652⟩,⟨Z3799,(R Z7594 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4212,Z7825,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z5151 u84 84),Z1123,Z1123⟩,⟨Z2058,(R Z5797 u107 107),Z2058,Z2058⟩,⟨(R u57 Z3020 57),Z7112,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4442,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1375 91),Z5296,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2279,Z6218,Z2279,Z2279⟩,⟨Z3380,Z7285,Z3380,Z3380⟩⟩,⟨⟨(R Z676 u30 30),(R Z4904 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1639,(R Z5533 u107 107),Z1639,Z1639⟩,⟨(R (R Z2502 u80 80) u110 110),Z6646,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3620,(R Z7472 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z909,(R Z5017 u117 117),Z909,Z909⟩,⟨(R Z1869 u68 68),(R Z5683 u117 117),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2686,Z6978,Z2686,Z2686⟩,⟨Z3859,(R (R Z7644 u28 28) u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z291,(R Z4263 u90 90),Z291,Z291⟩,⟨(R u7 Z1149 7),(R Z5176 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u123 123),Z7158,(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨Z473,(R (R Z4504 u56 56) u120 120),Z473,Z473⟩,⟨(R Z1471 u30 30),(R Z5338 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,(R Z6362 u28 28),Z2320,Z2320⟩,⟨Z3452,(R Z7335 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z714 7),Z4925,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5554 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2564,Z6890,Z2564,Z2564⟩,⟨Z3690,Z7510,Z3690,Z3690⟩⟩,⟨⟨Z971,(R (R Z5039 u56 56) u120 120),Z971,Z971⟩,⟨Z1924,(R Z5718 u107 107),Z1924,Z1924⟩,⟨Z2743,Z7032,Z2743,Z2743⟩,⟨(R Z3911 u90 90),(R Z7695 u28 28),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R Z7749 u28 28),(R u65 Z25 65)⟩,⟨(R Z1073 u117 117),(R (R Z5081 u84 84) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5748 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7063,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4370,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),(R (R Z5232 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2204,Z6058,Z2204,Z2204⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7204,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4580 u56 56) u120 120),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1555,(R Z5380 u90 90),Z1555,Z1555⟩,⟨(R u62 Z2368 62),Z6498,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3545,(R Z7409 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z4968,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z5604 u117 117),Z1797,Z1797⟩,⟨Z2623,Z6925,Z2623,Z2623⟩,⟨Z3759,(R Z7568 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4170 u84 84),(R Z7798 u98 98),(R u65 Z66 65)⟩,⟨Z1103,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z7082,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4411 u56 56) u120 120),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 Z1279 121),Z5269,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2251 12),Z6154,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3333,(R Z7253 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z646,Z4650,Z646,Z646⟩,⟨(R u127 (R u91 Z1592 91) 127),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2458,Z6582,Z2458,Z2458⟩,⟨Z3596,(R (R Z7446 u28 28) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z864,Z5002,Z864,Z864⟩,⟨(R u4 Z1834 4),Z5655,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2661 u123 123),(R Z6949 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3805,(R Z7605 u98 98),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4223,Z7844,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R (R Z5157 u84 84) u107 107),Z1127,Z1127⟩,⟨Z2071,(R Z5802 u107 107),Z2071,Z2071⟩,⟨Z3079,Z7126,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z427 65),Z4462,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5304 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2289 u107 107),(R Z6298 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3386,(R Z7295 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z684,(R Z4910 u84 84),Z684,Z684⟩,⟨Z1654,(R Z5538 u117 117),Z1654,Z1654⟩,⟨Z2507,Z6682,Z2507,Z2507⟩,⟨Z3641,(R Z7484 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5023 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5695 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2695,Z6986,Z2695,Z2695⟩,⟨Z3863,(R Z7663 u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z295,(R Z4274 u90 90),Z295,Z295⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),(R (R Z5844 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3181 62),Z7176,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4520 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1485,(R Z5355 u90 90),Z1485,Z1485⟩,⟨Z2336,Z6386,Z2336,Z2336⟩,⟨Z3472,Z7341,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),Z4929,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1706 u98 98),Z5560,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2579,Z6894,Z2579,Z2579⟩,⟨Z3708,Z7516,Z3708,Z3708⟩⟩,⟨⟨Z977,(R (R Z5054 u56 56) u120 120),Z977,Z977⟩,⟨Z1929,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1929,Z1929⟩,⟨(R u62 Z2777 62),Z7040,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z4055,(R Z7708 u98 98),Z4055,Z4055⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4067,Z7725,(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R (R Z5064 u84 84) u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1940,Z5732,Z1940,Z1940⟩,⟨(R u62 Z2792 62),Z7046,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4280 u90 90) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z5197 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2159,Z2159⟩,⟨(R u126 Z3200 126),(R (R Z7192 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4543 u56 56) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1497 u125 125),(R (R Z5364 u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6410 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3503,(R Z7360 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4934 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R (R Z5569 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2590,Z6899,Z2590,Z2590⟩,⟨Z3716,(R Z7524 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4112 u56 56) u120 120),(R Z7755 u28 28),(R u65 Z31 65)⟩,⟨Z1079,(R Z5108 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5756 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z7070 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4379,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5243 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2210,Z6094,Z2210,Z2210⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7217 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z621,(R Z4598 u107 107),Z621,Z621⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5388 u90 90) u107 107),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2412,Z6526,Z2412,Z2412⟩,⟨Z3563,(R Z7419 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z827 1),Z4973,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1816 u107 107),(R Z5618 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2640,Z6931,Z2640,Z2640⟩,⟨Z3775,Z7586,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4191 u90 90),(R Z7808 u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5141 u84 84),Z1112,Z1112⟩,⟨Z2032,(R (R Z5786 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7096,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4431,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),(R Z5278 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2256,(R Z6175 u80 80),Z2256,Z2256⟩,⟨Z3357,(R Z7269 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z652,Z4686,Z652,Z652⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R Z2477 u64 64),(R Z6614 u98 98),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3611,(R (R Z7463 u80 80) u98 98),Z3611,Z3611⟩⟩,⟨⟨Z878,(R Z5008 u117 117),Z878,Z878⟩,⟨Z1850,Z5665,Z1850,Z1850⟩,⟨Z2668,Z6965,Z2668,Z2668⟩,⟨Z3830,Z7623,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4243 u56 56) u120 120),Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u120 120),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3114,(R Z7135 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u12 Z443 12),(R Z4480 u107 107),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u91 Z1427 91),(R Z5330 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2294 u76 76),(R Z6334 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3439,(R Z7303 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4915 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1659,Z5545,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6710,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z7499,Z3651,Z3651⟩⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z5030,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1902,Z5709,Z1902,Z1902⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6995 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3874,Z7678,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4076,(R (R Z7741 u28 28) u98 98),(R u1 Z17 1)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨Z1966,Z5736,Z1966,Z1966⟩,⟨(R (R Z2821 u117 117) u120 120),Z7051,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4288 u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1184,(R (R Z5204 u90 90) u117 117),Z1184,Z1184⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u126 Z3206 126),(R Z7197 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4555 u107 107),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u126 Z1535 126),(R (R Z5369 u90 90) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2356 62),Z6434,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3521,Z7393,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4943 u90 90) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1734,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1734,Z1734⟩,⟨Z2608,Z6905,Z2608,Z2608⟩,⟨Z3737,(R Z7539 u98 98),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4138 u84 84),(R Z7761 u28 28),Z35⟩,⟨Z1092,(R (R Z5118 u84 84) u107 107),Z1092,Z1092⟩,⟨(R u7 Z1997 7),Z5762,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),(R Z7075 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z334,(R Z4387 u107 107),Z334,Z334⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨Z2244,Z6107,Z2244,Z2244⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩,⟨⟨Z629,(R (R (R Z4612 u56 56) u107 107) u120 120),Z629,Z629⟩,⟨(R u91 Z1584 91),(R Z5395 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2431,(R Z6546 u28 28),Z2431,Z2431⟩,⟨Z3569,(R Z7427 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),Z4981,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R (R Z5635 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2646,(R (R Z6938 u80 80) u98 98),Z2646,Z2646⟩,⟨Z3782,(R Z7591 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4204,(R Z7815 u98 98),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1118,(R (R Z5148 u84 84) u107 107),Z1118,Z1118⟩,⟨Z2052,(R (R Z5792 u107 107) u117 117),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7105,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4438,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1370 91),(R (R Z5289 u56 56) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u12 Z2260 12),(R Z6202 u98 98),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z4714 u117 117),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6634,Z2485,Z2485⟩,⟨Z3616,(R Z7469 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z884,Z5013,Z884,Z884⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z5673 u107 107),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2680,Z6975,Z2680,Z2680⟩,⟨Z3841,(R Z7633 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z288,(R Z4259 u90 90),Z288,Z288⟩,⟨(R u7 Z1145 7),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3118 u123 123),Z7153,(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨(R u12 Z454 12),Z4491,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1464,(R Z5334 u90 90),Z1464,Z1464⟩,⟨Z2316,Z6354,Z2316,Z2316⟩,⟨Z3447,Z7332,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),(R Z4921 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),(R Z5551 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,(R Z7504 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u91 Z958 91),Z5034,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1921 u117 117),(R (R Z5714 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2735,Z7016,Z2735,Z2735⟩,⟨Z3878,(R Z7691 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R (R Z7745 u28 28) u98 98),(R u65 Z21 65)⟩,⟨Z1054,(R (R Z5078 u84 84) u90 90),Z1054,Z1054⟩,⟨(R (R Z1975 u98 98) u110 110),Z5741,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7056,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,Z5223,Z1203,Z1203⟩,⟨Z2194,Z6046,Z2194,Z2194⟩,⟨(R u127 Z3257 127),(R Z7201 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z559 12),Z4567,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1546 126),(R Z5376 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2364 62),Z6450,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3528,(R Z7404 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4948 u90 90) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1787 u3 3),(R Z5589 u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2613,Z6919,Z2613,Z2613⟩,⟨Z3754,Z7559,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4154 u84 84) u107 107),(R Z7772 u98 98),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),(R Z7079 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4399,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5262,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨Z3322,(R (R Z7249 u28 28) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z637,Z4627,Z637,Z637⟩,⟨(R u127 Z1589 127),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),(R Z6562 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3593,(R Z7440 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),Z4994,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),(R (R Z5650 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2655,(R Z6942 u80 80),Z2655,Z2655⟩,⟨Z3800,(R Z7595 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4215,Z7828,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R (R Z5153 u84 84) u117 117),Z1124,Z1124⟩,⟨Z2061,(R (R Z5798 u107 107) u117 117),Z2061,Z2061⟩,⟨(R u57 Z3021 57),Z7113,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1378 91),(R Z5299 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2280,Z6226,Z2280,Z2280⟩,⟨Z3382,Z7287,Z3382,Z3382⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4905 u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1643,Z5534,Z1643,Z1643⟩,⟨(R (R Z2503 u80 80) u110 110),Z6650,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3632,(R Z7479 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5018 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z5684 u56 56) u120 120),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R Z2689 u56 56),Z6979,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3860,(R Z7645 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z292,(R Z4264 u90 90),Z292,Z292⟩,⟨(R u71 Z1158 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7163,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z484,Z4508,Z484,Z484⟩,⟨(R Z1472 u30 30),(R Z5346 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,Z6366,Z2321,Z2321⟩,⟨Z3454,Z7337,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,(R Z6891 u28 28),Z2570,Z2570⟩,⟨Z3691,(R Z7512 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5044 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1925,(R Z5719 u107 107),Z1925,Z1925⟩,⟨Z2744,Z7037,Z2744,Z2744⟩,⟨Z3919,(R Z7696 u28 28),Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R Z7750 u28 28),(R u65 Z26 65)⟩,⟨(R Z1074 u117 117),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),Z7064,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4371,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,Z5233,Z1210,Z1210⟩,⟨Z2206,Z6059,Z2206,Z2206⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7205 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨Z1556,(R (R Z5382 u90 90) u107 107),Z1556,Z1556⟩,⟨Z2401,(R Z6502 u98 98),Z2401,Z2401⟩,⟨Z3546,(R Z7412 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),Z4969,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R (R Z5605 u56 56) u120 120),Z1803,Z1803⟩,⟨Z2629,Z6926,Z2629,Z2629⟩,⟨Z3760,Z7576,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7799 u98 98),(R u65 Z67 65)⟩,⟨Z1105,(R Z5136 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7083,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4412 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5270,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2252 12),Z6155,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3337,(R Z7255 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z647,(R (R Z4662 u56 56) u120 120),Z647,Z647⟩,⟨(R u127 Z1594 127),(R (R Z5413 u90 90) u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,Z6594,Z2463,Z2463⟩,⟨Z3606,(R (R Z7448 u28 28) u80 80),Z3606,Z3606⟩⟩,⟨⟨Z866,(R Z5003 u107 107),Z866,Z866⟩,⟨(R u4 Z1836 4),Z5656,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2663 u123 123),Z6953,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3806,(R Z7607 u98 98),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4224,Z7846,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R (R Z5158 u84 84) u107 107),Z1128,Z1128⟩,⟨Z2074,(R (R Z5803 u107 107) u117 117),Z2074,Z2074⟩,⟨(R Z3092 u64 64),(R (R Z7129 u28 28) u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4471,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6306 u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3388,(R Z7296 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z686,(R Z4911 u84 84),Z686,Z686⟩,⟨(R Z1655 u80 80),(R (R Z5539 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2509 57),Z6686,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7490,Z3642,Z3642⟩⟩,⟨⟨(R Z915 u90 90),(R Z5024 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1894,Z5696,Z1894,Z1894⟩,⟨Z2700,Z6988,Z2700,Z2700⟩,⟨Z3864,Z7669,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z296,(R Z4275 u90 90),Z296,Z296⟩,⟨(R u71 Z1167 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2136,Z2136⟩,⟨(R u62 Z3182 62),(R Z7180 u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z491 u90 90),Z4523,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1487,(R Z5358 u90 90),Z1487,Z1487⟩,⟨Z2339,Z6390,Z2339,Z2339⟩,⟨Z3495,(R (R Z7354 u28 28) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),Z4930,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,(R Z5562 u117 117),Z1715,Z1715⟩,⟨Z2581,Z6895,Z2581,Z2581⟩,⟨Z3710,Z7517,Z3710,Z3710⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5057 u84 84) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,Z5725,Z1931,Z1931⟩,⟨(R u62 Z2780 62),Z7041,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z4056,Z7713,Z4056,Z4056⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33037 ok33037)
