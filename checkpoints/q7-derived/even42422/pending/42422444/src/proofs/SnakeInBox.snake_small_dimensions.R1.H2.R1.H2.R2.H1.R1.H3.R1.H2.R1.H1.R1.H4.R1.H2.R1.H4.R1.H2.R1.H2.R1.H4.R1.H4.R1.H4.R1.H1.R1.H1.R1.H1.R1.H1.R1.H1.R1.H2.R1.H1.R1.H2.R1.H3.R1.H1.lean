import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s15691 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 936849888569327652) (lf 548899) (lf 548899)) (lf 104466155454618) (lf 15638257893) (lf 9150503889449974857772)) (node (lf 116558232961156) (lf 15638143173) (lf 974951) (lf 2080894)) (node (lf 106113677910173) (lf 1008921229322190992) (lf 3440925) (lf 128657893703776)) (node (lf 26941055131661) (lf 1144036915530023070) (lf 3342703) (lf 6494001592850987663380))) (node (node (node (lf 42334217805837) (lf 999900283486847014) (lf 42334217805837) (lf 42334217805837)) (lf 35738356162593) (lf 7315742821) (lf 112162668904506)) (node (lf 102815008792731) (lf 129207314800843) (lf 136904768684216) (lf 9371864829330008408128)) (node (lf 11208532131) (lf 117112149942421) (lf 3277119) (lf 6051198665889813790732)) (node (lf 3154468903) (lf 7181475939) (lf 3416479) (lf 999917874464931860))) (node (node (node (lf 1433759) (lf 999917876343980080) (lf 1433759) (lf 1433759)) (lf 13624713411) (lf 140203773485231) (lf 1671244)) (node (lf 10805813403) (lf 936861435992506508) (lf 140204243271902) (lf 9150593979034708475980)) (node (lf 94569074278532) (lf 14967070923) (lf 3211601) (lf 6125012663782550487052)) (node (lf 1450033) (lf 13134568226422340206628) (lf 136349911810076) (lf 1044936278686892054))) (node (node (node (lf 14161191059) (lf 122060287705182) (lf 14161191059) (lf 14161191059)) (lf 13758931077) (lf 811059) (lf 126458870415456)) (node (lf 6375858207) (lf 13893198023) (lf 3244301) (lf 139652204838996)) (node (lf 860197) (lf 1008926177527169180) (lf 3375457) (lf 828744804740546580)) (node (lf 20669939732) (lf 131407277777095) (lf 126454307012636) (lf 936849888300892192)))) (node (node (node (node (lf 1597573) (lf 1071957877390688292) (lf 1597573) (lf 1597573)) (lf 69823350956091) (lf 1925227) (lf 8412697176895033917484)) (node (lf 10604437650) (lf 127557845958852) (lf 2039929) (lf 112162668904506)) (node (lf 123708011454609) (lf 745555) (lf 3195179) (lf 126459138850916)) (node (lf 95119232770189) (lf 193520556818464) (lf 3424627) (lf 8191102047635353419796))) (node (node (node (lf 95118293082253) (lf 8191246172719034187814) (lf 95118293082253) (lf 95118293082253)) (lf 106115691389089) (lf 7315693613) (lf 126456320278586)) (node (lf 120409073868947) (lf 1053962173398212802) (lf 1007675) (lf 119859653066816)) (node (lf 11476983971) (lf 972894631594852500) (lf 3522881) (lf 828743704692031500)) (node (lf 7449468967) (lf 15369789635) (lf 3539325) (lf 972865490508840982))) (node (node (node (lf 10805715085) (lf 909834889216999492) (lf 10805715085) (lf 10805715085)) (lf 14161600707) (lf 1144045712696983726) (lf 128657088397396)) (node (lf 10805813397) (lf 6376005711) (lf 1148553160883421374) (lf 128656551526476)) (node (lf 125355869642884) (lf 122610245001371) (lf 3375445) (lf 972865489837752332)) (node (lf 106114751783085) (lf 128108474179749) (lf 9371783744745506291740) (lf 6051252716781923729434))) (node (node (node (lf 12013756563) (lf 1071978769453793374) (lf 12013756563) (lf 12013756563)) (lf 125907840311429) (lf 2023635) (lf 139653010145376)) (node (lf 14966595743) (lf 16040714439) (lf 3162383) (lf 125358956118106)) (node (lf 129204361732267) (lf 69825498701915) (lf 3514795) (lf 972862191839690772)) (node (lf 16644571321) (lf 131407143526599) (lf 123156845821996) (lf 8560226086891635212320)))) (node (node (node (node (lf 106663500726404) (lf 972874287675736102) (lf 106663500726404) (lf 106663500726404)) (lf 140200686117051) (lf 109412288176133265261609002) (lf 8634103141776224976940)) (node (lf 188437) (lf 58829979623499) (lf 25233924200) (lf 9371900854828492554298)) (node (lf 8265006124671624773776) (lf 14698569875) (lf 3391797) (lf 139653278580836)) (node (lf 96768634470540) (lf 123710025179345) (lf 3424633) (lf 8560081965106489327636))) (node (node (node (lf 918820095555379332) (lf 882806693443436586) (lf 918820095555379332) (lf 918820095555379332)) (lf 106115624272032) (lf 13503516619794991923246) (lf 139650460008506)) (node (lf 1286173) (lf 59928551710789) (lf 69826438225983) (lf 9371999937318829768768)) (node (lf 15235113123) (lf 136354476007636) (lf 3342661) (lf 7453151215494289850380)) (node (lf 12819243183) (lf 15772442787) (lf 6862963500321660567580) (lf 972868789043773462))) (node (node (node (lf 14027202705) (lf 1044942878038360132) (lf 14027202705) (lf 14027202705)) (lf 1613893) (lf 1007735) (lf 123159932829786)) (node (lf 1302559) (lf 7449731147) (lf 3227907) (lf 8412697198885266473044)) (node (lf 126455515504802) (lf 1794253) (lf 3490133) (lf 7674638245168773726220)) (node (lf 105564995960976) (lf 125909249589412) (lf 8412670146501176623132) (lf 882806692369694746))) (node (node (node (lf 5704425491) (lf 8560289158177139441734) (lf 5704425491) (lf 5704425491)) (lf 126457663250626) (lf 1728691) (lf 139653278580836)) (node (lf 12819095703) (lf 184723389923404) (lf 3293455) (lf 9150639022727563657306)) (node (lf 129205167055019) (lf 140202833862863) (lf 3457381) (lf 972865490374623252)) (node (lf 34638576050203) (lf 9076870068535266394278) (lf 9150422824656682041388) (lf 972868789983297572)))) (node (node (node (node (lf 11074183301) (lf 891813892429758502) (lf 11074183301) (lf 11074183301)) (lf 864796144299262110) (lf 130857656139978) (lf 126455380754476)) (node (lf 50031738724379) (lf 12175328519692063694914) (lf 136904835801273) (lf 126456320278586)) (node (lf 2885984291) (lf 186922681647124) (lf 3522869) (lf 14497022075)) (node (lf 3288719403) (lf 123709622460577) (lf 3187075) (lf 118759605043220))) (node (node (node (lf 148439304618014) (lf 891813893100847152) (lf 148439304618014) (lf 148439304618014)) (lf 4765294659) (lf 140203773485287) (lf 116561923440716)) (node (lf 18143888187405) (lf 14027432139) (lf 140204310388959) (lf 9150539935839179931724)) (node (lf 827429) (lf 12765696389844703002698) (lf 3195211) (lf 8559955859918876213260)) (node (lf 16040452267) (lf 59930430971973) (lf 94568469331996) (lf 882806692101259286))) (node (node (node (lf 1812127763) (lf 1071965575314260038) (lf 1812127763) (lf 1812127763)) (lf 1459221259950268482) (lf 1007715) (lf 1785946)) (node (lf 4228112411) (lf 14027448523) (lf 3514795) (lf 126458065109076)) (node (lf 319525) (lf 1843357) (lf 3440987) (lf 936849886958714892)) (node (lf 12550824099) (lf 57731273252903) (lf 9371927859933582409756) (lf 972867690203217952))) (node (node (lf 5704491029) (lf 15638077639) (lf 8121147495) (lf 139653412798566)) (node (lf 4362346525) (lf 15101206735) (lf 3244315) (lf 8486529217773582450784)) (node (lf 1053944578930204834) (lf 1008928926708908190) (lf 3359083) (lf 7010501419716539875348)) (node (lf 105015911276699) (lf 7047274597) (lf 7822338316140471222316) (lf 8560081973902582349860))))) (node (node (node (node (node (lf 141841429446674) (lf 118759605174308) (lf 141841429446674) (lf 141841429446674)) (lf 104466155389082) (lf 16712016103) (lf 9371864818334892130348)) (node (lf 116558702747780) (lf 15638143185) (lf 17114800375) (lf 7822284280641524072506)) (node (lf 123708011454623) (lf 1728595) (lf 3326241) (lf 9150639026026098540640)) (node (lf 26941055082509) (lf 1843297) (lf 3482023) (lf 828753600833699860))) (node (node (node (lf 147337511141389) (lf 1044936279760633894) (lf 147337511141389) (lf 147337511141389)) (lf 175926223028272) (lf 7315742797) (lf 116560715481146)) (node (lf 102814874558611) (lf 129207314768067) (lf 1040507) (lf 8043735284817523802176)) (node (lf 11476967587) (lf 14564368533) (lf 3350935) (lf 6124985642184786214924)) (node (lf 4228243499) (lf 7181492323) (lf 3441021) (lf 8560289130689348747284))) (node (node (node (lf 1695903) (lf 118760007991358) (lf 1695903) (lf 1695903)) (lf 14161584323) (lf 140203773452495) (lf 136353133035596)) (node (lf 10537361557) (lf 1695823) (lf 140204243271870) (lf 8634103159368411021388)) (node (lf 125355869642914) (lf 14698569931) (lf 3244369) (lf 972862191302819852)) (node (lf 3288719405) (lf 13134568224772871192612) (lf 139648446742556) (lf 1071957876451164182))) (node (node (node (lf 10403111059) (lf 127557845844072) (lf 10403111059) (lf 10403111059)) (lf 15369674949) (lf 679987) (lf 128657893703776)) (node (lf 10805829787) (lf 14966972619) (lf 3260685) (lf 8412724223781565628506)) (node (lf 860209) (lf 1826911) (lf 3408225) (lf 972859992816402452)) (node (lf 169328146415636) (lf 131407277777063) (lf 128653330300956) (lf 118759605141536)))) (node (node (node (node (lf 1335443) (lf 999917875538673700) (lf 1335443) (lf 1335443)) (lf 11732696719070832476190) (lf 61030076801099) (lf 8634058105779951190060)) (node (lf 10604437650) (lf 127557846040774) (lf 206716307161192) (lf 9150503897146556252218)) (node (lf 864779649745649808) (lf 14295916739) (lf 3309867) (lf 128658162139236)) (node (lf 97318390243469) (lf 193520556703776) (lf 3252619) (lf 8560036929110215540756))) (node (node (node (lf 112711552868493) (lf 999917875672891430) (lf 112711552868493) (lf 112711552868493)) (lf 106115691323553) (lf 7315497005) (lf 128655343566906)) (node (lf 837756402579759250) (lf 1679437) (lf 1007725) (lf 9371927879724791709760)) (node (lf 12013854883) (lf 6375923735) (lf 3547567) (lf 7010429357724455305228)) (node (lf 7449600047) (lf 15369789603) (lf 3359103) (lf 828752501456273430))) (node (node (node (lf 11879456909) (lf 936856486981271620) (lf 11879456909) (lf 11879456909)) (lf 15235342531) (lf 1076488969238724782) (lf 1736788)) (node (lf 10805813389) (lf 7449747535) (lf 3162371) (lf 9150639015030982262860)) (node (lf 6912532515) (lf 120410684874907) (lf 3391829) (lf 828752500785184780)) (node (lf 106114751766673) (lf 127558718603460) (lf 105563585773596) (lf 6125039693076896153626))) (node (node (node (lf 14161240211) (lf 1071984267011932264) (lf 14161240211) (lf 14161240211)) (lf 8412670172895966150788) (lf 2023603) (lf 128658162139236)) (node (lf 10671579287) (lf 16040845519) (lf 3211535) (lf 9371972930014716657754)) (node (lf 129204227498147) (lf 8523620447) (lf 3375461) (lf 6051252713483388846100)) (node (lf 2031801) (lf 135805726941383) (lf 125355869110316) (lf 1044953871544025120)))) (node (node (node (node (lf 10000375941) (lf 8560081975002093977638) (lf 10000375941) (lf 10000375941)) (lf 140200686117039) (lf 109412288167125515646877738) (lf 125355869110316)) (node (lf 270359) (lf 12175256455500821782594) (lf 136905775456473) (lf 8634058113476532584506)) (node (lf 1008911880453079184) (lf 981901281160872082) (lf 3424565) (lf 136354877866086)) (node (lf 95119165653132) (lf 123710025179297) (lf 3449251) (lf 855785094202769428))) (node (node (node (lf 918828891648401540) (lf 118759605223466) (lf 918828891648401540) (lf 918828891648401540)) (lf 106115624206496) (lf 13503584176538449985582) (lf 112163071557696)) (node (lf 18143888236565) (lf 42336231399437) (lf 14093884496544902529118) (lf 136352327729216)) (node (lf 1351717) (lf 1794139) (lf 3227975) (lf 7674512144379207122956)) (node (lf 16040468655) (lf 8634112179769926238370) (lf 7822194192156302082076) (lf 828759098526138390))) (node (node (node (lf 1204243) (lf 118760544862278) (lf 1204243) (lf 1204243)) (lf 46734412128323) (lf 974947) (lf 125358956118106)) (node (lf 2214846487) (lf 6375989319) (lf 3318163) (lf 123159530176596)) (node (lf 15436406946) (lf 1794205) (lf 3539285) (lf 882806691430170636)) (node (lf 105564995944592) (lf 1892455) (lf 8486457122796149047324) (lf 999900282681540634))) (node (node (node (lf 237589) (lf 8781650087062056714310) (lf 237589) (lf 237589)) (lf 14564253893) (lf 135255098540210) (lf 128658296356966)) (node (lf 14966579351) (lf 184724396580942) (lf 3326223) (lf 9371999951612480929882)) (node (lf 129205167022243) (lf 140202833862815) (lf 3506533) (lf 6125057704176870785044)) (node (lf 11585104751532957909034) (lf 9076843046387410583718) (lf 7527136367765052981292) (lf 8560036937906308562980)))) (node (node (node (node (lf 13221666949) (lf 909828290939273254) (lf 13221666949) (lf 13221666949)) (lf 1144019871287591070) (lf 130857656139946) (lf 128654404042796)) (node (lf 10404224882845128286226) (lf 129206375243971) (lf 136905708339416) (lf 8265060184905422045248)) (node (lf 2886000675) (lf 1531270608053633044) (lf 3359035) (lf 5534689831825006821388)) (node (lf 3288719399) (lf 1013431976446263456) (lf 3219847) (lf 999900282278887444))) (node (node (node (lf 1302673) (lf 118759605272624) (lf 1302673) (lf 1302673)) (lf 5033730115) (lf 131407411994831) (lf 119860458373196)) (node (lf 1279039888305635348) (lf 13758980293) (lf 140204310388927) (lf 119860458373196)) (node (lf 6778363941) (lf 12765696389844703002650) (lf 3244363) (lf 8781316788803793485836)) (node (lf 12819226791) (lf 57731139018789) (lf 102265050841116) (lf 936849887629803542))) (node (node (node (lf 10134659219) (lf 936859785516154954) (lf 10134659219) (lf 10134659219)) (lf 15369543875) (lf 1007699) (lf 136354072559706)) (node (lf 6375596059) (lf 14027448519) (lf 3383707) (lf 128657088397396)) (node (lf 401447) (lf 1745101) (lf 3490139) (lf 118759604977676)) (node (lf 12550824083) (lf 61029808136231) (lf 123155772080156) (lf 828753601639006240))) (node (node (lf 85771907383428) (lf 15638143175) (lf 991351) (lf 1917034)) (node (lf 6509830173) (lf 14027432081) (lf 3277083) (lf 125359358771296)) (node (lf 1053944579064422562) (lf 1144037465621479582) (lf 3457387) (lf 972867689397911572)) (node (lf 105015911211163) (lf 8121032807) (lf 8412634126500250615852) (lf 855785095276511268))))) (node (node (node (node (node (lf 1204357) (lf 999900283352629284) (lf 1204357) (lf 1204357)) (lf 102816283967642) (lf 16712016101) (lf 8634031084182186917932)) (node (lf 1237015) (lf 118761216065732) (lf 16712130791) (lf 8043699252721969889338)) (node (lf 106113677893777) (lf 696403) (lf 3227943) (lf 136354475212896)) (node (lf 97318390292645) (lf 53332689952801) (lf 3359091) (lf 7010510426915794632724))) (node (node (node (lf 147339658625037) (lf 1071957877524906022) (lf 147339658625037) (lf 147339658625037)) (lf 175926222913568) (lf 7315742765) (lf 123157785346106)) (node (lf 120407060603027) (lf 981897982156300482) (lf 1007723) (lf 8412670166292385923136)) (node (lf 12013838499) (lf 119311307415701) (lf 3408193) (lf 6272559594774731063308)) (node (lf 7449468971) (lf 15504023779) (lf 3473789) (lf 828747003898052630))) (node (node (node (lf 1695919) (lf 999903583229689918) (lf 1695919) (lf 1695919)) (lf 15235326147) (lf 140203773452463) (lf 139651667968076)) (node (lf 10537361549) (lf 5436465227) (lf 140204243140798) (lf 125358016593996)) (node (lf 1026915284114751620) (lf 122610245066955) (lf 3293521) (lf 6051252709085342334988)) (node (lf 4362477613) (lf 128108474425509) (lf 8633913981795782049820) (lf 8560226081394077073430))) (node (node (node (lf 12013723795) (lf 130856380727406) (lf 12013723795) (lf 12013723795)) (lf 14295801989) (lf 13651140118577370775602) (lf 1835104)) (node (lf 10805829783) (lf 16040714443) (lf 3293453) (lf 123159932829786)) (node (lf 1400875) (lf 6510338139) (lf 3440993) (lf 6051225691885624573972)) (node (lf 20669825044) (lf 135805324288167) (lf 136349911810076) (lf 999900283084193824)))) (node (node (node (node (lf 1597587) (lf 828755801064947750) (lf 1597587) (lf 1597587)) (lf 106115691405487) (lf 61030076604459) (lf 119858310889516)) (node (lf 1237138) (lf 127557846040772) (lf 206716307161192) (lf 8634031091878768312378)) (node (lf 1008894837821505680) (lf 14295916691) (lf 3309873) (lf 9371999957110039068772)) (node (lf 96768634470564) (lf 15101321425) (lf 3375481) (lf 828759098391920660))) (node (node (node (lf 95118293049477) (lf 8560289140584953397286) (lf 95118293049477) (lf 95118293049477)) (lf 106115288670369) (lf 1957999) (lf 1523770)) (node (lf 981871590655615122) (lf 44535388921925) (lf 25502367852) (lf 123158187999296)) (node (lf 15235080355) (lf 16711885013) (lf 3178821) (lf 7231790286609372577804)) (node (lf 11879702699) (lf 15772475619) (lf 3383707) (lf 972867689532129302))) (node (node (node (lf 11879587985) (lf 118760410644548) (lf 11879587985) (lf 11879587985)) (lf 14161633475) (lf 1144045712428351662) (lf 136353669906516)) (node (lf 10537312397) (lf 5302214727) (lf 3187075) (lf 136353133035596)) (node (lf 1324114368627269666) (lf 1843419) (lf 3424597) (lf 828753600296828940)) (node (lf 105564995961004) (lf 127558718603428) (lf 112160655638556) (lf 972865490777276442))) (node (node (node (lf 7748434236364146507923) (lf 8191264204709729747014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6912794691) (lf 1859795) (lf 1867876)) (node (lf 12819095707) (lf 1712209) (lf 3244303) (lf 126458467762266)) (node (lf 129205167038635) (lf 69825498701855) (lf 3391845) (lf 6125039689778361270292)) (node (lf 16644571321) (lf 131407143297191) (lf 1409068) (lf 6494001601647080685604)))) (node (node (node (node (lf 11074117765) (lf 855785095410728998) (lf 11074117765) (lf 11074117765)) (lf 140200686117023) (lf 131407411962059) (lf 9150611975841031946284)) (node (lf 270357) (lf 12175328513094859710530) (lf 136905775456441) (lf 123157785346106)) (node (lf 1008911880453062800) (lf 1744981) (lf 3473717) (lf 139653412798566)) (node (lf 96768634421388) (lf 15101272225) (lf 3506553) (lf 891813891221798932))) (node (node (node (lf 918828892453732493) (lf 999900283755282474) (lf 918828892453732493) (lf 918828892453732493)) (lf 106115221553312) (lf 13503584176538181550126) (lf 126456722931776)) (node (lf 18143888236557) (lf 59928820162629) (lf 14093884496544902529086) (lf 8634031101774372962380)) (node (lf 3020202019) (lf 52232909840411) (lf 3342663) (lf 972858892767887372)) (node (lf 11745452199) (lf 1876069) (lf 8486276978811053899804) (lf 972874286601994262))) (node (node (node (lf 1543675923) (lf 999907981276201030) (lf 1543675923) (lf 1543675923)) (lf 55531042086981) (lf 974931) (lf 126458467762266)) (node (lf 6375612447) (lf 7449731143) (lf 3350935) (lf 9150593983432754987092)) (node (lf 15436464295) (lf 1843413) (lf 3359067) (lf 891813890684928012)) (node (lf 1466419) (lf 61029942616135) (lf 116558702215196) (lf 1044936278955327514))) (node (node (node (lf 5704491029) (lf 8781695136252470034526) (lf 5704491029) (lf 5704491029)) (lf 15637995717) (lf 2023543) (lf 1884262)) (node (lf 14966841503) (lf 14027448525) (lf 3162395) (lf 136354072559706)) (node (lf 837765199746654370) (lf 140202699612367) (lf 3539301) (lf 6493992585651732906004)) (node (lf 11585104751532957909018) (lf 9076870067985174806694) (lf 7822284272944942678060) (lf 828759099465662500)))) (node (node (node (node (lf 13221798021) (lf 936849888703545382) (lf 13221798021) (lf 13221798021)) (lf 1144019321196232862) (lf 130857655943338) (lf 9150638997438796218412)) (node (lf 10404368998033204142098) (lf 129207314784459) (lf 136905708339384) (lf 8633995066380284166208)) (node (lf 3422871587) (lf 186922681532436) (lf 3440955) (lf 5682263784414951669772)) (node (lf 4228259887) (lf 1859683) (lf 3375485) (lf 1044936278552674324))) (node (node (node (lf 1433745) (lf 999900284157935664) (lf 1433745) (lf 1433745)) (lf 5033746499) (lf 131407411994799) (lf 125358016593996)) (node (lf 1279039888305635340) (lf 112713566560397) (lf 140204310257855) (lf 9150566957436944203852)) (node (lf 125905692565667) (lf 12765696389844702937114) (lf 3342667) (lf 828744804203675660)) (node (lf 16040452263) (lf 59930162274341) (lf 116558702215196) (lf 118759605059606))) (node (node (node (lf 10403094675) (lf 118760813297738) (lf 10403094675) (lf 10403094675)) (lf 125907840311491) (lf 1007667) (lf 139652607492186)) (node (lf 4228112407) (lf 14966989007) (lf 3178765) (lf 9150639019429028773972)) (node (lf 860199) (lf 1745053) (lf 3539291) (lf 999900281742016524)) (node (lf 102266595197074) (lf 108203214782563847118798886) (lf 9371954881531346681884) (lf 882806692772347936))) (node (node (lf 954848892909928580) (lf 14564335813) (lf 8523800679) (lf 136355146301546)) (node (lf 6510092321) (lf 123709085556881) (lf 3326235) (lf 9371972933313251541088)) (node (lf 1417261) (lf 9371954918371161129118) (lf 3285391) (lf 8191093040436098662420)) (node (lf 102816351084699) (lf 8121032805) (lf 8633995055385167888428) (lf 882806693040783396))))) (node (node (node (node (node (lf 1335429) (lf 1044936279626416164) (lf 1335429) (lf 1335429)) (lf 1564735) (lf 136355080093924) (lf 116559775957036)) (node (lf 253975) (lf 127557309087940) (lf 17114783975) (lf 8265060181606887161914)) (node (lf 123708011454621) (lf 6107603027) (lf 3309863) (lf 139653010145376)) (node (lf 97318390292621) (lf 193520556818512) (lf 3391859) (lf 972868788909555732))) (node (node (node (lf 147339658756109) (lf 972886382303821862) (lf 147339658756109) (lf 147339658756109)) (lf 106115691389105) (lf 7315693645) (lf 125356808634426)) (node (lf 120409073885339) (lf 1053955576194228418) (lf 1007707) (lf 8634031095177303195712)) (node (lf 15235063971) (lf 14295802005) (lf 3440961) (lf 6493920523659648335884)) (node (lf 4228243495) (lf 15772459235) (lf 3506557) (lf 828750302432985110))) (node (node (node (lf 113261375897744) (lf 1044939579503476798) (lf 113261375897744) (lf 113261375897744)) (lf 13624729795) (lf 1144045712696983758) (lf 126458065109076)) (node (lf 88521223348365) (lf 5436465223) (lf 140203706269886) (lf 9371972922318135263308)) (node (lf 125355399856260) (lf 122610245066907) (lf 3342673) (lf 6125039685380314759180)) (node (lf 1369129474381430828) (lf 125909316706469) (lf 102265050841116) (lf 1044953870872936470))) (node (node (node (lf 14161207443) (lf 1044957171689521246) (lf 14161207443) (lf 14161207443)) (lf 15369543813) (lf 2023651) (lf 136354475212896)) (node (lf 12819112095) (lf 14966972615) (lf 3326221) (lf 9150593986731289870426)) (node (lf 10994736874783114616866) (lf 53332690034767) (lf 3490145) (lf 6125012668180596998164)) (node (lf 1573049) (lf 128108608413863) (lf 112161729380396) (lf 1044936279357980704)))) (node (node (node (node (lf 1597603) (lf 828759099599880230) (lf 1597603) (lf 1597603)) (lf 106115691405471) (lf 109412288176133265261609034) (lf 9150593961442522431532)) (node (lf 1294487) (lf 1663051) (lf 25233924214) (lf 116560715481146)) (node (lf 1008911880453079196) (lf 14698569923) (lf 3375413) (lf 136354743648356)) (node (lf 792728653582860428) (lf 15101321377) (lf 3408249) (lf 972874286467776532))) (node (node (node (lf 112711552835717) (lf 8781650069469870669862) (lf 112711552835717) (lf 112711552835717)) (lf 106115624272048) (lf 69826438324327) (lf 136351925076026)) (node (lf 981886983952629915) (lf 44535388921869) (lf 2089087) (lf 125357211287616)) (node (lf 12013887651) (lf 16711950553) (lf 3227973) (lf 7305577262904345001996)) (node (lf 11879702695) (lf 15772442819) (lf 3408255) (lf 828753600967917590))) (node (node (node (lf 14027071633) (lf 999906881764573252) (lf 14027071633) (lf 14027071633)) (lf 15235375299) (lf 9372022478413690945710) (lf 139652204838996)) (node (lf 720662262378037388) (lf 6375989323) (lf 3195139) (lf 139651667968076)) (node (lf 11678310562) (lf 1794261) (lf 3473749) (lf 7674593209172499939340)) (node (lf 97318457409680) (lf 1044961022799544484) (lf 9150503880653881835548) (lf 828753601236353050))) (node (node (node (lf 1220629) (lf 8781560015069509140550) (lf 1220629) (lf 1220629)) (lf 1468229558850871362) (lf 1859763) (lf 136354743648356)) (node (lf 14966579355) (lf 1513262256791076940) (lf 3260687) (lf 128657491050586)) (node (lf 129204361715875) (lf 8523604059) (lf 3424613) (lf 828750302298767380)) (node (lf 1531963) (lf 9076870068535266394310) (lf 136350985551916) (lf 828753601907441700)))) (node (node (node (node (lf 13221601413) (lf 882806693175001126) (lf 13221601413) (lf 13221601413)) (lf 140200551866527) (lf 131407411765419) (lf 9371972904725949218860)) (node (lf 1269787) (lf 12175328519692063703115) (lf 136905775325369) (lf 125356808634426)) (node (lf 2617548835) (lf 186922681647172) (lf 3506485) (lf 139653681234026)) (node (lf 1433647) (lf 15101206689) (lf 3539321) (lf 936849887495585812))) (node (node (node (lf 647215) (lf 1044936280029069354) (lf 647215) (lf 647215)) (lf 1597507) (lf 110621361574202983892762670) (lf 1572928)) (node (lf 15944730714125) (lf 44535388872717) (lf 14093884496544902398014) (lf 116561923440716)) (node (lf 368677) (lf 50033349713947) (lf 3162443) (lf 8191020978444014092300)) (node (lf 12819226795) (lf 59930162520101) (lf 8633850931400998748188) (lf 855785094336987158))) (node (node (node (lf 1812111379) (lf 1044943977549987910) (lf 1812111379) (lf 1812111379)) (lf 1459212463857246274) (lf 974899) (lf 128657491050586)) (node (lf 2080595991) (lf 7449862223) (lf 3449251) (lf 125358553464916)) (node (lf 126455515504802) (lf 1843405) (lf 3391835) (lf 909828289194442764)) (node (lf 483379) (lf 61029942616103) (lf 8265123215508996046876) (lf 828752502127362080))) (node (node (lf 696341) (lf 14564335815) (lf 8523817079) (lf 136354877866086)) (node (lf 1318945) (lf 123709085573325) (lf 3195163) (lf 139652607492186)) (node (lf 1053937981860438178) (lf 1144037465621479630) (lf 3408231) (lf 828752501322055700)) (node (lf 11585104749883086422042) (lf 1908841) (lf 8633941012189639344172) (lf 972874287541518372)))) (node (node (node (node (lf 1155085) (lf 118759605190694) (lf 1155085) (lf 1155085)) (lf 1581121) (lf 129207784521898) (lf 136350985551916)) (node (lf 10404369013426501148690) (lf 129206509461699) (lf 136905708208312) (lf 112163071557696)) (node (lf 6644097059) (lf 14295916741) (lf 3522875) (lf 5903624713299868942348)) (node (lf 7449485359) (lf 6913040483) (lf 3391869) (lf 7674755343157132083220))) (node (node (node (lf 1695889) (lf 1044936280431722544) (lf 1695889) (lf 1695889)) (lf 13356277955) (lf 140203773485263) (lf 126457528238156)) (node (lf 88521223397525) (lf 13758931085) (lf 140203773386943) (lf 123158993305676)) (node (lf 125905692565637) (lf 12765696388194831515674) (lf 3178833) (lf 6051225687487578062860)) (node (lf 16040583343) (lf 13134568226422340206660) (lf 1277980) (lf 999900282413105174))) (node (node (node (lf 12013707411) (lf 1044949475108126800) (lf 12013707411) (lf 12013707411)) (lf 15369609413) (lf 811091) (lf 125359358771296)) (node (lf 6375596055) (lf 16040730831) (lf 3195149) (lf 136353669906516)) (node (lf 401445) (lf 1679517) (lf 3318163) (lf 1044936278015803404)) (node (lf 20669939748) (lf 128108608643239) (lf 125354795368476) (lf 891813892027105312))) (node (node (lf 116558702747794) (lf 15638077637) (lf 1040503) (lf 2031736)) (node (lf 10625756967207516225564) (lf 15101206673) (lf 3375389) (lf 126458870415456)) (node (lf 26941055131685) (lf 1144037465621381278) (lf 3309935) (lf 8560027921910960783380)) (node (lf 104466155454634) (lf 136904835916005) (lf 112161729380396) (lf 891813892295540772))))))
set_option maxRecDepth 524288 in
private def p15691 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18c0454033809600ca0e6c1d3007a07324c1c0c9046126062a4897f90fe12ca4bec39f078125ee182831880ff020c002807e92f30bac22649778936119c1e649758aa2168a4b9c54b0ada0efc22f83168a3b147445888e492e305b4102496f874e10624b6c107046125ae13183ca92d30da419e496788ee123a4b2c16d0835258e2568451091d25860b681fe83ef075c0fb495f824605da4aec8ef091d256e47e89598ab216442474957860e0cfa4aac049008d254e002814092a3005c018420b83e2082a490c0e9009e24824a7c3ad083125361e4834f04d502ae02e80e3017e02aa122c1a1023609124a5c2b7004d24de1d8893687d70b741bf43e987d20fac239459f895e0e02125c04d018e004c2cf410b8192042a124c24b049211ca46ac1a311a925261838338928f0b2429b4945801601ea4a1c43f098125061d383ca927f06cc0e7493d845606c447a493b844e24e60d881d0841f083c02348a585ce09c2451c3a7083d07ce0eb81f29143238c28781f28b5b0adc01245a9837e11322d3c4bf07020d341bf44338abe10ca2d2c23f04e116861e982708b3f00c41ad80828b370b6c13845998a7e0bba272c583114601ec1e2806108e612540f54245804613940b34243848a090c239459381b614da2c5c2cb05e1136e25184da89ab0b3426a458786ba22922c1c01911411606163826e8aff00640a04413894a104a208c4a50821103e252840e867b129c19e4339894e0ce2259c4a3096507ce25481f2867f129c19f433b894e0cea0fbc4a903ed07d625481f4896b128c25a45558b2615522b4c5a10b3d000e2c580028a6f16642c344cb8b32132a295c5990a6d14a629585288a3f14ac28f45198a5614622b3c5690acd156e2b4855a8aa315a42a8457b8b0615ea2b8c5830ae111962d684648af316b42bc45238a4616022a3c5230a8d14c629185308abf157c2bf44cf8b36133a256c5a90959168e2d384ac8b3f167c25645858b4a12b2268c5a3095911962c284648007134400144cf899e000a265c4cb000523f625388fc896f128c25b48c9890a2322451c019114524de1d78010926b0394047493381d20e4c08649318646020a497c39301d20dfa496c89d06fd14f6291853c89eb13742cc84f492570034135492981ca011a493c03b007e0e02277c1b9089d0cde19b8886807313bc01c492580a20b6c023492380a2248616e80468a6714cc01344e983660742266c039099a13a226ac4d5121d247e028891c8a73166c29c491d835a011a48dc04d021924660258917835e011a48ac03f122701140e74911807e0742487c2c5047a09ba279c4f30071243601d890b8082073a2c3c4e9007115f62d0858708c914862be85208a17157c285490980b62422446c38505922232484c0f30115241e02d89028a5f162c297490582460642044c05b0111240e072808a8a6b148c29a45338a6600e2480c015031223fe091814089d713ac01c48d583e200e446a809a911b00e4179888d09d123f61848365067523ee1b286fc91ef010447b48f9838a089247bc03b03a123d602681d091e7151c29184e689cb142c2af84e491e306bc0a7448d891a23be256858f0b42167a476c05b0119136626c855091d706bc46645658aca0e22474c4770919239e2d785578b42155a2c8c5930b2113c627880388a9716842a548e583ae078225bc47f06d612da471c1d703bd16ae2d685ab0a4d234e16f8046811303c4044450982ce00e4469850891c3046c1ed814c8a0b162c28248df81e2023a288c1df0a22123226fc59b09bd221e23284ad110e161226dc4db096d23762cd85088a6713a42cc84dc89ab14d401c84d509e513b627680388a1b00e413784ed09a7162c29941c7807213c40e384d30a19236e00a814091b306ec0a744fb8afa13ea27bc59b09ed235e091817a91ab13dc469c59b09d5234602d80888a0f134c28341498a0e00e426984f08287050c0038148919f06ec466c121029d2206440848a8b3b0024007814089b716ac26d851b8b3a12b2287c50f0a35232e095812d08e5232619688c78806126a462c3191187154424784d989b216522c4c0fb0711149e23b85888a23163c26bc5a10a21088e2c884d70a4e088a460c1c10445133626688bf8a7e0bc245ec04506fd22ee44c80109137152c2d085628b13128c25b450f8b5a143a289c1e1095a226c28945558b1211922a6c5930a9913fe2aa85ad09fd22e624184c2916f013c11a48b58b5a1552459c201040607640bb45018a0222c62c985128767002c00683b2915f06dc0ba4387870e15962c885930ac922b61828316915708041028123115306dc0bb48a784220802452c355021e0434073822e9147017c03d438f848e0e3a34cc3fb0d31228603d800b028d227e01d803f06f1227601f8043021915be256856f1137164c2d14899824a049c239489789060dda44ac49b090a09c2449c2eb008d04560748378821f045401d810e91230cbc250488f8906127a446c5990a7d222e0d9844c871f0b84152437b81d20e3c086437786f6010c1bb4889894e0a442118339095a1554443c5ad0b39221624683c10b1e15b62d0856c9107129c148833e85ff0be417f80469103163443fc5ad0b5521f623d848e861b01ac056430b86160c34008487b891e21e622b81de82af04a40da815690ef129c1b283090671) (q (ReplayFast.packedGroup 6 0x117422b895c93630c1c4d84aa18db610943034a9f862e154c2a885190b2a21ea323c4790c8d22a623783ab11512a7637383070da92a6e00580808c3b002c189861c95332a440ff4a97903e056c41d49698906084454188b905d625a41bc4a9585c60b944f04a57812e0d8c52b4a9385d60452548c1d903b60042543c20108d62a1a52bca5715052a3e1088230951b129c28d88b511f91bc625384a50de12a2e32d86430cfa2a261b2888892c7165c4b1496981de25a2543c2111166080c0dc84c2950b01141bc4a8384221312365c291082518760ec83ab08e5186e30d8423084a17fa300c61d08461094300461d8c3a10ac36546bb8c36108c35d4a81884a17b253fc105046529f60ea81de94df04dc0ef4969808203d44594413894a146c45a85850af60da44b489d9012e117c22a841309b605945374a7b90ee1bda53cc89902811bce25184a70de525d625389748ce711e43394a7782660e94513c3f7079d1b261b585888c371b24215861a936f289c4db4a758e1610a430d49f5910a163c23089f48fb3115c3ec497d93f6124228ac51512f929ce0f5823091530814454820094e3025c537c2070405291623781fe8a4f291429342238446122a4e5c9cb0ae52946528848a94db01dc18c4a6b8a3221e2534c42f08fa12ca4bac30712e9292e03b8a4a8adf04ec2b74a6780421d724dbc211143d0c764db831c9183081c46048f98a5223e21a5c34b08e529962d18a638aa213d2530c9b709e9278624184c08d8709344f045fb884217ea207c3a3085e103a2fec6c30852109c2fe46c38c2210ac36145fb884a108c2fd4a5f802a00c22bac5730aea14642a88a5f03c5292e4dc8a4a94bf118c18d4a5d80f226e45274a5b8266077a52cc13912f9295e23588a694ab0dac4e64a1f943e1312529c20503fe03b4056456f894a0e84210856f078100be017819094a3163c2ab8876949f27ec2474a018086086a287c4a5074611e450041f38a1e07ca51ec5510ae50fd624383f4849f093c12083ca826304c409183cc92b311dc4ac8a3c949b097c4e94a4b891e29262c781e189ae152c0f04a4788c60c624fbc9f70921289e1088a26948b081c04b820094830ffc1d28a4090030ffc4004a4383aa0802520c48507dd28fe21786fe93f727ec2c74a3d860e2762462c305118928ee00481469473072c0ca4a378082044a462c079118928d612f83d0918b11ec462426984d204fc1e846df8bca01e436f4a3381c6011a518c4a30ad2163c4744a2f835a0742516c58f091528ae18e89b5936a0792514c129036a05ea513c4c7098a121c3e64a2589061312088c0e30221078618c846303c123be4778490944711ec4ae494d803a253246ac0d911a9269616e89a48417068c10549e581b62792470c1a511c104ae095815286fb03bc1be4a0981de2822510c2eb0372011a50fc46b03fd287610884c2943706bc0aa4a19801600140a34a178242054a50ac2a51145284e1d383cc8f9b0b940dc84170895174608d85d08e931d2438584270d911d2621184210d891d0e3a187490f992846028804d0735283e1028185115505160918144910311dc44084b286fb0b8c1a4837c889303c410d4447888e01142244a0d82da0632043c2c7056e021c29943bf884e0efa505c307062d26264c4838a94130d240564a07862611ca3a1c0b901661d0a502c0b90049280e0c1802690030e941e545ab8b5623a2232c4830935047e0ac8800823b047c08e84649403122c232858c93ff0e8421083c093fb0e941e649fb89ae07923eec7b901261f723aac0250ea9136626c88ac93f311dc25949f78b1e27d626b81de92ff04e44714875890612723ecc51503bd1eb63d680930fb11fde0ad81590fed21c64388093012a1d82438c76f01221e9a417c0930fc920b63df80910f351e8e0ae87a2905321c4416882907aa20ba438c87510e20f5c439487587b20f6c43a456192fe15824f9c79102ba1e024f8c07709ea26d447249ef82b605643fa43f3874a0fca27ac07712f5027606d80b7066a16b427a809c86170024007830b065127b6297853a93d7010c01f8112857b0af44f4c2410549027602b80b70139279e465814e93cb0cd404f49e381be13c24f0c24f08e517460d0814c89ff01cc03b85d0817b0cec27f80bc93bf121c260459b8512166c14649dd88c2078a4dcc45508ae26e24e9c3a513a5276e1d38169083527661b4833884cf096c13380109257001449549d79386238a4eac4850939274e20083ca93a3068429b49cf83ba11ca4e6c9890711272e2a8831693930a4443b49c786f2131a4e2c1e1138714642cb848e8a2b15c428a49c18ed602d439049bf8b1e135c47149bb83c226d44dd49bd80ee26ee183831893730c644dbc1e1136b14642a949b3895215a24d8c369067526be26c831892eb25d418b4749816e1d224d6c1af134d04be097813108e526ae43b83650aae158c1c449a9833213c24d3c12102a126961bf89a380760c024d0c0510601267e1678536933b058c411499b834e03842764999809a265e0748046932b06b40c28993824605d24c8c0e7036208ac10c45ab8b5616324c7c2af055a1cb2473c8e706751ed604887b4931b0064040498b87da05424c4c5670b45015602a80590e39261e00e83c9028d05fe0e5802b032104660cc811902fe059a4c2c0eb03a7) (ReplayFast.packedGroup 6 0x2892379c487088a130a378c04f11a5140628088e48ddf042436e46ed83ae01cc4e246e78366266236ec2150426011a36ac79901221ef2368c02914711b2e35081ce8d7311a4235806c8d630eac09e83cc8d57056440a46a989621fea352c0f504011a860d681b30835182e1d383cd0c161a7600e83ca8cd7048c0bc466388de049435c465d8016254a32bc24100211926324877101261d8a324c091012a1ea231ec1b702f5059e2068166849b0934152462583760542227c1bf089d18464218861096221922d7c5af13de1fba033c06708e5182e1d3841f11fe0f322d7c15f0b5d18260de81508bfb207c0ac88028bf720fc0ad88228443210c41d82210fc516be4f7880e8adf0774121408180360202293c16302ba203a224c1d70c490cf64df88e883f311ec24540c586a60d641d3816d0836107c172835f054a093412083cb07a20cf4062856f0bf600ec0148191009a0d7420281d502661bd40fc80cf00de0c240f185170aa20c6432641f983f20de450f40c5874e05b420d841f05ca0d7c15282410796100422685a9007a0314101433d874e05b420f841b05ca0a9412083d10a4e0f2c1fb8133049a0a3c2248029032201342d784910b1e135c2ab86590bf604cc19e45fb83fe17de25d8472867b075419e80cf00de078a19ec09703f20cf41b18a1e8b5f0fdc25b81ff03aa27da224c527074e05b420d841f05ca11242b7c441008e085c2a64449891207a40628203037e086c22481d101ce06440668870818b0284062804703660642293c16d074e107c20d82e50a4e083c10180a1008e07240628190841f0834107454d8142080a293c0290396064228dc2e70515136e23b8680896f00f401d821a896706c410d447d890a0cbc46342fd88fe0dbc18488e709650bde17e82f7008d0cee3ec83c0866f163c2c6855710fe149c19d407186ba0cdc23e8071096e184425284da896f0cdc038847d096d136e3248a22896f1c2c252842514450cde23e8071066e1c3a25ac4290276115a23ec47d096a198c2528421144512d619b870488fb01c4324847d06a6115c09d860b144511f63258353066e196c183835f1515104e53f8046866f0cdc332440b944a168c1bc43a1947e1c1a19bc071074219ac03883a106a612d4338847f0de60d74205836b066e11f2205c35f0bf50cde20985690b5e12cc205833688fb1824368842514c90e86038847d09b60d4c1d084b706be17f225bc3a10cae128c2b485af06d212dc103851b116a23f43558097116606b411980f713990e8625184210742196419b841289b712d4038835306ba1bcc32484d10cba15344de864e88fb0d4c038835f08fa1b7425a865309b618f4365866a89b71b1c2b7870c88fb01c41af84b506a611f436e85f709b50cde28d88b50ad216bc23f84b711fa1aa419b45f78de61a9226dc6f30d42136c34e86cb0bed1a762b484ad0a3616bc28c88b5027612dc47e8207012e29f410044db86d21a741d0847f0612136c54688870d53081c04b8a4288fb01c41af84b506a61bcc35486f70dba0dac23e46ab91fa29c425b46a18d421aac2b786b08d4f1344289854d148d192653a84250842184a2b0c561071110461d084108c17129c252860a8bf3129c25286ee8b4722e41758a24896b0d7c25a455b85c60de225ac5f9096a01c436e83530dde12942ad44b580e2168c25a8465065a192431c84a70dba0a44551456f86122a2225ac4a70dba0fdc1ae856f0d4e12d4302456f894e15bc352c5690ac61b522b7c6a50ade17d22d1c5a30dbb17ec2fe45a3860e129c2d1855114d91b5607e86c186ca0e2235dc24904e11ae61e5801d028119f620284648ce711ec4ad463f808a06e44e3461d85d60de2307c0670119183624384c28ab7183435484b581fa23e4256447d81fa2732038c35300e10e8e0038a9a80e301c423e8969074511f6038847d080a079c43a447d86a60e8e307866506ba19ec1d183a506be11f432e83a508fa1bcc30d85a30ab61b3c1488a7a88fb1bcc32c861b0b46156c33980970c390e8e33d866506be1a04379861b06ba146c2bc85690b5e18fc376847d085e0e8c25a8411040e059410180970cf918fe2098369052229a431f467d8b46156c2b485af0ce619541b58a688ce7104c4d882910c711876256851912c60f340ea8a5a8c1f101403846018016003c18945f9826a029c4b4452d80ee2982265c00f0c390cfe01f837e826b0844543407186a60d7c09a86f5067e0c1c37886010b4615444ba831900e219f426583071515132e12883070c020d7437884d11162168c2ad80b103de1b0430786e704a6222404b80db0e06026c0ea81df115613e219fc35d0de218042d1855b0daa1b744e486b8826b0d7c09a86bb0cae1294511413586be0cfc18384a70c36168c26889750aa2156c458859104a20c64038813509960c1c441848f092221ec53b8672879f0e941e7413584a20ed42f381350997025c454887b144e124209ac9570476096429684cb026a21ea19fc35d0bf20cfc54e86490522129c551c5a30ab621da54ec35d0d6d295e07e8224867f0d7436943398672295c19f4a278266289a455c13500050e1e1c3848e8bf317e421584230c0917e635a84250bf11c0e45488ab07a11b9e3608a9d0dce220c3814963915222ac1e6495985222562379c4a50de5115e4b1851903be))) (q (q (ReplayFast.packedGroup 6 0x54a04fc00b11b20f4c39582990e720f8c1ef80d10e5e1cec16a819b0e36035c01b8053001a002c01c814f025213ac27880450e4a13dc2af81f1013e0ccc20d82a90e6210344f284370b3e1cda14cc19b01a2025c1fb8299037a045a14cc6b90ed60fbc236806c835f056c39340d183361c6c01b80d105860b9c17082db0e6e1cc439980df09e6151c39a8273100e1cb2068c0d10e4606bc393873504f60a5a0d7c00b00720a640d784fc8b43056c391429983361c6c01b800d0b4206bc0d881ad0e461cac39280dd053213b22d0c19b0e3600e429eca43008d13f63cf898b0e750a6628285a10ba10a5e0b18738833700e40474037832e002c0a78036822f002c0a74037801a001439181a70336068439587270e4a247c54881fb006e283c0ac8720806f1c8c0d3872b022e06a439d80370b4e1cda01bc72303421c940d4873b082e1cc420481a70e56247c0fd871d03de234c399803700a60cd44f284fd0a7a0a6414b823d131e291c397491f8e46066c3938039032e045c0d3872b008e0684392800b115e072c10c41178e46069c39581970072247c10e81a90e760b9439882e90e5e08f4175873703421c940cd8727034e1cac01b8053001a00140f78a9103f61c7419a89e509f213f429e82990812283c39081170005247e0d4873b05ca1cc4174872f047a0bac39b81a10e4a066c39381a70e56065c029800b087e05dc0bd818503de07ec390871d022e279400184f891a706a439d803905be247a446c4c108ce1062068c0eb01a11fb606a888c8f3f0b2c16a8733124a1cba291c2cb035613b228ec72b01ba1c6c06c851c8a4306cc46941a580720cac047871a82cf06940b3443587a610d439181af0fda073a21ac03907b61cec175820b8366011a01cc5230e46034401c80f38e5e03ae13d873481a3057439c4039927e1ccc291872301a2010c02082c7147e1c6c07880eb01e60394395871d0e6e1c7c0d3838509da00e429b84d30a4214fc1778735086a1cec53a83d307b2113439c84af05021cb43cf87cd041529d6137815d04721ce4140872c947f28fc0748a5b86561cda49fc93f144f1ce44d4c2830e6904be097817a927f148c0ae87228a4701040a78121086a1cec390816102be1ce449f8726886b1cd421a8a750e3d10d602080930e3610d44d48722886b148c21a873901261c6c13d872f01a203c439581ab09da134c52d8281144e09ba52dc3db14b529d621a873901ca03a438d87370656296e13d872e8a47148c39a443580820574391843513521c6a291c2d505961cbc13b8732886b024c38f80e70e5606ac074873709620b5c068804109e6148c52d84348417082c392493f80760f8c49f8a7182ae064a536c185039d29a6521872694c30b8c39b4a5b87a605524d4c14f00160232494c8eb0e4110c6026892887230b1411d8294836b06f4174844a80ab0f4c02a8733036a1c940d78727037a1cec0cb89a90abe10d40228041095e12c439b839106fd01560da8725037a1cec0cb804500820b2c27984eb0a4613dc2188435081a12bc25887310e6e0e0419983490e3a01540f8809e80cf022c0328066948f09cc39a4a43809a28fe049871e9413024c5044a39865628222d3c0f50b4d0e461c887348347068c276491f83360684393891f0e49288e06f80db144528b61138728944f08e43964a238a3a1c6a504c08b0e3527ce0af87208a3b261438e41f58a3a07d2349c4a50d25180e21484270c0518d631a82090c5127061af807e8d27129c25486928f3f27043cf82b30e65270615b82ad0e6122ae00e826a900f0ab445547f385d209c2178c8f305e11fb60ab89ad03251f263e4880702b2208a3e4c15d02c21fba076c20501da07fa2e9c0770ba51e4e4f9879302b61e2a3a1c7ed0fe502d63a180b48f2705740b187808ed711ac23783ee8ecb02443c9474593821d9205bc7450f9202dc3b547ed82ba058c0b087ec8e8f02dc3a349f987fa04e44fd88e893eb003c00681dc93df0ff43fc40a9874e00340b681db12ca228c10282e501520a924f6c16d141a064c018c04b006116a617285a8939311840ef44138e06104a09dc4290275271e1d6841a867b04e419e49c581c6246a4dec3ad0872106a450c1d7114125ce108822e827704ec19d481392e628b23fcc13906751b9e17586e68d4b03bc35243f1890e10e41f847f38fe6056c0ac87f88fe71fcc0af881281ff0e1407f49b186d227e24d7c23b052a27b412c434b869608124bac16d040607fc23780691412107a3a0c0b901661d023b8c44708960bac262476d837205ea3b4c6dd09891d9e3b38722816b1cd43b480b50ee11d9e3b380b50ed9258e4b489628bd704e409b85ea92d30fec1fe870892c71c3c1fc871292b7069c29b495381e6023a2b7c00f001a15ba298c53109cd23e61d283ff079904a609481b5029d239e170824704e122ce0d98911111522c60de8154867722c4229833a916327d424548ab858a0bc2454c2e30549195e00e865689b313644b345fb8a4e17ea42bc3db07ae215a443c8cb02a5220e138800f02a5018e0318a0890f70e9c20d483f875a2592417c82f0f7d07de20d816503ed1f8e14784188fb3105c15347a9813223f20fac1d703e91c364d7848a8e0b25940b68a448843098c4e9420b81b2082a208c42108211c0e0e581c9008d1bd624184c1037e) (ReplayFast.packedGroup 6 0x198e2378663079915a621385688dc71614371433f80760cfa39cc0930f750cde1b78309066e21f22bcc35d0dad11162228443008d02d602d80b48a3b122428e443b887610f4023456b8ee2130a208c56b0af2104239bc0a10e05029e0828101022a288405382028acb08ac2b247338e661cd639a82af055a1d4a39ac849056e1d5a399c75910b60acc425473186e6112c263472f898a2a4c261472d83d608d230ec2111506187426144f1936a13d2112c0f90449114e49b8964877f0d9427743bd84aa13c4229845513960efa1dcc3bd077227da0dbc17b0eda06dc26141fd86fe085437e870303f90936234824d0c7e250a395c16d148a02921a0c34112dd1ca621c883e8e4f10e44ef4725809a28ba12bc23904ad0f6e429881f07b62192391c80b02b220aa390c78102b21dd238fc7b50f1d1c7619982a48e37129c26844f1884e13c2380c7010ffd1c36242849e8e030f6c40443f588720fd2102c17304091bf636e837e8def254c46f8a248dcb097c1e546db880a0cb424d45dd875604841e645d7855e009a05bc0b70e8902e62eb836f0bb902de05b80b901661cfa10ec4c104391a5e239863f868a0b8c1264055870a015230fc40d07d914360e2861e86230b1415782ef11e6009a16ac2d50a190c3e2398311061e00422f1c4c3070117362f184230b9917fe16582f28a030e9c280844e8ba7029417289648ba31bec1b587108b4f0c9403f45a182da06421d0c3a10e01166617287d880ab0b1402a85988b3f101c13d888e8b0b0dbc37e457190d6215c41144cd859613322b2c4c30dce131228ac16d10f510a621484270bfd0fe609c897f07f2145223cc47907f6122a2b0c40113f9157e36d84230d6d156e12f80688a7b0b9415245358d12109c34b4501887a253a05dc09900e6140405d45238f821eac1dd87b88a431a3c03c85c68a3b177c36b88c50e1d141e2358471025d0cf61fe833c89fb010427e450582b626721f6c2ad072106d61f681b487e30eb41f844e58032139227ec2130c7d0d260a18905028d05261a4814889ef006445d44f38372105c4af41bb83760552278c25510250d1e238846915060d1c45341fd820a08d2017c1fd005e2a42277c56510f90fce2428a4107e627f40de88cc89db0a342d2828a89d3100c4ea44d58fd212643f044cf81d224b222cc0750e19113e20f841903721132089c04d0225111e3ed80930f5d0dfe1bf84c4886f08441bf8a82886b04e41e0c585095a15c428c89c9078110564df896687df0f8c4584371890e0dc422184c086ff08c411786e709850df603985d285ef121c26242e18086268a166c16d0152031452942bd89de113c0ff42a986d2158214ec41f03260b9415e429982da064a14bc56d09ae27741e0427f83ae1442136c2110b45082e22c8884835f211c41b81f10fa906a6006800900f5069603b80730ba9068e171899683371eec048879682cf1b941b586f682971bfc1b48714829303bc2ad41178c12106a088c46712d503d60b98267128103ce1828255062d03ae08080c1011e1ae2069c0f506fd02960b6841e813f0a7420f406b8592038429b403980fe21c201bc447089a0b9420f400183361c6c0008a6902be056c01b872102421c8a01bc001007a056c0a787228003027c2d0809f02c61ce4075872f01a61cb404f803702be1c8405287330472285c000803907a6160404584d300d61c6a052c09f052e029413c872e81a7057c3908121130d0296052809f142e27ca052c037037a1cec0dd872b032e09fc396823907a60b54000803904de134c04584ed01ba1c6a01bc037013f1c9c0888739013e029439183e7143502960a487330e4e00e405280d30596052a069c72701e6034c39281a1022e1ca4393893b0a390296069872502360684393809f008a0b0c17382e105d21cdc398873b144613c428580a481a7056406941498e4e044439c8279013f044439c89a90e5e1ccc163809f0072245c391814902ce1c940e884e903621cec395851d034614144704167807224720a5c20b0e75052600080390e5208b4504871e813f1cbc02281d1058603cc08881490e46059c399809f0e760bac0a5873709a6266c516872a813f06a439482270a3a069426a809e82cf01140008039124628e439b414b944e0b941f787328293244c09488eb032503ce088873901e610d40d28736822305740b089290e45034e393872101a306b453640a5839e05f40b3409f94c21cc2035c1bb037a1cac39d80dd0a4501a61d383d080ab03544cf405380a2148201bc8cd13e5000601c800d01a21cbc04f871d00d201ac00082c305aa0b4c16682c70e761cdc398873306920aa4152841508e612e41be82f7037a06cc0d787228003066c38d873500aa1c8c21b8737013e1c7400080d301ba1c7c3958393006e056c3938999045627aa01bc393007a0114497811504260294088400181a21cbc01b84eb000209b402a872300a6052c2674001806e13b428284d300aa1c8c06880010e5d045e0a485d080ab045c14c819b0e3606ec39580dd00a910de0cd871b01a20cac397414d882e1db204fc09f029a1cec0cd871b007206cc29e814d0e76066c38d80d10e5e0bac52d409f8e4e027c2d043ef921e1cc20a6c0d10e5e0b540cd871b01ae00dc279853509e2141c04f872307b600060a6800104dd027e04f82998016)) (q (ReplayFast.packedGroup 6 0x22e22acc2df089914261ad845e838b161c11a41a1838a184a08dc11b034214222aac6cf04610eae1d5813d07a10c2e0d4830a8a3f1eec39d439d86020a1217ec4a314c904861d387ea822f048408b41f783ae11fc251809906120bf43d4842d0ab215742aa851f073a07da367c91b045d1b264bd889b0d910ece2518a5480cf019c1d9808a816702cc47e42fb807e0bec428460587fa181235fc35f0ad11ad60d1885e8c0b15a41af860485d30b9c17484c68d131a2442587a48d13035c06d87be8ce319c42d0460584160a5a2dbc00f147515b64de812907e1086e0b6821a8ad317841e0c35b078114d62db88d90c0912a64d884a913b114060b689610ba605fc10744d986ae0f0221ec16d107e10f410d4477801a02b2105c133041510a622f83c10cd90c6e12a831a87bb25844608a0c87831fdc4f74375884e27ba10cc72904310a861ba82a111190ebe03b84f087530ebc42c429b875e0a6a175c3a90db5029e17580a6870f01142804297852e117c1c384890d4e258c45b88d2870f0e1c09c820b84161fdc1e0438788be19b215ac16d12ea287a14bc29708be0b7214bc2b5052e27bc21386ce856b0a5c22f8710852f10a41ae829708ee128c15a868909190ad629a845f0df61b1423b86d7146217441c382b509b10a5e214835d08be0f7421486b50e9214d4474858f0ada1afc14b88e90b1e128c2b446bf8d6a117c36286d70e161bec4ac83530dd11ad650682990da200b4338820f0ba611bc49b80a312e10a5e09c89ff052e01dc35a453586b210a622f84290a6a28c4344c4270d1114d651884770a6a1bb42ef44298e6e0f7423b84a3091a117c35f874906d616ac21488808e6f0d5439b81a513f11cde22f8a4b0dad1a2619e86888ce305b439582030e0a0b9439b443b82da2594076843b0fd510a6103842d0e090f7622f82dd08be19c421483dd0ff110a622f84290ce319c44158a30885310a451848f183d608ba470c9f50d851f8e4938a108f2306943cc455f8abe23ba346c1370fe912a621687e2894b12a4252868c8db31f7c119450f8efe057c3c8445f8db2117a1fac50f0cf50e3e1d3838f07e9236603c89b91492122a22fc5e104c601a4359845f0cf520ee401815f10751fee0eb862c8f0b22ec4b7429d82da0a72023c373008d0f864f6801705310e3e1f0838f12dd1de6540867a8d670fdc50986a68d571e140ac877882f31aac3fd417582ea05e2286c50d0d65234e1fb83f112d1104620889fe9177110421f804680670054019442b8d6e10ac30346f384261bca45bc4390252271a454c5ed085619023fbc4270c8119de24086768bbb054c3fb85dc910b098c0344731854a25ba393c3f712821a9a306c04100860854398451b89fa264a10cc439138e1c9c30681690431088628d84ec81a7034c110485f85ca130242dc41f083211044c945e38f1e0904451421986e60862264c8a9098105d60ba88af0082011422085e309911a1620d841d075e0a922e5c5cb0d09216614f86c7887e106235fc6fb084e1afa30bc243140d180e25c88a908310f763018616873f0e7c1ee46178d8e10ac30b421b83fe03b410d48578c420824319470f808a2802366c6cd0e1d214e01e803f08991b3621386cc87030e041cd485184e20a12375c8fb0dd5212e06f87d285370a6c20f484186ee059c43047e78fce024c3e0482b8852184c21586c48f6f0b8c26047658eca1eda409c29b114520464f4844e900f0ba4260474182c6057442088f1105502de05b81590e811fde09483ef10f50f561ea83d707b221621eac81907aa20923f8c85f10a20adc3af47eb806e106a365c04d0d951fa60dc81748fcb24dc20d47c78fd6024c3e347e191e2236411947b18fee20440af87f08e3f1ec40ad871e8f631e1c04887b08fbf00f4020810c8fb3242c0864687865621620b3c68702cd1c1e46f89530989059e383836f02cd1a1e1b281668603013c18046278366112a2e5c3650d0d117e252850f11dd0ef63118627077a1882211c45f0635089633d86a70c6e108c24885970a5216fc112807302be25f2211c5cb08460d7c32045cb8d4e172a07cc0f901f9176e048879c8b971294477450f88461902190c3050a1d03f62e580fd0bb5082e228820a80c30c8403043a9880a044212ec3a904b91336064832300fd0a7614e841a81d7032407544ab833e13321f9c3ff07e5082e255820a81ab03544a340ff81aa03fa135c01b04d51f2e353848c88b70cc443144598952114422d84a50b8a1164346462b8952129431546a78d4e1b661ae86d88067062c01947a7811e237c07282308db3292c32542f784220bda353c76705ba108416e86d90c9616fc320867b00f2108c25286a68bc31e9c32543fb87f6178216ec3fd0cd9087616e82df04391b6652686d88f4f23142df476787f619d23a3c7e50fbe0cac3d346e386d61b8a33cc8e30c4d18d631a86788e831d9c3a087470f951cee39d818c8fab01e418e47bb809206423dcc1eb086d1ed608380708f3f010454247978fe62294260425d84ba0f2a3c7c87b114610fc15247818a42079236cc3fb0db223142f0476d8e06042411947178946129438b406180c202023b5c3fb0e291d66118804d039d1d5e01e804506011d4e4d088b70601045e0ab8116816b261405a474582a218244ed473f91ce0b0239dca5f0321) (ReplayFast.packedGroup 6 0x1f3c031881a80570bbc1c187d8804f1d3440780270a5e203c3a6802b004f0adc270853b0a86009c501858b02fa06043f78825101a048c27981b902ee206c20483908057203c15b84d30a0a058c2d7802b0f06006402a805b103209ec40f405b8f06007c3ed8239058e09bc12b825909020c5403e890703c202fc3d785770f9e035c255839e80ab1e0c02d805d0f5e207c3e780d7095609ec40c8239058e09bc12b825909020e7c0f085768057007c3ed8091103e1ebc015827b103100ae11c8259076a2864481402585960b2441286e71041007e07b80950f0623b4223401780761a840128783002e024400f87ae804b00ec01e803f12aa1d34026801708d611c43bf881d00be0094015812509ee08dc2fd814702820ed41e4817d102e0adc4a5853104b100ae02685ae804b013400c85ae803f01944814017903e03543a6801f1032005c01f803d00561f6c4cc80550b5e1f6c3bf881d058e0bc401f803d1332203c1c98027004a05f40c080b1101a043c4c98973125d015600b80d50e9a1dfc40e82b7102e00fc01e802b0fb6266402a402b81ee00aa06ac017009200aa02ac2810bf500ae39d87da803f09ec00f874d009617ea00fc03f002e09ec13988170efe207415b8055101e013406a858b104a007c35d84b91115007e40b877f103a0adc00f8823002e0fa4015881b05820b141778383067e21d421c86a70c8503563ed854109be09d4395402b868a18fc1ab889e802f1dfc40e8821002e0e143ed881f009a203c015881900ab09ec282402b807600f401f877f103a20841c287db12aa1d34026880f103e00ac15b881705021412015c02b103600ec01e803f0efe20741c287db12aa1d34026880f059201540be818303021fbc40684f312be2094204819f0956162c1b684330a89015601d803d007e1dfc40e83850fb625543a682c905e2009a015c77f103a0e143ed804d101e00ec01e803f12aa1d34164823d055e00ac2eb84dd0a560d94149402b8efe2074157803d02fa060c0c087ef101a257c20482950a5622fa00bc77f103a208400b874d00aa1f6c026880f0056206c0fd81c3062100ae026880f00561dfc40e82c901aa0bbc2a085af09be009c0be81810f150356026880f0efe2074164803f00760aac15b80d5102e203412089e903320a9c20480df11ba142c27589e301b61ebc0e987ce81bf090408c87ef129a141206ac2ab056e1664120881680ab03dc2ba402b904a1dbc3bf881d0592067c2ff853f0a6e164c06f8736802f035440c88210efe20740258049101e1f6c0158017104a067c3f64017903608f402487db0096203c3bf881d104210b402a8017102d015637582ad0a86150402a816302be14bc29c819904b210441f6401780921f6c025880f0efe207400b880d03321fb200bc017009600f42d7818912be05141e4860a80571dfc40e82c905e601243bf881d0592150c29f84d30f4a012c407877f103a00fc0ce819f03322054412880d082e00ac153800f046e1b0c0a6858109760f4c15e402b8096203c0cc880d033e00ac41240d59042035411d881b048e10c43a6804b101e067c0cc8825101a1664015c02b09e616ba218c8210efe2074164855109ce151c21845519042035411d881b0aa21dbe407804d0edd1546123819f0332209440685990556070c0134275807609d211dc77f103a0b2401d84310a861504297853909be08ec407804b009a1d343ed82af140a154213ac8d1088d08ee0cf8199038217ec3bf881d07ee09d440b82ad04760fb412c815f082103563bf881d10420b2406a874d009210c43bf881d059214fc3d2c5930f76111a218c77f05e6207206ac77f103a208416480d50f5e037c29b87a481ab1dfc40e8821059200fc01e80d50fb610c440787a90b261eee4c287ce8f531dfc40e853f05de141415b8275102d07ee407877f103a0b2401e82af06220bbc0be81810a7e16bc406859300d6264c3e781fb102903563bf881d10420b2406a877f103a1e9629f82ef056e205c139881e8f1713cc406477f809e1dbe3ed8575807615d239dc447012a24243c145518aa2111a39bc7cf130a1eba395ca050f051a863ed8575888e02542a8c8d10f05145e2ce865d0625141e3bf81590f150a6e548850682ff1a8439d402f92c205b4382872b12ea0a6c235820302fe0b943b4888b005d108e0b687050e5625d44db82e510a6222c39d41e383c615d428b83c30aa2108a343c8690d0e1f0a338c59d00d101b6236846f00d9001e00389448c2b181433645a986660dda280c139026e185221ec4ad14d612320f9c1f311c90f861d3826902da2594052881315322a442d4850108790a761d380c502da01a414e809f07c117de241826d0bee0fce400827307e517de10882b509862a0c2b58627007a06e4119819101960dea2b5c56b056b031415a44b7896e24e20d0c1a10d5d145609f813d00210f1640a815d108d0e060248a5e81fb0f1450c40fb869a0e0207cc0fd01f603e4356430d8c0a089210dc2110ce20ad20dfc97108de0292076c351074e14540b6826905362a6454881bf12e203b410d830d0bed12a62c7858d0aae21fc25446ed80fe1dba375c2c5055a0bba374c60111311b8e37186ea8db7039c0748a248da327ac4298a370899092612487968d9f011448841138226010447a45878d860a922aec1bb1162)))) (q (q (q (ReplayFast.packedGroup 6 0x1e00387e080c3001c00282a680630c9c0fb801500c204ac1168265006200cc1a780b5000a0a4c4c288ed016e1c8c05cc0b906d60872095c1ed143501860fb80d50f6204ac24a81ed000a221c0aa80610fbe1922095c005093612140dd86d902a9031e0d5848507ce126a05ac03303ee119451289e1044e0fbc3d84033800a0d3c1bb80b5006607b42ae40b5800a0d3c44b849b113e07dc1bd895309ca1922019c7b1016a06a401940b5800a0d3c0fb8377044e005420582e1056a00cc1938284806707dc4a9829280570a8c0fb400586aa11f400a8005090619f401580b50b6e22ac51286f50f2e0964142402b800a07dc241870708fa15741aa835900fe0a4a002c35506b201fc09582c1025600cc1a6835506b211f40fb839b05f2001411381bb0f61001603f800504e2003413040058466222c50d807f002a001413789770512069404a892b01190016119888b03ee286c03f8495034a08cc00a86ab0056038404a89850332023c00280b70b0e2434000817d04ea0b4c06340958ef602541958762825700cc1a6835506b211f40fb839703f6054c09581ab025a180414a828a83f707dc116807f041d00ce0fb835506b201fc23e8a17006608b40fd8221834a1e4a0fdca1700fe101450c808d0e3d00ce00a80b503f600cc11940b586aa11f41c68221080a16dc45582b5050900ce1a687e300660d541ac847d07360be4068888b016909860468648816b0e6c17c868504c2023405a85cd0b860bf42de426f80fe20a41be87a30f11098603f864883f70d541ac807f11be19220d5c155008a220a00ac357002a07ec0d5814283f700541af82af06b60af42f581a50ef50056157826f06a20d7c1ad81f703f6125420284030dd216dc50c8147011a261c00a82fb04f20a1417a82610ed20dec324426186a20d6c157835f04c109e613c873e84c30ddc0b381a50f4107ee157826f03ee126c0fd8467090a1b942cd8a19057e09840468349045a1922137c35106b60abc1af826f113e0dec160c9530c9109be13782bd880a25da137c2bd034a1214241877b04de04e450d86e300550af60fb849b057a28944f0822707de083e0d2820e857b06943bd81390dc61e82124c48304910ad617388a508062252157c35b13810a9e0fb822d0fbe053c3d842a38c9208b438f41ab880a06ac24d4295892a11ca149c649045a1ec2002c08d01aa0014018427580461e1c4ad84dc84df083c0ab818c84bb055c09581bb03fd096610a82fe83c704e4213825503c5095e2db88ab0b3507de0fb849f111e1a043cc825700fe0d64332836b10c20d4c44b425786aa0d3c42042479432263211ec22f030a07fa11dc1bb143608ba0fbc1f700ee192a0fbc49f08d201bc1a7835b06aa0ca41ae823b08ce11ac3868665111e0ddc2df864102ce196418488890cf620440fb8045007e18b44a8843b14ce17b211dc88f0d0102ee35e80bb0d150826104862c846f1a9c21e421d86ca1762107c72102be056c3b9417f880a21d2090c3a708360484429817e83f709742db41ed890a231a059c0b30d8104ee1f080630275074e213843483870cbc33e41ab88ce1b920d0c47b14a1067650b8a708303010c0c0419980ca02320cbc47b0ced06262338602814f041c0534183871e0fc20c0c045043905de01d876c829b0cbc447414587fe0f3a0a0c27f0d2900be017842282770d7c076411984b6274a089ca7f046603a4222410b80b60a72072c3af0da5038e45d845281bf04cc28440d984c61c9a06bc2e7100d035649a88df0465031e06382cf05ae21ba063c86d05a221ca05fc69d079902a63548804813b167447f8a14812b056441340838b3a0a9203ec3d50ae101ae10781fe80c7084415a405f8ab6117a02dc3a7014a04f409f80a90546004202cc3070951014e19688aa80571df40ac8788804f050c013861303da00aa013c053004e04e402c833b10560d6c525860680b3009c029813a80ab0d5c214405385ba009a015c1cd03421a32013c1cd0a1a050c28081ed0fe900961988284803f055424389e680371eac04987d6802f1fcc4fa86ba8027207c009881d003e1f6c00b83990036043449980e510421ebc13b832b1031006e009881d04fa205c13b881904720a0c411801f0fb60e64282880f003603043e7401b9032004c40e801f0fb6044c49e8101102a014c06c882507aa06ac16a40138036007c3ed80250f06207c00980c71261009600f87db0122015200dc01f0fb6006c07187cf00b61ebc0138817103e02443c1832500b2039c40a802b004a01fc058810111aa1c94406401b903e016c3d7801f0fb6005c04887830216007c3ed8027102e00ac02d87af01221e0c49e83250036017c4b6808280bf00ac00f87db00b61ebc00b80910f0624f44c1810c80bb2894198405b803e24d43ed4055926a1eba015c027102e149c4118281103d009e3a68027003e1f6c01282b7127a00ac0be894b09ce151c17783830226015448d80e50f5e207c04884cd0f05015600f87db02fa252c26e8815004a04043818055035620944c186e705ca03043c18821103602743e7405580aa2052015c01f0fb624f440a8025002e00ac05885ad09ba073c0cb80558a6e037406c87368057007c3ed893d102a009415b80170056150429f8539039e065c0d681b30a6e01ac406882501ba0364410861f0f5e) (ReplayFast.packedGroup 6 0x83e25d8489023504ae108812a826b19642538134841b11d4106877912b908360e485f8841712243dc41f7845a00720c4c189098d071e0fb822e833f067c0e341fb801e0ea400841f7845608b400e8564808f0dc4379821105ee05dc02341f18e06072c1b9876883db041439641e388b223bc55088c508f6122c2c784d703c6171421285b083c7075c53785350b660c842da41e188b21de411b41c986a60d3c1a6848906620d3c03f8489039207ac3cc41c9869e06920e0c6d3089201dc18e40e781ce12ca0dfc1f30c5d06ce35388ee814b0e9c05241af88ba14b42524019803229e20d6c0310c3502960b685d3014a04ec1a585868353238c3c04199827e09a422f4197828610a20c5c43d08a211742884187874e11cc30b8671062500ae399802a830b061c00a417b91421a520b5c2550272109c0f1846108c60f0c51e831a825f0eac034863c824b04bc300817a805f08440928729005d059e47082a481bb01dc0f040ab86621e62011c9d5004608ec0ae8012804727540b3823b004608ac2fd40238046275411d822f03161f22011c9d50476004c05581670f4e1f04002887502fa1d7c2fd81cb039208ac42381a701ba22440b580b10202008c20984dd0586256a0b5c75f12662274433844d00fa21ac139827705ae1fc429941678f4e1f9a055c1670396275411d849d08d61e9c3e080910fce1e7411587c901a208f405581af0c51059e4ea823b0bf5051e10a81cb0dba22ec20d841d08ce1eda0a0c341098d04d645488ee8257120c08dc1eb003b0004118822f090611d42358351069e0d4c00e867f052e04cc11e8115891e03862c784d7017b1fec0ef401d8906013423a846708d6073c45486cb035a07fc31587cb0dbe007202ec7130cde0fe43174001800208c401ac10700430e541aa807f0f21000633280bd090e08ec0108231045e120c00980350c0a03dc08a80010d4e1acc393818504be178a000c93502fa0d8c26380f70906121c23a8467091616542b3812b02a606140c583c9026a0174266838b06ba1d94164889d01c2069c313840902360004048873c823714cc08d82b7106104d649a817d01ee1ef41c5884d0eb6210c41980dd0592252c4e884dc82570f2c131845a822b0efc32940bd804208bc1b184c703661d6201ac65b06ca199a010c487090608ec0098147046203dc117812b028217bc09b80350042050c402811509720ba43804035875e1932010c483028e08c41178487047604ac2f780f70cb60c24026835b0c860d742e0803500421d7405e811509720b8c04b809912de04d43174147846203dc27786648283120c24387130cc20efc32a412b828e03dc09584ef0ca104ae0a3860501ee121c1df814102561be20a0c0f7028e0efc243847508ce11ac0a081670dfd05061fb8153026608f40a04153946a117a0a3c483028e0d7408089830662023c36a41478906121c389812b039201340a38153030a22745198115108a20d43e981f10c5d059e009848708ce0f2c0b582e900fa12e40b3416b822a16940b3c86707b22152095c483090e258c203812b10ce0ba408a415388ce0f441318a3506c1051e23589c5040104ae241848712c6101c43384b900f9049e54186a50c390496108821b02da287c3828029040603bc45d41218e4e23ba085c29d0266077c0ea835b01e7042c16640e982da04ec09040c780ee1b4a05cc97102da076c101821701c502de1f18608816b181405b83c10d7e12d443e858f018e02d42f980b90be902d635f86050c66155c18685690c0a109c05c89b30d060d4c05a86a2818f0f0405b86bf0c0a1a6c05c86d2816b19cc05a8876816f15a41ae80b68177122401340b787fa02da05cc47b118603ca05bc375016e1afc248858f0a960ed431c83bd115a26cc0eb83b8816f02dc35f84910b2e14a425a85e7061a122439481970d7e0c342b4820b02da283414c83dd0382012c01681db0446038c103854c816f1afc32286bf096a179c05b8a310ad20d4c24885970a52163c35f80b913ee075419b863a8173128c26d86bf061a04cc1db83dd03aa15f41828638816f15a435f86050c8a215c2d58353067a172a05ac097051e06fa04ac20d0db102063c680910f65018654c8477040500ce4828194801f003c1d8816b0063106c29e841e805702ec2e7401d895a144c28c81d703ca04dc2f84015819608d2003c0e9112500160f68005080a005400283f70cea19b400387f70039001e003864a803b29645318572800b001c002801508ca007401582570e8600cc01889a513420b6c144892b01021c8c04a816706a60692018c1f7002a0014003801d0056095c019828b051a08fc1358292803b001400a801d0057031c0aa87570515007600a8005005600c400e874280632454018402b8d62126c23383cd142e00ac019c005002a023c06a804300632684276402b800a001c232802b00fe03241a983770f8e059c3a0401d800e285c32e808d131a00aa003c35d000e07dc018801d006612541e48147024a049c18f84728067001c018849b090a285c19382eb143202340154031802a0014003830b03da0bac2c18a19011a192444e82710739001e01880b503ee00cc1a78005002a001c194846d0c1e0f441498649025208b428f85eb0ef601cc05c880a800f0bac03088ed00660d3c05a87ad000e04e400286e30e45)) (q (ReplayFast.packedGroup 6 0x11d4235845f026600bc22f813301e629741fd827f0b7500be45484568057005c012c01d044900063258017016a009400088c50cb20d4c2df40018002089423a846b094e00ac22f8133091e163c26b88e312ba18b407988a880570c1c23a848f0b1e152c2ab83170df6129c23a895d0d8a0ac443b4025802e007c1838475091e163c2a5831900f20d7c2df401f86a2196200cc46708d6258425d8964802f120c33f4007800a120c36d8007042210dc54188b9045a0e4c196861d014e0d1c3ef801f090610dc03f800509320882003c005005e0e4c01286db0906001c00b817f005608a43b8840b06a61f7a00bc005005e0e4c01284830aba006411484991172168c00b80330b6e014c18082868067120c2b2874280330094002855d065a004c24185650dee00642d7402f800a2894114887513221bd401286db0906001c0aa802f080a0cb40a6810d01960d4c0928191028616ba017c9e10dea0094003803f089500960178025144900be241802f004a130a017c6f3005e24842418565000a23340038a2907260d8c36d80f708860fbc0da895506f2063c1a7861b035e0a1c12889cd038100be0028483004a22e42b2811309d21264464807f0441009611484e8800f001c2438439098608a42748024800f001c0178033038e084400e86cd00b900ce0f5802f800e00142418033086e15742b28499005e050c3a14033806a110436d8483000a001c45885650de200ec24c874308821b6c21f8955028616dc50c803300a607741248286807700d424185651162001c43a859f0e0e004c11784bf02b620f441c832b0f6500d60028007117227842ae89910452254c19685af0026006650c898d00310086009801982b60202003c02101ee0074003803d020a013400c887b12de17740b2828f005607ac33380350b5e25cc4c9403583d6018c1178207006a0d3c4d58658805722e4114817e8033001c0278049009a041401d8021074e0064031803303221d140b287cd005615540f58405000a0bac1e585a7044100ae07b801d040e08a40bf8035069e098c0154035803a1b7c0df4019800e0134082803f00420e9c00e8035042206ec11484bb02fe179403985af0b3a216c1528047069e0064055404788e20d0c2c34035874e00942028a250906198c34b860a804b007433f4007804a10fc22088bb0dba001c36d811b09890096010802512de018c4ed81a30982131c06a86dd0752227406580eb0a2a0652012c021004a0a8436e8140804b25bc43d83a709fa068c26389b7042a08a4457851b001604c444283d101160d8414080c90da900860e181eb0069007605686150002015409f83590392007401080250422011c119860d039603440304025803a1a9c000818900a90086000848903d60d64010401d815a18540008055027e0d541ac835703921224031807b072e0e5408181090702009405781eb00fe1e9c00e86b903f61b7203dc48903d602b40008055046208d40e580d1028d009630a8001015a018c1d383570392048c0f88167032225bc0dc8025098a08cc0bb8006804b1bbc25f839a800303bc08880ad0396000406881470d4e01ea000c615015a03bc012800102220854381818101ae117c0938489050a0d6c19841278c2a097c22f411181de000430a80ad0222117c0c68195057e04ba088c48902221cb2091c43f0752132436341118c2a02b409e80ef042a084c01280010452044400a810503fa064435a8785036d044630a81c900f61c9c1e3821701b20d8203dc4910b1e135c03d40ef804a0724244872f14e503564c881f6804b185423380250e4e054c099847500020832012c615015a119c0a98025039603440e4825104b6097c13186590f1e129c35384910b1e152c505855e804b1224478861508ce009425d841b0d4e12442c784d702a601ee09980010179009630a846702a604cc00081c902ca13f446b820f08320a3c08883f70cb200940a484c7040e06840bd40258392122430a80ad0002119c0a984fd11ae0664012835f11e203bc0fd81ed0db9009630a80ad03920004233848702a613f446b820f0832066401284890cb2239c0b2813302fa087c0f580d500f6007410384bd105a02040bd86890d0e0d9c0cf40258c2a119c0a984890002072427e88d7041e1064006802506b60a940f5803f0389009630a8467090e054c08883c9091200040e484fd11ae083c20c88e706c20ae401241118c2a02b4000846702a6072427e88d7041e106409e83cb0cae0aec077811106c103be24480eb0e5900060e48489042203bc0f5800081df18540568211005e0724541861d024e1e7c077846f0ad6080c0cc8119053502b630a80ad036628d430a83a5015a0d7c0d6835b02461a9c0f141e1918a188a0d9c0ad06b604cc09181ad0d4e02b41af81e0835b048c30a805f0c2a0e9c0568217031304cc23d820c815b02b430a81c908be048c0c483a710b60934470889902ea1e3a0c4c12303921a4c30d81b2825719743748517139d048e10580ad8c2a086c22f859d015a185410d845f08ea119c0e4848903d608d454789950f1e1a4c0d640ad8256040c30a821b08be041c23a846708d607242ce865d015a229c32c84a7035a264c33581230fd2084c0c441ad8f1e06b43e5421b86ae04aa106c0e1091504ae0958615041a072402f851b041e21ea10bc3f70dc9) (ReplayFast.packedGroup 6 0x3e001800f046a072c002802309261bf454a805500021c1c140840506be08c4103887100d201bc0668735048e064c0b281f30c41003e0018023080a001424984e9046200a4007887101e2019a014c00300c601242d48005004609ec11880b101121d1c00180630b520014140840500aa087c034882f0fba0e1407f82c90da6161428182550051003e001823500da13a411881b1019e061401687eb11be003a036c985018621c2034c3f7050601a2035c055074501a600184d50e72126404987c480bf143c0b181610ee900562838161002901660018005093208b43ef88cd0f25015e0d2805580060cb4002405391961f82027c10f01f21bb2023c4b10d0d01161048636807b068c01dc041117900d623f898112f500ce3b88627012900be3d580910eed00a62a382ee804b14a452b4011802205cc3f2841f05ca1c7200cc03d0089005e11580e6802b05743b9400f80da24da001c0030cfd002601d87088007013c00b835f08be04cc0048003004a00d4027801706be117c0fc858f09ae04cc00180bc8013003c00b4003802e003c00b83590392196400c804f000611ec02f8133149d000e00480250032013c43e858f0a9600cc02f83a7022e1024023800314160a3c451896f070e113c4808559058626bc15982ad005d00260378009002e006401484a7009e031402f865d06be0d74133842b0241002600480c1002d002600b801506be005c05184a70666006402780c5001203d41fb835d085623ba00ac019009e017c00b80c50052014a001c06f0666005c00c804f018a017c0f780b1004a282c128872703f2163c2ab89571292025c06d8057013613e427d800306be002400a8901019d0056062835f0b3a1b444f587308007013c128872703f21634012847b09c6013c00c825112820c1c253803300be0e9c08b8017016212240f58013152e047413d8003002a094c11c875480a7236c06740338032013c02f8017018a24541d3835f06a60094041844e802f005c1aa85e0802f013c00c80330bc203640fc858f09ae042c00b8429026607e42c784d711c616542b385570bc20c54027834f0cb2079403580b30d2900d63b584150d31005e00c804f074e00cc02f86e506b604cc1fb813b002e0d4432c835703f2163c26b88e30d2a01ec02c868e806700d40a18053006604dc023848900fe13fc0f58776806700cc029c069006b014c09b8055002e0d6c06c803480ab0094039807500aa1daa039c053026e07e42df86810b1e015426b835b03ca016e03c864a80ab00943b388a91461014e00c802500a6017c30c85b906b604cc23c805b13f5014e2148133004a18642dc84790b1e135c03981e4808b011402a404f808e19b2012c047004a19b2017c74f02b61d42012c0190ac204cc1d68a4d0842100408c801709b6045400c80bf02662a44079802e8033013c00c802506b6014c22f404f8032013c1af845f02660fd4040404f8c961a9c02740818d4e062a03dc5c9118a1a42035c5c700d6175200cc081011601ec1aa801880f701ec04580470bbe009435388e90b2a159c2e8858881170d64023870b0092011c37d804701020d7c36289590af1020601280470e2101ee02386fa80eb097c393406b81be238a034c35b032d018e197800480c30f7c1f2847280bb213c42483350fa1016e03c860680ab05c4035405382661a9c248858f09ae21e438b83f50919013e46c85be80930d4c32c404789b202d2018c09903e9003e1ae800e80130e9c451803104820a7c004809d00d100060008436807f0fcc0024027800a17dc1f9802680771c2c2178710805701d43644027818a03a200ec0a91011005e0128047001e005c00e81e10b75007601d805f0266075c3b389f6802f005c0b9800103b202941d384cb013e00aa00bc3a70002009c4518017017e0f2c1278251152211ec2398303091e163c2a583170c95005e1fb83a7001e005c00e8153007e03b402d8360807f04cc23d848b0b1e135c000865d007d009e23d816d074e000402480bf07961b9407a825103b611cc1878303004e1962024c3a702a604cc00083f70cba12442c784d7007f00bc0ef835103aa061a01dc047004a10042b6402983b20812013c48f0b1e16442a5831708561c6a007c35f06a6007400780290912009c012800100760fdc09a403b874e250450980bf0cc6182c32e88ff0fca0d2c21f835f13d100a6012840901620074244817d018a05b439480290b42064c4d6840712d207a441b875f048a004a014c029005a02e405180a101c5003e1a98025007600fc023835f08be003c0a78133030601240708491091e1c9c22a8251153d0126347864713ad011e00b80b50cd900fe244801d004e00941d3803b000200fc1fb86b30e4e264c2b786e50f1d00fe32584910cb2163c2a58a0b004a09440348001074e04aa01dc0250002110401d803f10f605bc0ba403f803a009422080bb007701140b4835f0d09005e1ac80168067181c46285b8802f0d5c00b802b807610a200bc017003315a428e4017803a009410c805f0266005c28c859708f219d200bc8e303ca077c29081d5027603ca000c00106ae00cc00b802b000211d401f801906b215a42148133138619e201fc033002e00041a68475091e164441584d1094e196201dc133005d00ce0008359006500d6454818a8067005c015864b090e))) (q (q (ReplayFast.packedGroup 5 0x1e1288015000e0064010800f003611c409481ff00ae0072010c055001e06940018001001e018c02a807f000a12644bd801d0aa608cc28c80590a1e05840d4401d8006000402a800f00fe001424c88cf00bd006e0018063001e0014000849700a61f7c4f340078006003c02a88eb1436051400c81a5000d005600a801980aa192a00ac0030002003c02a807f000a12640d280150266015400781a509e1004e00180630cc90046007802b0b7d003e1ac835f0006190402a80110a9e15242a9857b116a1464325807702d62394336862d001e009c01f83f50cf619d40248291060e103c19c86808023015427a864a801f000c00280010932125c0388941074e284c0248663048602fc32e80108003003c02a81a50032000c007805500fe004c3ca806300020214195879b099e00e200cc00f00aa01fc3d387608027000c0028017001e015403f827b0f3a058c0ae878d1436004a00bc4e90005001e27881390cd9000600180010556001c241800f00aa1c1c01c40018002007c32040018006120c1bf8207002e015400087fb003226ea00bc019002e0154000868f0d6e00c400f4019802e015402d4017801e015400085c713e21752007c003001e005c1af8006802f01543258003002e13a400d8003093a11ac007810504ba008c3da8019039e17ea00dc00306be101403b864102d619b200bc35f0c821fec02a800f020e0084001800f002e10b400e80f70036127423a82a90091008629686d28037000c1fb801d09460154007810701ee10140e9801b0dad005e00b801d80aa1b844f88630803703742b186fb07120da40244017800600a4274823b0026003c49a802d0036015400b811f048e066a00bc003005200b4007800509d208ec00e817d126a0a0413d8055005e28644c68047002e0082025c36b0dfd011e00781070eca01242d48047105900be11d8013001e16bc1158179034e19b409c87fd0ffe1eac017808704961d2a00ec00f020a041c0a185af0456073c01d85eb003900b620280028053000c4ea802902ae008c24e846700aa003c08380f7005a1b4c02583b30c9d012e20d8aa0805b27c431640298026012400189d5001e041c2d48029005a0d9434a402d80aa0d944f886d28053219c43483d70ce9006e00780c10006001413e8283093a119c1e5835f001e041c3a982d905be10643a4875701920124080887507d624d413b84e905da03dc02e801b00fa269c416802f0052148c1dd85da8053129c4c485848037000c0028283001e041c02480c9020221d41f5893509d2052c416400f8006003c03684e9046208d40d881cf0096033c03580890afe189400981590035) (ReplayFast.packedGroup 4 0x6000805500ae004c02b80550072013402880fb0011004e48e81ff08d6004a000c0230002210a013c021004e007c02a80571231009e010819c804700e43404009801200860158012803f2a5c50b883a801300e40048861067e00ec010804510ca009c419801f00462174016840d0cf500b620e802782ae2a5a011c039067e0b8c01e80d2803f00e400488610b521c640188863003e009c01681d30045002601c800900961c52004c03110c6002401c8037007e2a5a01bc03902ae02dc0de812d006d002602983db0062218c016803902ae219400984670836285c00481391005014e1b1803110c600e40d5805900a61844340405984e200b42db85fc80630fdc0184045807625e2000c0010089000e0bf800280af00043674055800223da029c0010e1d013e37b8002808f000431a403f800222ca01cc88f000500ce197800280631284001402f8926000a015c485000500a61968002804f000434f402380021aba010c00103a10076000810e8037000431b40198002073200ac49d0005004e24f800280230004356400f800212da003c00103cd001600081a5009d0006001800700c6003c0008005092e126400a81330272006c0098019002219b43ea8681142623e43fd821104da00cc50e401b801e16fa00ac00f00aa06940038a2b0031)) (q (ReplayFast.packedGroup 3 0x234020800b00ca0014000806102a10006001808f011a001400080030c1e0194017847300aa03f42d7400580060234032800d0016023c021804111be013c4c28015005605442268271040201f402383c48007005c00d8003000200a4325400380120014007800100521b4c00880c7000603944f880dd0a5a12bc09981370d2a14940ea80350bd20f741d0400580120014009800306de0122001c0010052039409c86690006197a009c01b000200a4325800f89ea0ebc2a9815f00490016002800f06460002007c009003a21c2002c005001300cc000c0010042007a000c019004e00e4000800f152d00060008027152d) (ReplayFast.packedGroup 0 0x1c001860f011e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15691 : (runProg 6 (evenMask 217) (s15691,get4 s15691 0) p15691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h27 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u12 := (R (R (R (R (R Z4810 u27 27) u56 56) u76 76) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u100 := (R (R (R (R (R Z5451 u27 27) u36 36) u56 56) u91 91) u120 120)
  have good : Claims4 f s15691 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7526 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1496 u94 94) u125 125),(R u100 Z2695 100),Z5266⟩,⟨(R (R Z490 u76 76) u90 90),(R u100 Z1858 100),(R u57 (R u43 Z3032 43) 57),(R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120)⟩,⟨Z787,(R Z2080 u120 120),Z3454,(R (R Z5847 u56 56) u120 120)⟩,⟨Z1079,(R Z2453 u107 107),Z3825,Z7096⟩⟩,⟨⟨⟨Z267,(R Z7594 u28 28),Z267,Z267⟩,Z1614,(R u62 Z2777 62),(R (R Z5420 u27 27) u91 91)⟩,⟨Z628,Z1911,(R (R Z3123 u122 122) u128 128),Z5607⟩,⟨(R u65 Z840 65),Z2171,Z3610,Z6887⟩,⟨(R u7 Z1141 7),(R u57 Z2512 57),Z3875,(R Z7167 u44 44)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7727 u44 44),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1692 65),Z2866,(R (R (R (R Z5461 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u110 Z682 110),(R Z1973 u118 118),(R (R Z3258 u125 125) u128 128),Z5736⟩,⟨(R (R Z911 u84 84) u90 90),(R u110 Z2323 110),Z3690,Z6919⟩,⟨Z1182,(R Z2582 u58 58),(R (R Z4964 u27 27) u91 91),(R Z7255 u28 28)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z7763 u28 28) u44 44),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u100 Z1751 100),(R u57 Z2946 57),(R (R Z5489 u27 27) u91 91)⟩,⟨(R u7 Z725 7),(R u71 Z2016 71),Z3375,(R (R Z5787 u56 56) u120 120)⟩,⟨(R u20 (R u4 Z986 4) 20),(R u110 Z2396 110),Z3758,(R Z7043 u28 28)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2645,(R (R Z5048 u56 56) u120 120),(R Z7448 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7530 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1557,Z2719,Z5286⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R u100 (R Z1868 u68 68) 100),Z3071,(R (R Z5539 u56 56) u120 120)⟩,⟨Z804,(R u57 (R u43 Z2095 43) 57),Z3519,(R (R Z5854 u56 56) u120 120)⟩,⟨Z1108,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3837,Z7104⟩⟩,⟨⟨⟨Z287,Z7615,Z287,Z287⟩,Z1638,(R u62 Z2790 62),(R (R Z5426 u27 27) u91 91)⟩,⟨Z644,(R Z1923 u69 69),(R u62 (R u57 Z3131 57) 62),(R (R Z5629 u56 56) u120 120)⟩,⟨(R u65 Z849 65),(R Z2186 u122 122),Z3619,(R Z6891 u28 28)⟩,⟨(R u7 Z1148 7),(R u121 Z2541 121),Z3879,(R Z7198 u44 44)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7742 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1700 65),(R Z2873 u120 120),(R (R Z5469 u27 27) u91 91)⟩,⟨(R u110 Z691 110),(R u7 Z1986 7),(R Z3263 u125 125),(R (R Z5747 u56 56) u120 120)⟩,⟨(R (R Z916 u84 84) u90 90),Z2336,Z3707,(R Z6942 u44 44)⟩,⟨Z1210,Z2602,Z4978,Z7293⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z7767 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1757,(R u121 Z2956 121),(R (R Z5493 u27 27) u91 91)⟩,⟨(R u71 Z740 71),(R u71 Z2022 71),Z3382,(R (R Z5825 u56 56) u120 120)⟩,⟨Z1053,Z2404,Z3763,(R Z7064 u44 44)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2651,(R (R Z5215 u27 27) u91 91),Z7481⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7584 u44 44),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1583,Z2741,Z5299⟩,⟨(R u12 (R u4 Z548 4) 12),Z1879,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z5550⟩,⟨Z808,(R u121 Z2128 121),Z3564,(R (R Z5861 u56 56) u120 120)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2485,Z3860,Z7126⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7644 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1655 u94 94) u128 128),(R Z2848 u56 56),(R (R Z5430 u27 27) u91 91)⟩,⟨Z652,Z1930,Z3231,Z5649⟩,⟨(R u65 Z856 65),(R (R Z2291 u76 76) u107 107),Z3641,Z6895⟩,⟨(R u71 Z1163 71),(R u121 Z2551 121),Z4923,(R Z7223 u44 44)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7746 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1712,(R u57 Z2938 57),(R (R Z5481 u27 27) u91 91)⟩,⟨Z705,(R u7 Z1993 7),Z3321,Z5762⟩,⟨(R (R Z966 u67 67) u84 84),(R u126 (R u110 Z2382 110) 126),Z3713,Z6987⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z2611 u118 118) u122 122),Z5015,(R Z7354 u28 28)⟩⟩,⟨⟨⟨(R u26 Z450 26),Z7830,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2963 121),(R (R Z5498 u27 27) u91 91)⟩,⟨(R u71 Z748 71),(R (R (R Z2053 u8 8) u36 36) u56 56),Z3388,Z5833⟩,⟨Z1064,Z2435,Z3780,(R Z7078 u44 44)⟩,⟨Z1461,Z2661,Z5233,(R Z7497 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z7590 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1600 u91 91),(R (R Z2766 u118 118) u125 125),(R (R Z5304 u56 56) u120 120)⟩,⟨Z609,(R Z1897 u5 5),Z3117,(R (R Z5578 u56 56) u120 120)⟩,⟨(R u1 Z817 1),(R (R (R Z2159 u44 44) u46 46) u58 58),Z3570,(R (R Z6555 u28 28) u44 44)⟩,⟨(R u7 Z1132 7),Z2498,Z3866,(R (R Z7133 u28 28) u44 44)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R Z7690 u28 28),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8)⟩,(R u1 Z1663 1),Z2862,(R (R Z5454 u27 27) u91 91)⟩,⟨Z663,(R u110 Z1952 110),Z3254,Z5715⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z2316 u46 46),Z3663,Z6899⟩,⟨(R u71 Z1171 71),Z2572,(R (R Z4934 u56 56) u120 120),(R Z7249 u28 28)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7753 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1735 u2 2) u36 36),(R u57 Z2942 57),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u7 Z719 7),(R u71 Z2007 71),Z3337,(R (R Z5780 u56 56) u120 120)⟩,⟨(R u20 (R u4 Z973 4) 20),(R u126 (R u110 Z2390 110) 126),Z3737,(R Z6996 u28 28)⟩,⟨(R u121 Z1279 121),Z2623,Z5035,(R Z7407 u44 44)⟩⟩,⟨⟨(R u26 Z459 26),(R u100 Z1850 100),(R u57 Z3020 57),(R (R Z5502 u27 27) u91 91)⟩,⟨(R u12 Z770 12),(R u100 Z2061 100),Z3445,Z5838⟩,⟨(R Z1074 u69 69),(R Z2449 u107 107),Z3801,Z7086⟩,⟨Z1485,(R u20 Z2670 20),Z5258,Z7520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z7527 u28 28) u44 44),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R Z1497 u94 94) u125 125),(R u100 Z2700 100),Z5267⟩,⟨(R (R Z492 u76 76) u90 90),(R u100 Z1861 100),(R u121 Z3045 121),Z5511⟩,⟨Z794,Z2083,Z3475,Z5848⟩,⟨Z1088,Z2454,Z3830,(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R Z7595 u28 28),(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 Z2780 62),(R (R Z5421 u27 27) u91 91)⟩,⟨Z631,Z1914,(R u62 (R u57 Z3125 57) 62),Z5609⟩,⟨(R u65 Z843 65),(R u110 Z2175 110),Z3613,Z6888⟩,⟨(R u7 Z1143 7),(R u57 Z2518 57),Z3876,Z7170⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z7737 u28 28) u44 44),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1694 65),Z2868,(R (R Z5462 u27 27) u91 91)⟩,⟨(R u110 Z685 110),Z1977,(R (R Z3259 u125 125) u128 128),Z5739⟩,⟨(R (R Z912 u84 84) u90 90),(R u110 Z2326 110),Z3691,(R Z6928 u44 44)⟩,⟨(R u20 Z1183 20),(R Z2585 u58 58),(R (R Z4965 u27 27) u91 91),(R Z7256 u28 28)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z7764 u28 28) u44 44),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 Z1752 100),(R u57 Z2947 57),(R (R Z5490 u27 27) u91 91)⟩,⟨(R u71 Z733 71),(R u71 Z2018 71),Z3376,Z5817⟩,⟨(R u20 (R u4 Z989 4) 20),Z2401,Z3759,(R Z7049 u44 44)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2646,(R (R Z5051 u56 56) u120 120),(R (R Z7449 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7561 u44 44),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1579 u27 27),Z2731,Z5288⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u100 (R Z1869 u68 68) 100),(R (R (R Z3092 u44 44) u58 58) u64 64),Z5540⟩,⟨(R Z805 u76 76),(R u121 Z2117 121),Z3524,(R (R Z5857 u56 56) u120 120)⟩,⟨Z1114,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3854,Z7105⟩⟩,⟨⟨⟨Z289,(R Z7627 u44 44),Z289,Z289⟩,Z1640,(R u62 Z2792 62),(R (R Z5427 u27 27) u91 91)⟩,⟨(R Z646 u69 69),Z1924,(R u62 Z3181 62),Z5631⟩,⟨(R u65 Z851 65),(R u43 Z2207 43),Z3620,Z6892⟩,⟨(R u7 Z1149 7),(R u121 Z2542 121),Z3880,(R Z7205 u28 28)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7743 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1701 65),(R Z2874 u120 120),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u110 Z693 110),(R u7 Z1987 7),Z3317,Z5748⟩,⟨(R u20 Z921 20),Z2339,Z3708,(R Z6949 u28 28)⟩,⟨Z1222,(R (R Z2607 u118 118) u122 122),(R (R Z4988 u56 56) u120 120),Z7294⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z7768 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1763,(R u121 Z2957 121),(R (R Z5495 u27 27) u91 91)⟩,⟨(R u71 Z742 71),(R u71 Z2023 71),Z3384,Z5827⟩,⟨Z1056,(R u43 Z2407 43),Z3775,Z7068⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2656,(R (R Z5216 u27 27) u91 91),(R Z7484 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7586,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1588,Z2744,(R (R Z5300 u56 56) u120 120)⟩,⟨(R u12 (R u4 Z551 4) 12),(R Z1893 u5 5),Z3105,Z5562⟩,⟨(R Z809 u76 76),(R Z2131 u107 107),Z3566,(R (R Z5866 u56 56) u120 120)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2487,Z3861,(R Z7128 u28 28)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z7648 u28 28) u44 44),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1656 u94 94) u128 128),(R Z2849 u56 56),(R (R Z5432 u27 27) u91 91)⟩,⟨Z653,Z1931,(R Z3232 u64 64),(R (R Z5650 u56 56) u120 120)⟩,⟨Z864,Z2295,Z3645,Z6896⟩,⟨(R u71 Z1165 71),Z2556,Z4927,(R Z7238 u28 28)⟩⟩,⟨⟨⟨Z387,(R (R Z7750 u28 28) u44 44),Z387,Z387⟩,Z1717,(R u57 Z2939 57),(R (R Z5482 u27 27) u91 91)⟩,⟨(R u7 Z710 7),(R u7 Z1995 7),Z3326,(R (R Z5771 u56 56) u120 120)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u126 (R u110 Z2384 110) 126),Z3715,(R Z6993 u28 28)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2613,Z5016,(R Z7359 u28 28)⟩⟩,⟨⟨⟨(R u26 (R u12 Z452 12) 26),Z7831,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R u100 Z1846 100),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5499 u27 27) u91 91)⟩,⟨(R u71 Z749 71),(R (R (R Z2055 u8 8) u36 36) u56 56),Z3390,Z5834⟩,⟨Z1067,Z2437,Z3782,Z7082⟩,⟨(R Z1469 u30 30),Z2663,Z5236,Z7499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7591 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1604 u91 91),(R (R Z2767 u118 118) u125 125),(R (R Z5307 u56 56) u120 120)⟩,⟨(R Z620 u5 5),Z1903,(R (R Z3118 u122 122) u128 128),Z5601⟩,⟨(R u1 Z823 1),(R (R Z2161 u46 46) u58 58),Z3589,Z6884⟩,⟨(R u7 Z1135 7),(R Z2505 u128 128),Z3868,(R Z7134 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7693 u28 28) u44 44),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u1 Z1666 1),Z2863,(R (R Z5456 u27 27) u91 91)⟩,⟨(R (R Z675 u30 30) u46 46),(R u110 Z1955 110),Z3255,(R (R Z5729 u56 56) u120 120)⟩,⟨(R u26 Z882 26),(R Z2318 u46 46),Z3665,Z6900⟩,⟨(R u71 Z1172 71),Z2576,(R (R Z4952 u27 27) u91 91),(R Z7252 u28 28)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7754 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u100 Z1741 100),(R u57 Z2943 57),(R (R Z5486 u27 27) u91 91)⟩,⟨(R u7 Z720 7),(R u71 Z2010 71),Z3341,(R (R Z5783 u56 56) u120 120)⟩,⟨(R u20 (R u4 Z976 4) 20),(R u126 (R u110 Z2391 110) 126),Z3739,(R (R Z6997 u28 28) u44 44)⟩,⟨(R u121 Z1280 121),Z2632,(R (R Z5039 u56 56) u120 120),(R Z7413 u28 28)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u100 Z1852 100),(R u57 (R u43 Z3021 43) 57),(R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u12 Z771 12),(R u100 Z2069 100),Z3446,(R (R Z5840 u56 56) u120 120)⟩,⟨(R Z1075 u69 69),(R Z2450 u107 107),Z3806,(R Z7091 u44 44)⟩,⟨Z1487,(R u20 Z2675 20),Z5262,(R Z7522 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7528 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1498 u94 94) u125 125),(R u100 Z2706 100),Z5273⟩,⟨Z493,(R u100 (R Z1866 u68 68) 100),(R u121 Z3046 121),Z5534⟩,⟨Z798,(R u57 (R u43 Z2086 43) 57),Z3501,(R (R Z5850 u56 56) u120 120)⟩,⟨Z1103,Z2463,Z3833,Z7098⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R Z7596 u28 28),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 Z2781 62),(R (R Z5424 u27 27) u91 91)⟩,⟨Z632,(R Z1919 u69 69),(R u62 (R u57 Z3129 57) 62),Z5611⟩,⟨(R u65 Z845 65),Z2177,Z3615,Z6889⟩,⟨(R u7 Z1145 7),(R u121 Z2535 121),Z3877,(R Z7178 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7738 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1695 65),Z2869,(R (R Z5463 u27 27) u91 91)⟩,⟨(R u110 Z687 110),(R u7 Z1981 7),(R (R Z3260 u125 125) u128 128),(R (R Z5740 u56 56) u120 120)⟩,⟨(R Z913 u84 84),Z2332,Z3694,Z6932⟩,⟨(R u20 Z1193 20),Z2590,Z4975,Z7285⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z7765 u28 28) u44 44),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u100 Z1753 100),(R (R u57 Z2948 57) u58 58),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u71 Z736 71),(R u71 Z2019 71),Z3378,(R (R Z5820 u56 56) u120 120)⟩,⟨Z1023,(R u43 Z2402 43),Z3760,Z7054⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2648,(R (R Z5054 u56 56) u120 120),(R Z7450 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7568 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1581,Z2735,(R (R Z5289 u56 56) u120 120)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u100 (R Z1870 u68 68) 100),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5547⟩,⟨(R Z806 u76 76),(R u121 Z2119 121),Z3550,Z5859⟩,⟨(R (R Z1124 u94 94) u118 118),(R u110 Z2482 110),Z3858,(R Z7118 u28 28)⟩⟩,⟨⟨⟨Z290,Z7630,Z290,Z290⟩,Z1649,Z2825,(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R Z647 u69 69),Z1925,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z5635 u56 56) u120 120)⟩,⟨(R u65 Z853 65),(R u100 Z2282 100),Z3632,Z6893⟩,⟨(R u71 Z1158 71),(R u121 Z2544 121),Z3881,(R Z7211 u44 44)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z7744 u28 28) u44 44),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1703 65),(R Z2876 u120 120),(R (R Z5471 u27 27) u91 91)⟩,⟨(R u110 Z696 110),(R u7 Z1990 7),Z3318,(R (R Z5750 u56 56) u120 120)⟩,⟨(R (R Z943 u3 3) u27 27),(R u126 (R u110 Z2377 110) 126),Z3710,(R Z6961 u28 28)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z2608 u118 118) u122 122),(R (R Z5009 u56 56) u120 120),(R Z7303 u44 44)⟩⟩,⟨⟨⟨Z436,Z7820,Z436,Z436⟩,(R u43 Z1779 43),(R u121 Z2961 121),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u71 Z745 71),Z2030,Z3385,(R (R Z5829 u56 56) u120 120)⟩,⟨Z1058,Z2411,Z3776,Z7069⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2658,(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),Z7490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7588 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1589,Z2757,Z5301⟩,⟨(R u12 (R u4 Z557 4) 12),(R Z1894 u5 5),Z3106,(R (R Z5569 u56 56) u120 120)⟩,⟨(R Z810 u76 76),Z2136,Z3568,(R (R Z5867 u56 56) u120 120)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u110 Z2493 110),Z3863,(R Z7130 u28 28)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z7649 u28 28),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1658 u94 94) u128 128),(R Z2850 u56 56),(R (R Z5438 u27 27) u91 91)⟩,⟨Z654,Z1936,(R Z3233 u64 64),Z5713⟩,⟨(R u26 Z869 26),Z2310,Z3651,(R Z6897 u44 44)⟩,⟨(R u71 Z1167 71),Z2560,Z4932,(R Z7244 u44 44)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z7751 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1729,(R u57 Z2940 57),(R (R Z5483 u27 27) u91 91)⟩,⟨(R u7 Z714 7),(R u7 Z1996 7),Z3328,Z5772⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u126 (R u110 Z2386 110) 126),Z3733,(R Z6994 u28 28)⟩,⟨Z1235,Z2619,(R (R Z5018 u56 56) u120 120),(R Z7360 u28 28)⟩⟩,⟨⟨⟨(R u12 Z453 12),Z7852,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u100 Z1847 100),Z3018,(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u71 Z751 71),(R u100 Z2057 100),Z3441,(R (R Z5835 u56 56) u120 120)⟩,⟨(R Z1070 u69 69),Z2441,Z3783,Z7084⟩,⟨(R Z1470 u30 30),Z2665,Z5237,(R Z7512 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7592 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1605 u91 91),(R (R Z2769 u118 118) u125 125),Z5308⟩,⟨(R Z621 u5 5),Z1905,(R (R Z3119 u122 122) u128 128),Z5604⟩,⟨(R u1 Z825 1),(R (R (R Z2162 u44 44) u46 46) u58 58),Z3593,Z6885⟩,⟨(R u7 Z1137 7),Z2507,Z3873,(R Z7135 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7694 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u1 Z1672 1),Z2864,(R (R Z5458 u27 27) u91 91)⟩,⟨(R (R Z676 u30 30) u46 46),Z1957,Z3256,Z5730⟩,⟨Z897,(R Z2319 u46 46),Z3670,(R Z6907 u28 28)⟩,⟨(R u71 Z1174 71),Z2579,(R (R Z4956 u27 27) u91 91),(R (R Z7253 u28 28) u44 44)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z7755 u28 28) u44 44),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1744,(R u57 Z2944 57),(R (R Z5487 u27 27) u91 91)⟩,⟨(R u7 Z722 7),(R u71 Z2012 71),Z3372,Z5784⟩,⟨(R u20 (R u4 Z980 4) 20),(R u126 (R u110 Z2393 110) 126),Z3741,(R Z6998 u28 28)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2635,Z5041,(R Z7445 u28 28)⟩⟩,⟨⟨(R Z488 u76 76),(R u100 Z1855 100),(R u57 Z3029 57),(R (R Z5504 u27 27) u91 91)⟩,⟨(R u12 Z777 12),Z2071,Z3449,Z5842⟩,⟨Z1076,Z2451,Z3823,Z7092⟩,⟨Z1490,(R u20 Z2681 20),Z5264,(R Z7523 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7529 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1553,(R (R Z2714 u84 84) u120 120),(R (R Z5274 u56 56) u120 120)⟩,⟨(R u43 (R u12 Z500 12) 43),(R u100 (R Z1867 u68 68) 100),(R u121 Z3055 121),Z5535⟩,⟨Z800,(R u57 Z2089 57),Z3505,(R (R Z5851 u56 56) u120 120)⟩,⟨Z1105,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3835,(R Z7103 u44 44)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R Z7614 u44 44),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,Z1637,(R u62 Z2789 62),(R (R Z5425 u27 27) u91 91)⟩,⟨Z635,(R Z1920 u69 69),(R u62 (R u57 Z3130 57) 62),Z5613⟩,⟨(R u65 Z847 65),(R u110 Z2180 110),Z3616,Z6890⟩,⟨(R u7 Z1146 7),(R u121 Z2538 121),Z3878,(R Z7192 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7739 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u65 Z1698 65),(R Z2872 u120 120),(R (R Z5468 u27 27) u91 91)⟩,⟨Z689,(R u7 Z1984 7),(R (R Z3261 u125 125) u128 128),Z5742⟩,⟨(R (R Z914 u84 84) u90 90),Z2334,Z3696,Z6933⟩,⟨(R (R Z1206 u8 8) u56 56),Z2596,(R (R Z4976 u56 56) u120 120),(R Z7288 u44 44)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z7766 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u100 Z1754 100),(R u121 Z2955 121),(R (R Z5492 u27 27) u91 91)⟩,⟨(R u71 Z739 71),(R u71 Z2021 71),Z3380,Z5821⟩,⟨(R Z1046 u5 5),Z2403,Z3762,Z7055⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2649,(R (R Z5211 u27 27) u91 91),(R Z7451 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7578 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1582,Z2740,Z5296⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z1871,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5548 u56 56) u120 120)⟩,⟨(R Z807 u76 76),(R u121 Z2126 121),Z3563,(R (R Z5860 u56 56) u120 120)⟩,⟨(R Z1125 u118 118),(R u110 Z2484 110),Z3859,(R Z7124 u44 44)⟩⟩,⟨⟨⟨Z292,Z7631,Z292,Z292⟩,(R (R Z1654 u94 94) u128 128),Z2836,(R (R Z5429 u27 27) u91 91)⟩,⟨(R Z649 u69 69),Z1928,Z3211,(R (R Z5640 u56 56) u120 120)⟩,⟨(R u65 Z854 65),(R u100 Z2285 100),Z3635,Z6894⟩,⟨(R u71 Z1161 71),(R u121 Z2550 121),Z3882,(R Z7217 u28 28)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z7745 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1704 65),Z2877,(R (R Z5472 u27 27) u91 91)⟩,⟨(R Z699 u94 94),(R u7 Z1992 7),Z3319,(R (R Z5751 u56 56) u120 120)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u126 (R u110 Z2380 110) 126),Z3712,Z6966⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z2610 u122 122),Z5010,(R Z7322 u28 28)⟩⟩,⟨⟨⟨Z440,Z7822,Z440,Z440⟩,(R (R Z1788 u3 3) u36 36),(R u121 Z2962 121),(R (R Z5497 u27 27) u91 91)⟩,⟨(R u71 Z746 71),(R (R Z2052 u8 8) u36 36),Z3386,(R (R Z5832 u56 56) u120 120)⟩,⟨Z1062,(R u43 Z2413 43),Z3778,(R Z7072 u28 28)⟩,⟨Z1447,Z2660,(R (R Z5220 u27 27) u91 91),(R Z7491 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7589 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1595,Z2761,Z5302⟩,⟨Z599,(R Z1895 u5 5),Z3107,(R (R Z5574 u56 56) u120 120)⟩,⟨(R u1 Z814 1),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3569,(R (R Z5870 u56 56) u120 120)⟩,⟨Z1129,(R u110 Z2495 110),Z3864,(R Z7132 u28 28)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7650 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1659,Z2851,(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120)⟩,⟨Z657,Z1937,(R Z3234 u64 64),(R (R Z5714 u56 56) u120 120)⟩,⟨(R u26 (R u20 Z875 20) 26),Z2313,Z3661,Z6898⟩,⟨(R u71 Z1169 71),Z2567,Z4933,(R Z7248 u28 28)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7752 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1734 u2 2) u36 36),(R u57 Z2941 57),(R (R Z5484 u27 27) u91 91)⟩,⟨(R u7 Z716 7),(R u7 Z1997 7),Z3333,(R (R Z5776 u56 56) u120 120)⟩,⟨(R (R Z969 u67 67) u91 91),(R u126 (R u110 Z2388 110) 126),Z3735,(R Z6995 u28 28)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2620,Z5029,(R Z7401 u28 28)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R u100 Z1849 100),(R u57 Z3019 57),(R (R Z5501 u27 27) u91 91)⟩,⟨Z758,Z2058,Z3443,(R (R Z5836 u56 56) u120 120)⟩,⟨(R Z1072 u69 69),(R Z2448 u107 107),Z3786,(R Z7085 u28 28)⟩,⟨(R Z1472 u30 30),Z2666,Z5243,(R Z7518 u44 44)⟩⟩⟩,⟨⟨⟨⟨Z247,(R (R Z7593 u28 28) u44 44),Z247,Z247⟩,Z1606,(R (R Z2770 u118 118) u125 125),(R (R Z5310 u56 56) u120 120)⟩,⟨(R Z625 u5 5),Z1909,(R (R Z3120 u122 122) u128 128),(R (R Z5605 u56 56) u120 120)⟩,⟨(R u1 Z827 1),(R u110 Z2167 110),Z3596,Z6886⟩,⟨(R u7 Z1139 7),(R u57 Z2509 57),Z3874,Z7158⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7695 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1689 65),Z2865,(R (R Z5459 u27 27) u91 91)⟩,⟨Z679,(R u110 Z1968 110),Z3257,(R (R Z5735 u56 56) u120 120)⟩,⟨Z909,(R Z2320 u46 46),Z3689,Z6918⟩,⟨(R u71 Z1175 71),(R Z2581 u58 58),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),(R Z7254 u28 28)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z7761 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u100 Z1750 100),(R u57 Z2945 57),(R (R Z5488 u27 27) u91 91)⟩,⟨(R u7 Z723 7),(R u71 Z2013 71),Z3373,(R (R Z5786 u56 56) u120 120)⟩,⟨(R u20 (R u4 Z982 4) 20),(R u126 (R u110 Z2394 110) 126),Z3756,(R Z6999 u28 28)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2643,(R (R Z5044 u56 56) u120 120),(R Z7446 u28 28)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R u100 Z1856 100),(R u57 (R u43 Z3030 43) 57),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R Z782 u8 8),(R u100 Z2074 100),Z3451,(R (R Z5844 u56 56) u120 120)⟩,⟨Z1077,(R Z2452 u107 107),Z3824,Z7093⟩,⟨(R (R Z1495 u94 94) u125 125),Z2694,(R (R Z5265 u56 56) u120 120),(R Z7524 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15691 ok15691)
