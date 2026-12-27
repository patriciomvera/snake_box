import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s42063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 8560181050895361425440) (lf 57349)) (node (lf 103914654638221) (lf 8265042148516679974936) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405487) (lf 900825484362317888) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 7305577262904345001996) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 84122371432581) (lf 3408225) (lf 1044936280029069354) (lf 84122371432581)) (node (lf 8265006124671624741008) (lf 981870487519576092) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758931077) (lf 15033172054) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 7305766414088694906892) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 94567060389932) (lf 7674755370644922777670) (lf 3288473613)) (node (lf 11068532859376786292748) (lf 105557411676212) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8043708269824413548682) (lf 127555697860712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 936849887495585812) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 112155958018059) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 1008911876090232886) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 6493992579054663139336) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 6272613645666841002010) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335429) (lf 3408193) (lf 855785095276511268) (lf 1335429)) (node (lf 4228112411) (lf 9371954879332323426328) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 139650862661696) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862875) (lf 8781325796003048243212) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1155085) (lf 3391859) (lf 7674728336952530599984) (lf 1155085)) (node (lf 11611185315) (lf 94563771793452) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 123152148201558) (lf 1646665) (lf 1646665)) (node (lf 1654954) (lf 8781650055176219508748) (lf 1654954) (lf 1654954))) (node (node (lf 11879587985) (lf 136347495333899) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580074636) (lf 1144016568389681204) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 6272523563778688778248) (lf 121509793849541) (lf 121509793849541)) (node (lf 140754200477880) (lf 5903651740395191353366) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88520954912905) (lf 16644137080) (lf 88520954912905) (lf 88520954912905)) (node (lf 12886417560) (lf 835638) (lf 12886417560) (lf 12886417560)) (node (lf 6376054807) (lf 8560036922513145774088) (lf 6376054807) (lf 6376054807)) (node (lf 3326223) (lf 7231889373497756303386) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 7305703377987562766374) (lf 2483101701)) (node (lf 53328528793629) (lf 1116978477548339228) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695649) (lf 123158724870216) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510223393) (lf 828750301761896460) (lf 6510223393) (lf 6510223393))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 1044942878038360132) (lf 7527046280383705464964)) (node (lf 7046750217) (lf 864785693300752428) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 999873891919446024) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976937) (lf 7305604288900155785236) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161207443) (lf 139647037456438) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 1117004865827602484) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 7231790284410349322248) (lf 7449747535) (lf 7449747535)) (node (lf 14093884496544902398014) (lf 828753600967917590) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120407194837147) (lf 702645108243398680) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 7379562422871689527354) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549291054145536024) (lf 999900281473581064) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3244315) (lf 8191246166121964421146) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 8560145025396877279270) (lf 13221666949)) (node (lf 106113677910169) (lf 8043645193033766928412) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 13690912844) (lf 14161584323) (lf 14161584323)) (node (lf 15637979301) (lf 7453250294686092181516) (lf 15637979301) (lf 15637979301))) (node (node (lf 1302673) (lf 10201653272) (lf 1071984267011932264) (lf 1302673)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 792723702625468452) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974899) (lf 7674584206371291693076) (lf 974899) (lf 974899))) (node (node (lf 85771907383428) (lf 105558888153099) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362477613) (lf 1144034160575987764) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 6493947543058389352456) (lf 16040845519) (lf 16040845519)) (node (lf 17249067233) (lf 999900282413105174) (lf 17249067233) (lf 17249067233))) (node (node (lf 15944730714125) (lf 10200989720) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 12482953274) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 8560181037701221892104) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424553) (lf 7305703374689027883040) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 8560289137286418513952) (lf 155655)) (node (lf 6936696433977169445004) (lf 918817893713018904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200686117023) (lf 9150485886046581620800) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701903) (lf 8559955859918876213260) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 900799099506311300) (lf 3424615) (lf 882806693846089776) (lf 900799099506311300)) (node (lf 2886000675) (lf 900814488306352172) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 123159932829786) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 7674728317161321299980) (lf 8121032807) (lf 8121032807))) (node (node (lf 5435957257) (lf 1008900880973791243) (lf 8560289158177139441734) (lf 5435957257)) (node (lf 97318390292621) (lf 5771804724) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 999907976779907142) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 7305793440084505690132) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797335) (lf 1144026463994478603) (lf 2214797335) (lf 2214797335)) (node (lf 12550824083) (lf 13422362678) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229187940496) (lf 7453223270889304653832) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326217) (lf 7305631313796454940698) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3522881) (lf 999900283352629284) (lf 1335431)) (node (lf 6375858207) (lf 774704903586414620) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 1144019866924793920) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202699612367) (lf 6272586616372495335436) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 8781541988576371720240) (lf 81000833945388945089052676)) (node (lf 6912598055) (lf 1116987273641377836) (lf 6912598055) (lf 6912598055)) (node (lf 40136939708425) (lf 1144050653250650198) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 6493929535256949604372) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 105557411676171) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 105559961894964) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 7305541231908302716936) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007707) (lf 7674539171474529533974) (lf 1007707) (lf 1007707))) (node (node (lf 720660063086346376) (lf 123154362794070) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136352328261784) (lf 123151745466422) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232641372183) (lf 7010555456314998652936) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 828759098794573850) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 8560081975002093977638) (lf 4630618117)) (node (lf 53328528777233) (lf 10469425180) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595545760) (lf 981894675970048072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490641) (lf 7674566187574735667212) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 139271) (lf 3441023) (lf 999907981276201030) (lf 139271)) (node (lf 7046832137) (lf 109962706092076) (lf 7046832137) (lf 7046832137)) (node (lf 7047028745) (lf 999876090942701580) (lf 7047028745) (lf 7047028745)) (node (lf 7449944113) (lf 6125039689778361270292) (lf 7449944113) (lf 7449944113))) (node (node (lf 1220629) (lf 12482723851) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 15033172020) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 8559955857719852957704) (lf 6375989319) (lf 6375989319)) (node (lf 141304358887615) (lf 8191102048734865047574) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 702645111598841880) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 8043645209526441345082) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1549304248956157976) (lf 7305766411889671651336) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3375389) (lf 8781587012478017601562) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73735) (lf 3359067) (lf 7674737338654227218470) (lf 73735)) (node (lf 106113677893785) (lf 112160655638556) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 1605796) (lf 828759097855049740) (lf 1605796) (lf 1605796))) (node (node (lf 1433739) (lf 1116976279532273688) (lf 8191246185913173721150) (lf 1433739)) (node (lf 102816082649251) (lf 981879282807259180) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 101166210834470) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7231871355800711905300) (lf 679987) (lf 679987))) (node (node (lf 47832446984211) (lf 1116998268757737483) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783085) (lf 12482723894) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 7674539163777948139528) (lf 6510223437) (lf 6510223437)) (node (lf 17248821441) (lf 8191210135125922136086) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 7084387477402337886232) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 136351925076026) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867162) (lf 8560289124092278980616) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244331) (lf 855785095008075808) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 7305658340891777351716) (lf 548875)) (node (lf 8117414155484147122316) (lf 123155503644696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1144019871287689390) (lf 8265060184905422045248) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825364451407) (lf 6272568601973985820684) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 106507) (lf 3342703) (lf 999900284157935664) (lf 106507)) (node (lf 11476983971) (lf 981879282806980652) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 15033221216) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860233) (lf 8560181039900245147660) (lf 860233) (lf 860233))) (node (node (lf 82209907429036952849055752) (lf 102258474123275) (lf 8560289163674697580624) (lf 82209907429036952849055752)) (node (lf 103915728511141) (lf 864793387331960884) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 1071971068376105040) (lf 59928551661581) (lf 59928551661581)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929))) (node (node (lf 1677893641) (lf 14630469639) (lf 1677893641) (lf 1677893641)) (node (lf 11363716796102272647188) (lf 981896874993221686) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5839151123) (lf 6272640657369000624136) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 7453223280784909303834) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7674737337554715590692) (lf 1597579)) (node (lf 14966595743) (lf 85765531271196) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 9371954901322555981888) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621479582) (lf 7305604284502109274124) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 112710479126669) (lf 3187075) (lf 891817192172601406) (lf 112710479126669)) (node (lf 11208507526) (lf 837764094462738476) (lf 11208507526) (lf 11208507526)) (node (lf 7047028807) (lf 1144034160576086106) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 8191029990041315360788) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422740499) (lf 9060401206) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 981894675969933364) (lf 7449468971) (lf 7449468971)) (node (lf 936861435992506508) (lf 5534689829625983565832) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105565) (lf 7305631311597431685142) (lf 2105565) (lf 2105565))) (node (node (lf 828750302635262088) (lf 139647037456470) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11585104751532957909034) (lf 1008926169741606966) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510272537) (lf 7674638242969750470664) (lf 6510272537) (lf 6510272537)) (node (lf 3162391) (lf 8560081968405024210970) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 891813892429758502) (lf 9463472261)) (node (lf 87046200935750735069642768) (lf 1116978477548355612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 981894676775387208) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 828753600296828940) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 253963) (lf 85771235328007) (lf 999910180299456586) (lf 253963)) (node (lf 1333122667527831560) (lf 112161729380396) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128107132035271) (lf 792716006044074006) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657385143260479568) (lf 7305631310497920057364) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10182728842672787832836) (lf 1116994970222805003) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288719405) (lf 119852807929908) (lf 3288719405) (lf 3288719405)) (node (lf 14027448519) (lf 6493929528659879837704) (lf 14027448519) (lf 14027448519)) (node (lf 140204310257855) (lf 7010555464011580047382) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6862900449933387776138) (lf 774702704563159064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 7527172404258653405242) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696389844703002650) (lf 7305793433487435923464) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211553) (lf 8560027928508030550048) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122439) (lf 3490139) (lf 8560226090190170095654) (lf 1122439)) (node (lf 123708011454621) (lf 10469687324) (lf 123708011454621) (lf 123708011454621)) (node (lf 1459205866317692932) (lf 8265123241897275113548) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 57731273252903) (lf 8191147079233580695564) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 94561490010123) (lf 8781695118660283990078) (lf 1695879)) (node (lf 6862972516324592599178) (lf 8265123224305089069100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 101166881873968) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 8560036929110215540756) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 13422878792) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318457409680) (lf 102261426962486) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 6493974564656153624584) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227907) (lf 7674737329858134196246) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 105563317338136) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956063) (lf 1116994970223034426) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305051) (lf 5903624713299868942348) (lf 15101305051) (lf 15101305051)) (node (lf 3457325) (lf 1044936279357980704) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 1008889885857857560) (lf 2214846487) (lf 2214846487)) (node (lf 1144019321196232862) (lf 119859653066816) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105785658228184424664121374) (lf 7231799293808627335180) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1155211) (lf 3457393) (lf 7305766433879904206896) (lf 1155211)) (node (lf 1351717) (lf 864785690750533676) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 17046683750) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040681643) (lf 8781559983183671934988) (lf 16040681643) (lf 16040681643))) (node (node (lf 14026940557) (lf 425995) (lf 14026940557) (lf 14026940557)) (node (lf 846773498580123812) (lf 102260353220660) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12249124497688531337228) (lf 5682227753418909384712) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905775456441) (lf 8560226080294565445652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715094462613) (lf 1106022) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578662) (lf 1144026463994478646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 7231871349203642138632) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 7453232287984164061210) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 828755801064947750) (lf 7158066364012550996100)) (node (lf 12819095703) (lf 85767678754844) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 918844281992085576) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843297) (lf 8559982881516640485388) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3416479) (lf 891820490707484740) (lf 112711552835717)) (node (lf 2617548809) (lf 7527136367765052981292) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874309) (lf 9372063005305799114848) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 6272586620770541846548) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013707411) (lf 123151745204235) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 13690830900) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 6124985639985762959368) (lf 1695823) (lf 1695823)) (node (lf 2089087) (lf 6125057705276382412822) (lf 2089087) (lf 2089087))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044039) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124557991190806554) (lf 1117015860944044086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120967241) (lf 855785093397463048) (lf 8120967241) (lf 8120967241)) (node (lf 3293463) (lf 1044936278955327514) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 1044936279760633894) (lf 10000375941)) (node (lf 87046201075363972785569808) (lf 8043618171436002656284) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5570617411) (lf 9150593976835685220424) (lf 5570617411) (lf 5570617411)) (node (lf 9445746397716005126304) (lf 8560036924712169029644) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 647215) (lf 774702701744422923) (lf 1044949475108126800) (lf 647215)) (node (lf 10994466657705893576714) (lf 9150503889449974857772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 936833392740794394) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657384043480219696) (lf 6272631656766815633428) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 702645114753925252) (lf 12886007872) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362477615) (lf 139646433148980) (lf 4362477615) (lf 4362477615)) (node (lf 14966972619) (lf 7674521149379438624776) (lf 14966972619) (lf 14966972619)) (node (lf 1153061708849987774) (lf 8781442895090918227990) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8043618172539877081226) (lf 837753097467379736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 112162668904506) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350219) (lf 8560172030501967134728) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 7674593220167616217120) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3244383) (lf 8781695105466144456742) (lf 1122313)) (node (lf 123708011454609) (lf 139648446742556) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495683) (lf 9150593979034708475980) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 909828289194442764) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842271574581133446) (lf 864785690750451723) (lf 7674755369545411149892) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 936845487771353136) (lf 14698520779) (lf 14698520779)) (node (lf 2023543) (lf 7674638249566820237332) (lf 2023543) (lf 2023543))) (node (node (lf 83573018345606) (lf 981894679258415176) (lf 83573018345606) (lf 83573018345606)) (node (lf 1466419) (lf 918839882200645686) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 8191075019440519381000) (lf 114912724066449) (lf 114912724066449)) (node (lf 3449251) (lf 8560226081394077073430) (lf 3449251) (lf 3449251))) (node (node (lf 121506572230797) (lf 7527172385566955733016) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823216672815) (lf 1144016568390041658) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101304989) (lf 6493920523659648335884) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 7305793446681575456800) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 7674755349754201849888) (lf 90117)) (node (lf 121506840682637) (lf 9371846792941266337816) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691405471) (lf 8043681241621995257920) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701915) (lf 7453151215494289850380) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 110511187435657) (lf 3490145) (lf 7453340383171314171946) (lf 110511187435657)) (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 835670) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032807) (lf 7453340366678639755276) (lf 8121032807) (lf 8121032807))) (node (node (lf 5435957261) (lf 94563771711499) (lf 8191291226307494019142) (lf 5435957261)) (node (lf 11068532857727317475340) (lf 109955995058228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 936853183950094398) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 999900282278887444) (lf 8523800679) (lf 8523800679))) (node (node (lf 13745439023113) (lf 981896874993221643) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 105559961894966) (lf 3959840803) (lf 3959840803)) (node (lf 941365585509941392) (lf 828752500516749320) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211529) (lf 828750302701420570) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597573) (lf 3440961) (lf 882806693040783396) (lf 1597573)) (node (lf 6375596059) (lf 774704901438930972) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 981890277923536960) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195679) (lf 5903651734897633214476) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 42333143932933) (lf 3252619) (lf 7674737344151785357360) (lf 42333143932933)) (node (lf 11611185285) (lf 981879282806997036) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 1117015860944044118) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973564586) (lf 8781695091172493295628) (lf 15973564586) (lf 15973564586))) (node (node (lf 14027071633) (lf 139646432870411) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 900825483422728244) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708339384) (lf 828747003898052630) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 101715631349909) (lf 17046757502) (lf 101715631349909) (lf 101715631349909)) (node (lf 16644571321) (lf 16643981366) (lf 16644571321) (lf 16644571321)) (node (lf 7986667591) (lf 6494019600652427411464) (lf 7986667591) (lf 7986667591)) (node (lf 3457297) (lf 7453250302382673575962) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 7453277330577507614758) (lf 4630585349)) (node (lf 53328528793625) (lf 837755296490635292) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 13422608456) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457250336) (lf 7010483400919983849484) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 1071964475802632260) (lf 7527046286980976582794)) (node (lf 3288637449) (lf 9150449846254446313516) (lf 3288637449) (lf 3288637449)) (node (lf 7047094345) (lf 666609718919331852) (lf 7047094345) (lf 7047094345)) (node (lf 7449976913) (lf 7674539170375017906196) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013756563) (lf 139646432886795) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 1144026463994478644) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 7305577260705321746440) (lf 5302214727) (lf 5302214727)) (node (lf 14093884496544365527102) (lf 7231871356900223533078) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102814874558611) (lf 702645108377616408) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 7527136375461634375738) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248956272664) (lf 1044936277747367944) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3277083) (lf 7674755346455666966554) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 8781505954281794551846) (lf 13221798021)) (node (lf 123705863954585) (lf 864776897207730204) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 119860458373196) (lf 13624729795) (lf 13624729795)) (node (lf 1900740) (lf 8191120057635816423436) (lf 1900740) (lf 1900740))) (node (node (lf 1433745) (lf 83571944112152) (lf 7305793463174249873470) (lf 1433745)) (node (lf 102815948431523) (lf 11543560236) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044945627757707400) (lf 936838890701586468) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007715) (lf 8191093040436098662420) (lf 1007715) (lf 1007715))) (node (node (lf 85772108734596) (lf 981890277923356683) (lf 85772108734596) (lf 85772108734596)) (node (lf 532529) (lf 1144037459110920244) (lf 532529) (lf 532529)) (node (lf 1712209) (lf 7231817306008113594376) (lf 1712209) (lf 1712209)) (node (lf 17249067201) (lf 1044936278686892054) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143888187405) (lf 83568655515672) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 119859250413626) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 7674755336560062316552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 7674638256163890004000) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 8781695102167609573408) (lf 548871)) (node (lf 8117288054694580748428) (lf 9371864807339775852568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200551866543) (lf 9371846814931498893376) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701855) (lf 8781316788803793485836) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 900803497552822404) (lf 3457383) (lf 891813893100847152) (lf 900803497552822404)) (node (lf 11208532131) (lf 918828887084269612) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 14630568026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 7453376395475658784780) (lf 7047274569) (lf 7047274569))) (node (node (lf 3288604689) (lf 1116987273641295883) (lf 8781650087062056714310) (lf 3288604689)) (node (lf 103915460059301) (lf 119852807667764) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710733) (lf 936859781019861066) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986667575) (lf 7453367392674450538516) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910025) (lf 1106006) (lf 1677910025) (lf 1677910025)) (node (lf 102266595197074) (lf 981894675969933366) (lf 102266595197074) (lf 102266595197074)) (node (lf 1728595) (lf 7674584199774221926408) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 7453205266386399789082) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1044936279626416164) (lf 1597575)) (node (lf 10805829787) (lf 8043555121041219354652) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 981890278728876096) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612319) (lf 828747003226963980) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 8560226095687728234544) (lf 81000834017446539126980612)) (node (lf 6912663591) (lf 1144008871808253996) (lf 6912663591) (lf 6912663591)) (node (lf 5436416071) (lf 1008926170144309338) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 828744804740546580) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 109960223064118) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1116998268757737524) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 7453115184498247565320) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007675) (lf 6125039690877872898070) (lf 1007675) (lf 1007675))) (node (node (lf 828750302635278484) (lf 123151745466379) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 6845808694) (lf 1531963) (lf 1531963)) (node (lf 103367511432038389123694614) (lf 7231916385199915925512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227925) (lf 7453277323980437848090) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 8781442903887011250214) (lf 2483200005)) (node (lf 53330676293661) (lf 85767678771228) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 1008916274136924232) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 8560027917512914272268) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253969) (lf 3473791) (lf 1044943977549987910) (lf 253969)) (node (lf 1333122667527847972) (lf 8043681230626878980140) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912455614661) (lf 1071933684980760588) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449747505) (lf 828750302298767380) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004465171) (lf 102260353220619) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 835636) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 5903633718300100444168) (lf 7449731143) (lf 7449731143)) (node (lf 141304358756543) (lf 8560036930209727168534) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120407194820755) (lf 9371648634557661675544) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 8265006138411358617658) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794139) (lf 7674701293364533772296) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 8781650062872800903194) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3391835) (lf 8191246172719034187814) (lf 188423)) (node (lf 123705863938201) (lf 8043699236229295472668) (lf 123705863938201) (lf 123705863938201)) (node (lf 42336097181763) (lf 139651667968076) (lf 42336097181763) (lf 42336097181763)) (node (lf 15570862244) (lf 7305703363693911605260) (lf 15570862244) (lf 15570862244))) (node (node (lf 1695883) (lf 1143997877296545816) (lf 8560181067388035842110) (lf 1695883)) (node (lf 11745452195) (lf 94564845797420) (lf 11745452195) (lf 11745452195)) (node (lf 50033081294923) (lf 936839990213214246) (lf 50033081294923) (lf 50033081294923)) (node (lf 111830139851395718072385586) (lf 7305658332095684329492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47832447049751) (lf 1144019866924613643) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766673) (lf 102260353220662) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223433) (lf 8191047997842755108872) (lf 6510223433) (lf 6510223433)) (node (lf 1157564758855778496) (lf 7305793441184017317910) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88521223397517) (lf 102264782405656) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 139650460008506) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253801626) (lf 8781695088973470040072) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 891813892027105312) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 7674593222366639472676) (lf 286739)) (node (lf 8117414157133615890572) (lf 10201382936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1144019871287689374) (lf 9150503900445091135552) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825364451359) (lf 6493929530858903093260) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 221195) (lf 3375473) (lf 1044936280431722544) (lf 221195)) (node (lf 12013854883) (lf 94564845518892) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 136354475212896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032777) (lf 8781541968785162420236) (lf 8121032777) (lf 8121032777))) (node (node (lf 9731940489) (lf 105557411659787) (lf 8781695128555888640080) (lf 9731940489)) (node (lf 97318390243469) (lf 900822184887795764) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386436) (lf 1071978764957499486) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1693419988264583272) (lf 8560181044298291658772) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214797321) (lf 14630469643) (lf 2214797321) (lf 2214797321)) (node (lf 1387172460461588500) (lf 1008918473160097846) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107586627) (lf 6494001586253917896712) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 8560027925209495666714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8560181053094384680996) (lf 1335443)) (node (lf 10671579287) (lf 864776894657495068) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 1144019866924924992) (lf 141300197744817) (lf 141300197744817)) (node (lf 9371954918371161129118) (lf 7453178237092054122508) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 112711552868493) (lf 3219847) (lf 936853188446388286) (lf 112711552868493)) (node (lf 11678310534) (lf 9150422824656682041388) (lf 11678310534) (lf 11678310534)) (node (lf 4899528713) (lf 9372063002007264231514) (lf 4899528713) (lf 4899528713)) (node (lf 8523735119) (lf 8559964871516177481748) (lf 8523735119) (lf 8523735119))) (node (node (lf 82814444134824463330082835) (lf 5771804683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 109958008471604) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989769868) (lf 5682263782215928414216) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105533) (lf 7674566193072293806102) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 139646433148939) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 119853613269046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120885321) (lf 8191147077034557440008) (lf 8120885321) (lf 8120885321)) (node (lf 3211543) (lf 891813891624452122) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 909828290939273254) (lf 10000343173)) (node (lf 87046201075363972919820312) (lf 1144000075715231772) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4765294659) (lf 9150566955237920948296) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 7305658327697637818380) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 385035) (lf 94567060045835) (lf 1044946176573243466) (lf 385035)) (node (lf 1400875) (lf 918828887755554860) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 882787998591647766) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657385143260479536) (lf 7674566191972782178324) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10182836929063844724740) (lf 1144016568389681163) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737416622125) (lf 123151745466420) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 828744803935240200) (lf 14966989007) (lf 14966989007)) (node (lf 140203773386943) (lf 7305703369191469744150) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043492070650799079562) (lf 10200973336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 109963645616186) (lf 12953559227) (lf 12953559227)) (node (lf 12765696389844702937114) (lf 7453367386077380771848) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244321) (lf 6494001599448057430048) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3539291) (lf 8781587019075087368230) (lf 1237127)) (node (lf 106113677861009) (lf 123155772080156) (lf 106113677861009) (lf 106113677861009)) (node (lf 1459208065340948484) (lf 981896875798642764) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 61029808365639) (lf 8560081960708442816524) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433759) (lf 94561624227851) (lf 7674737355146901635140) (lf 1433759)) (node (lf 1417261) (lf 981879283612598316) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 101166881923120) (lf 13893214411) (lf 13893214411)) (node (lf 16510501042) (lf 6494019607249497178132) (lf 16510501042) (lf 16510501042))) (node (node (lf 84023517546408279781031942) (lf 109960223178824) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864788446912544912) (lf 1116994970222805046) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 828750301493461000) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260675) (lf 8191246163922941165590) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 8265006119719660945432) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576148527) (lf 1144016568389910586) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 6051198665889813790732) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 7305766425083811184672) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3309887) (lf 7674638258362913259556) (lf 1106053)) (node (lf 4228128799) (lf 83569729519640) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 7305586270103599759372) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1269899) (lf 3482023) (lf 7453340386469849055280) (lf 1269899)) (node (lf 29140078338083) (lf 900814488306368556) (lf 29140078338083) (lf 29140078338083)) (node (lf 109964519030918) (lf 139654620758136) (lf 109964519030918) (lf 109964519030918)) (node (lf 1949898) (lf 8191291194421656813580) (lf 1949898) (lf 1949898))) (node (node (lf 10805715081) (lf 119852807651339) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 981886979388424244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 5903588682303826657288) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956185273) (lf 8781587009179482718228) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88520954929289) (lf 835595) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503578646) (lf 704566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119860928987282) (lf 7305658325498614562824) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244303) (lf 7674593216869081333786) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3227975) (lf 828759099599880230) (lf 1089541)) (node (lf 14966579351) (lf 981870486713958428) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 9150503904843137646664) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510338129) (lf 8781343810401557757964) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552966797) (lf 3441021) (lf 909834889216999492) (lf 112711552966797)) (node (lf 7046750245) (lf 105564659515436) (lf 7046750245) (lf 7046750245)) (node (lf 44535120437257) (lf 792708309060026376) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718415) (lf 828747003763834900) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 9060532278) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 981896874993221684) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 6493920521460625080328) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 6272631657866327261206) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 1144037459110920246) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510157849) (lf 882806691161735176) (lf 6510157849) (lf 6510157849)) (node (lf 3326231) (lf 7674701303260138422298) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 1071957877524906022) (lf 11074117765)) (node (lf 88521357631641) (lf 9371783744745506291740) (lf 88521357631641) (lf 88521357631641)) (node (lf 6644359235) (lf 9371954905720602493000) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564843680) (lf 8781397853597086302220) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 81605370723245044590002182) (lf 83571943850008) (lf 1071971072872398928) (lf 81605370723245044590002182)) (node (lf 10994520702001000833034) (lf 9371864818334892130348) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128106595131529) (lf 936833393143447578) (lf 128106595131529) (lf 128106595131529)) (node (lf 958563) (lf 6493992585651732906004) (lf 958563) (lf 958563))) (node (node (lf 702645114753925252) (lf 12885426187) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362477613) (lf 1008926169741606964) (lf 4362477613) (lf 4362477613)) (node (lf 16040714443) (lf 8191029983444245594120) (lf 16040714443) (lf 16040714443)) (node (lf 1153061708313116862) (lf 855785094336987158) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1286173) (lf 864774695634255896) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 8043699252721969889338) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350171) (lf 7453376393276635529224) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 8560036935707285307424) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677860873) (lf 3277151) (lf 828759099868315690) (lf 1677860873)) (node (lf 7084274890716363292816) (lf 1008892084881113116) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13758931139) (lf 1144026463994691660) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 936849886958714892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 918828887084204043) (lf 8191291225207982391364) (lf 1187857)) (node (lf 26941055082509) (lf 1144008871808647212) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 999895882152001584) (lf 13893198019) (lf 13893198019)) (node (lf 8523817079) (lf 8560081965106489327636) (lf 8523817079) (lf 8523817079))) (node (node (lf 86871620378758) (lf 1008916276754251848) (lf 86871620378758) (lf 86871620378758)) (node (lf 3691421747) (lf 12885426230) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 8560009900915381501960) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 8781695096670051434518) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 109961363914776) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 9372062984415078187066) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 828743704692031500) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 7674728328156437577760) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 8560226086891635212320) (lf 155653)) (node (lf 103914386137229) (lf 112160387203096) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117051) (lf 8265042170506912530496) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701911) (lf 7674512144379207122956) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 684626317392527492) (lf 3514795) (lf 8191210146121038413866) (lf 684626317392527492)) (node (lf 2617548835) (lf 1008892085283848220) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 16643981398) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 7674701295563557027852) (lf 7047274569) (lf 7047274569))) (node (node (lf 2214731785) (lf 981879282806915083) (lf 8560226107782356140102) (lf 2214731785)) (node (lf 11068532859376786243596) (lf 112155286749236) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921925) (lf 936857581996605510) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 1044936278552674324) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 1008918475777507404) (lf 1677910037) (lf 1677910037)) (node (lf 3959840787) (lf 1116998268757737526) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229322190992) (lf 7231862342004387381256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 7010483408616565243930) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3473729) (lf 891813892295540772) (lf 1138823)) (node (lf 4228112407) (lf 7084324429206577840156) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 1008911876090413120) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862863) (lf 6051225687487578062860) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 42334217805837) (lf 3375481) (lf 8191246178216592326704) (lf 42334217805837)) (node (lf 94569074278532) (lf 1008900880973873196) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 1144037459110920278) (lf 4899528773) (lf 4899528773)) (node (lf 893005) (lf 5903633724897170210836) (lf 893005) (lf 893005))) (node (node (lf 14027202705) (lf 102258474139659) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 12885426228) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 828739306377019400) (lf 121509793849485) (lf 121509793849485)) (node (lf 140754200363192) (lf 7010456384819777716246) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 101715094446217) (lf 17046683659) (lf 101715094446217) (lf 101715094446217)) (node (lf 16644513944) (lf 17046683702) (lf 16644513944) (lf 16644513944)) (node (lf 5839052823) (lf 7305676339897124077576) (lf 5839052823) (lf 5839052823)) (node (lf 3424531) (lf 7674611231267590848538) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 7674638259462424887334) (lf 1409392645)) (node (lf 35736342732825) (lf 864776894657511452) (lf 35736342732825) (lf 35736342732825)) (node (lf 7121298999747529801888) (lf 136352864600136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025212113) (lf 7231844329804901122060) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 909835988728627270) (lf 7527046286980775231620)) (node (lf 7046832165) (lf 9371810775139363586092) (lf 7046832165) (lf 7046832165)) (node (lf 5436416009) (lf 936825696159399948) (lf 5436416009) (lf 5436416009)) (node (lf 7449976881) (lf 8559982885914686996500) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161240211) (lf 864793387331960843) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 704564) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 7674512142180183867400) (lf 6375989323) (lf 6375989323)) (node (lf 141304358953199) (lf 7305658333195195957270) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 120407060603027) (lf 85772107743256) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 105565599039546) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549304248285069336) (lf 1071957875511640072) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 3293467) (lf 8191291202118238208026) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 7305793449980110340134) (lf 7231862348606289805445)) (node (lf 123708011454623) (lf 9371810766343270563868) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 123158993305676) (lf 14161600707) (lf 14161600707)) (node (lf 1900708) (lf 8560054939110678544396) (lf 1900708) (lf 1900708))) (node (node (lf 1695889) (lf 1008889888475185176) (lf 7674728344649111994430) (lf 1695889)) (node (lf 11611234467) (lf 136350985551916) (lf 11611234467) (lf 11611234467)) (node (lf 1044949476249747592) (lf 792724802137096230) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007667) (lf 6494001592850987663380) (lf 1007667) (lf 1007667))) (node (node (lf 1237015) (lf 1008911878707740736) (lf 1237015) (lf 1237015)) (node (lf 401425) (lf 900822184887795766) (lf 401425) (lf 401425)) (node (lf 6510223439) (lf 7305604282303086018568) (lf 6510223439) (lf 6510223439)) (node (lf 17249018081) (lf 1071957876451164182) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305635340) (lf 1008889885857595416) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244527) (lf 123157785346106) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410684874907) (lf 8191291192222633558024) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 8560081971703559094304) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 6494001601647080685604) (lf 155659)) (node (lf 8117414157133615939732) (lf 10201251864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200551866527) (lf 112163071557696) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938767) (lf 6051207673089068548108) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 900803498022609030) (lf 3285391) (lf 909828291610361904) (lf 900803498022609030)) (node (lf 11476967587) (lf 11543150636) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 136354072559706) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 7674737324360576057356) (lf 8121032777) (lf 8121032777))) (node (node (lf 5436088337) (lf 1144008871808172043) (lf 8781695123058330501190) (lf 5436088337)) (node (lf 95119232770189) (lf 136347495350324) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 999910175803162698) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 7674728321559367811092) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619751945) (lf 704523) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387172460461703204) (lf 1144024264971190326) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107619411) (lf 8560027915313891016712) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 7674566195271317061658) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1071957877390688292) (lf 1204363)) (node (lf 10805829783) (lf 774704904660156444) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144037465621479630) (lf 7010456379322219577356) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 95117487743109) (lf 3473785) (lf 8781695110963702595632) (lf 95117487743109)) (node (lf 88859811120685952352403462) (lf 7084387488397454164012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 9150593986731289870426) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735143) (lf 7305586274501646270484) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 1105974) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 918844280247222324) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 7674476113383164837896) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007725) (lf 828750302432985110) (lf 1007725) (lf 1007725))) (node (node (lf 828746454143238280) (lf 9060532310) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576115739) (lf 136347495612470) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510272585) (lf 7305703361494888349704) (lf 6510272585) (lf 6510272585)) (node (lf 3277077) (lf 7674638252865355120666) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 855785095410728998) (lf 4630683653)) (node (lf 53330676293657) (lf 981870486713974812) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 1144024264971305032) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490593) (lf 6272640659568023879692) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 385041) (lf 3506559) (lf 1071965575314260038) (lf 385041)) (node (lf 1333122666856742920) (lf 900814490319781932) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 128106595147973) (lf 1071933685383413772) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726417) (lf 7010483405318030360596) (lf 7315726417) (lf 7315726417))) (node (node (lf 29139004497941) (lf 981886979388424203) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 16643981364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 6051207670890045292552) (lf 7449862223) (lf 7449862223)) (node (lf 140204310388959) (lf 6494019608349008805910) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120409073901723) (lf 7084324427007554584600) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 864793389882146874) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909840411) (lf 8191210127429340741640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7305649331493499338784) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3440987) (lf 8560181054193896308774) (lf 319495)) (node (lf 106113677893777) (lf 918820092736274460) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953832472922519257092) (lf 1117004865827684428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029942616135) (lf 7453277316283856453644) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302663) (lf 10470088732) (lf 8781541996272953114686) (lf 1302663)) (node (lf 12550791339) (lf 1116987273641639980) (lf 12550791339) (lf 12550791339)) (node (lf 99739700883462732043010058) (lf 1044926381270302758) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 7674593213570546450452) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 918844280247222279) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864788446912544912) (lf 981886979388424246) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223377) (lf 6051252706886319079432) (lf 6510223377) (lf 6510223377)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638235) (lf 837753100420202520) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956087) (lf 981886979388653626) (lf 69823350956087) (lf 69823350956087)) (node (lf 990912328639266970) (lf 5534689831825006821388) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326251) (lf 909828290536620064) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548883) (lf 3162431) (lf 8560036937906308562980) (lf 548883)) (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751483038) (lf 9371864829330008408128) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105785658228184424664186958) (lf 828744804203675660) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 352267) (lf 3408241) (lf 1071957878195994672) (lf 352267)) (node (lf 12013887651) (lf 1116987273641361452) (lf 12013887651) (lf 12013887651)) (node (lf 113812943986883) (lf 139653010145376) (lf 113812943986883) (lf 113812943986883)) (node (lf 16712016073) (lf 8191264172823892541452) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805715085) (lf 112155286732811) (lf 8781695136252470034526) (lf 10805715085)) (node (lf 103915728511117) (lf 918836583665713204) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 5460866824533992112136) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303956300009) (lf 7674755343157132083220) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88520954929301) (lf 15033491552) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307680279) (lf 112157031759926) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107586579) (lf 828753600028393480) (lf 6107586579) (lf 6107586579)) (node (lf 3326221) (lf 828753601236353050) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3342661) (lf 8560226089090658467876) (lf 1597587)) (node (lf 12819095707) (lf 918820090991247388) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 9372062987713613070400) (lf 141300197744801) (lf 141300197744801)) (node (lf 1144037465621381278) (lf 7674539165976971395084) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 95118293049477) (lf 3375485) (lf 999903583229689918) (lf 95118293049477)) (node (lf 95668720124038) (lf 9371783753541599313964) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729259986953) (lf 1117015860944093280) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735087) (lf 6051225691885624573972) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 119852807667723) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 1117002666804314164) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 5903624711100845686792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1810621) (lf 8191075027137100775446) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 1144034160575987723) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 1117012562409111606) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5839069209) (lf 8560081958509419560968) (lf 5839069209) (lf 5839069209)) (node (lf 3227927) (lf 936849887898239002) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 936849888703545382) (lf 11074084997)) (node (lf 87046201075363972919820304) (lf 7084387479601361141788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 9371927884122838220872) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 7453232280287582666764) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 385031) (lf 9060401163) (lf 1071967774337515594) (lf 385031)) (node (lf 25841543503907) (lf 8043699245025388494892) (lf 25841543503907) (lf 25841543503907)) (node (lf 128106595147913) (lf 936831193717538838) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260282928) (lf 8560009907512451268628) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 86321931657363) (lf 900825487650652224) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477615) (lf 6845808692) (lf 4362477615) (lf 4362477615)) (node (lf 16040730831) (lf 7231799291609604079624) (lf 16040730831) (lf 16040730831)) (node (lf 1153061708850118878) (lf 7674638250666331865110) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8043618172539944263818) (lf 83568655499288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 12765696388194831515674) (lf 7674728314962298044424) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277089) (lf 828753601639006240) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3162463) (lf 8560289140584953397286) (lf 1368199)) (node (lf 123705863905425) (lf 10469818396) (lf 123705863905425) (lf 123705863905425)) (node (lf 1459208065542299652) (lf 9150566957436944203852) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 65428391780423) (lf 882806691430170636) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695903) (lf 837764092583575563) (lf 8191246189211708604484) (lf 1695903)) (node (lf 26941055131685) (lf 9150566939844758159404) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 882802292242808880) (lf 120410282221763) (lf 120410282221763)) (node (lf 991349) (lf 828759098391920660) (lf 991349) (lf 991349))) (node (node (lf 711652314142883974) (lf 981894675969933319) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105564995960976) (lf 1144016568389681206) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573321) (lf 7305631303900850290696) (lf 123709085573321) (lf 123709085573321)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 864774698184474648) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823216705591) (lf 9371927876426256826426) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 6124985642184786214924) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 7674701306558673305632) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 8560081973902582349860) (lf 1138821)) (node (lf 6375612447) (lf 1143997876692238360) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 12885737536) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658223678075989245982) (lf 7453160222693544607756) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1400971) (lf 3539313) (lf 8560145030894435418160) (lf 1400971)) (node (lf 3557138469) (lf 918828887084285996) (lf 3557138469) (lf 3557138469)) (node (lf 113263121064070) (lf 119853613269078) (lf 113263121064070) (lf 113263121064070)) (node (lf 1949866) (lf 8781587004781436207116) (lf 1949866) (lf 1949866))) (node (node (lf 11879456905) (lf 119856096297012) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580123788) (lf 102261426962484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301387) (lf 6051162634893771505672) (lf 121510062301387) (lf 121510062301387)) (node (lf 140754200477928) (lf 8560289130689348747284) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 101715631349911) (lf 16644104312) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512780695877238806) (lf 14630469686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839151175) (lf 7674593206973476683784) (lf 5839151175) (lf 5839151175)) (node (lf 3260687) (lf 6494019610548032061466) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3260743) (lf 7010555472807673069606) (lf 872488965)) (node (lf 14966841503) (lf 1008892084880834588) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 13422477384) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338081) (lf 6051252709085342334988) (lf 6510338081) (lf 6510338081))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 936856486981271620) (lf 6346382602072256233604)) (node (lf 3288653833) (lf 864785692227010604) (lf 3288653833) (lf 3288653833)) (node (lf 7047028805) (lf 792708309462679560) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 7010456383720266088468) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 136347495350279) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 1008918473160097844) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 828743704423596040) (lf 5436465223) (lf 5436465223)) (node (lf 14093884496544902529118) (lf 6493992586751244533782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87421711769747) (lf 1144037459715145824) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 139646433280054) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120967193) (lf 891813890416492552) (lf 8120967193) (lf 8120967193)) (node (lf 3162395) (lf 7674728324857902694426) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 7305766428382346068006) (lf 13221601413)) (node (lf 106113677910173) (lf 105563585773596) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 1117002666804559944) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214430625952) (lf 7010528436916257636364) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1187979) (lf 864774695634010123) (lf 1044957171689521246) (lf 1187979)) (node (lf 10994520702000933650442) (lf 11543429164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107132035209) (lf 936836691275677728) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 828752501322055700) (lf 1007735) (lf 1007735))) (node (node (lf 85772108734610) (lf 12886040640) (lf 85772108734610) (lf 85772108734610)) (node (lf 401453) (lf 119853613269044) (lf 401453) (lf 401453)) (node (lf 14966972615) (lf 8559964864919107715080) (lf 14966972615) (lf 14966972615)) (node (lf 1148553160883421374) (lf 891813891356016662) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888236565) (lf 900803493190090776) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 9150503897146556252218) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 7674737322161552801800) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 7305676353091263610912) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899151881) (lf 3318163) (lf 891813892698193962) (lf 4899151881)) (node (lf 8264866511433774596240) (lf 85768752775196) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13758963909) (lf 9372062994310682837068) (lf 13758963909) (lf 13758963909)) (node (lf 108203214755541699262988326) (lf 999900281742016524) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1140957193) (lf 11543830572) (lf 8560226106682844512324) (lf 1140957193)) (node (lf 11068262641749675245580) (lf 9372062976718496792620) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698537163) (lf 1044931878828441648) (lf 14698537163) (lf 14698537163)) (node (lf 8121147495) (lf 891813891221798932) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871553228934) (lf 109960223309896) (lf 86871553228934) (lf 86871553228934)) (node (lf 3959857203) (lf 105558888153142) (lf 3959857203) (lf 3959857203)) (node (lf 123709085524113) (lf 6125057697579801018376) (lf 123709085524113) (lf 123709085524113)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638229) (lf 900803494129762328) (lf 103914654638229) (lf 103914654638229)) (node (lf 96114251527134608856825886) (lf 7527172407557188288576) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008927827197264028) (lf 7010429357724455305228) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3473717) (lf 7453376406470775062560) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 8781587015776552484896) (lf 548869)) (node (lf 121506572181645) (lf 918817892639277080) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200686117039) (lf 900825485436059712) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001951) (lf 8191020978444014092300) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7379382255801213173892) (lf 3359079) (lf 855785096081817648) (lf 7379382255801213173892)) (node (lf 2885984291) (lf 94561624293420) (lf 2885984291) (lf 2885984291)) (node (lf 43435608825923) (lf 17046683734) (lf 43435608825923) (lf 43435608825923)) (node (lf 860263) (lf 8191210129628363997196) (lf 860263) (lf 860263))) (node (node (lf 3288473609) (lf 1008900883591462956) (lf 8781587036667273412678) (lf 3288473609)) (node (lf 97318390292645) (lf 442420) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 936857582399258694) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 7674701299961603538964) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768329) (lf 1117004865827602443) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 918844280247222326) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322158224) (lf 7305649318299359805448) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260681) (lf 7231844337501482516506) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3506497) (lf 936849888569327652) (lf 1204359)) (node (lf 6375596055) (lf 94568469331996) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 1116998268757917760) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862815) (lf 6125012663782550487052) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 8560181059691454447664) (lf 80999653353768227677749252)) (node (lf 3691307043) (lf 94564845535276) (lf 3691307043) (lf 3691307043)) (node (lf 57729259987013) (lf 139646433280086) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 6124994653782087483412) (lf 892973) (lf 892973))) (node (node (lf 7674638256168252833928) (lf 105562176487478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 981890277923356724) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 7231754255613330292744) (lf 121510062301381) (lf 121510062301381)) (node (lf 1040507) (lf 7305604289999667413014) (lf 1040507) (lf 1040507))) (node (node (lf 101715631349897) (lf 119852807929867) (lf 101715631349897) (lf 101715631349897)) (node (lf 136352328261784) (lf 119852807929910) (lf 136352328261784) (lf 136352328261784)) (node (lf 47834326425623) (lf 828759097586614280) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 8191120065332397817882) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 8191147093527231856678) (lf 2483134469)) (node (lf 53328528777241) (lf 918820090991263772) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545776) (lf 139651399532616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212065) (lf 7305631306099873546252) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 139275) (lf 3408255) (lf 936857586492899398) (lf 139275)) (node (lf 7046733833) (lf 7527172396562072010796) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874249) (lf 936825696562053132) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 6051252713483388846100) (lf 7449944145) (lf 7449944145))) (node (node (lf 7748434236364146507923) (lf 918836583665713163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 14630469684) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8191020976244990836744) (lf 7449731147) (lf 7449731147)) (node (lf 141304358887647) (lf 7674593214670058078230) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120409073885339) (lf 702645110525100056) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 864793388808405050) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449786056728) (lf 7231979435594699227144) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3326235) (lf 8560226083593100328986) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1105927) (lf 3342681) (lf 7674728331454972461094) (lf 1105927)) (node (lf 88521223381137) (lf 109961632350236) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161633475) (lf 13691043916) (lf 14161633475) (lf 14161633475)) (node (lf 15570862244) (lf 8781415867995595816972) (lf 15570862244) (lf 15570862244))) (node (node (lf 1302667) (lf 83571944243224) (lf 7674737351848366751806) (lf 1302667)) (node (lf 12550774955) (lf 139649520484396) (lf 12550774955) (lf 12550774955)) (node (lf 1044949476249731208) (lf 101166210785318) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 1008911876090232843) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362477585) (lf 918836583665713206) (lf 4362477585) (lf 4362477585)) (node (lf 5436448841) (lf 7453178234893030866952) (lf 5436448841) (lf 5436448841)) (node (lf 17249018049) (lf 7305766419586253045782) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279038238836817932) (lf 1143997876691976216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 12483084346) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253867210) (lf 8560226073697495678984) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 8781442900588476366880) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3473723) (lf 828753601907441700) (lf 286731)) (node (lf 8117414157133615939724) (lf 119856968712216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 864796144299262110) (lf 8043699256020504772672) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451415) (lf 6124994649384040972300) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1138699) (lf 3309935) (lf 936849889374634032) (lf 1138699)) (node (lf 12013838499) (lf 94563771777068) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 139652607492186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 991337) (lf 8191246158425383026700) (lf 991337) (lf 991337))) (node (node (lf 5436219409) (lf 3624304651) (lf 8781695125257353756746) (lf 5436219409)) (node (lf 103915460059277) (lf 139646432886836) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 999913474338046032) (lf 59928820162573) (lf 59928820162573)) (node (lf 17047683319) (lf 7674737328758622568468) (lf 17047683319) (lf 17047683319))) (node (node (lf 2214797333) (lf 1138774) (lf 2214797333) (lf 2214797333)) (node (lf 1387172460461703188) (lf 13690830902) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5839151171) (lf 8781388844198808289288) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 7305649328194964455450) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3195205) (lf 7305793448880598712356) (lf 1335435)) (node (lf 12819112095) (lf 9150359765465805717532) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744825) (lf 1008911876493148224) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 7231817308207136849932) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 95118293082253) (lf 3539321) (lf 882809992917844030) (lf 95118293082253)) (node (lf 95668720124038) (lf 102266124582956) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120453641) (lf 1117012562409209946) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 7674521155976508391444) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 442379) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 13422362676) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769924) (lf 8559919828922833928200) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 208915397509228) (lf 7010483406417541988374) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 828750302635278472) (lf 136348502523990) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638576050203) (lf 139646433148982) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967255) (lf 7453277314084833198088) (lf 8120967255) (lf 8120967255)) (node (lf 3326229) (lf 8191147086930162090010) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 882806693175001126) (lf 4630814725)) (node (lf 87045020344130017658339344) (lf 1008892084880850972) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602263833815416992) (lf 8265123239698251857992) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123709890896033) (lf 6494001588452941152268) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 647185) (lf 3539327) (lf 936859785516154954) (lf 647185)) (node (lf 1333122667527847944) (lf 9371846803936382615596) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 110514274869385) (lf 936830094205911060) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047094321) (lf 7231844334202947633172) (lf 7047094321) (lf 7047094321))) (node (node (lf 83417800140907063963435012) (lf 1008908580172857402) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 17046683700) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 6124994647185017716744) (lf 14027448523) (lf 14027448523)) (node (lf 140204310388927) (lf 828759098526138390) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073868947) (lf 94568200896536) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 9150449853951027707962) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12765696389844703002698) (lf 8560145008904202862600) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178785) (lf 7674584212968361459744) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3473755) (lf 8191291208715307974694) (lf 581639)) (node (lf 123705863938193) (lf 9150503880653881835548) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953832472922519257092) (lf 1144026463994560588) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029942616103) (lf 7674638245168773726220) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 10469212171) (lf 8191291221909447508030) (lf 1433735)) (node (lf 12550758563) (lf 1144008871808516140) (lf 12550758563) (lf 12550758563)) (node (lf 12175202411205714526218) (lf 936842189236469802) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 8191102047635353419796) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 13422362631) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105564995961004) (lf 1008908577555300406) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 6125039683181291503624) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 7674728322658879438870) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682651) (lf 9371783742546483036184) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823350956079) (lf 102261427191866) (lf 69823350956079) (lf 69823350956079)) (node (lf 999919527894007962) (lf 5682263784414951669772) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391789) (lf 999900283084193824) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548899) (lf 3244351) (lf 828759099465662500) (lf 548899)) (node (lf 2214846491) (lf 139648178307096) (lf 2214846491) (lf 2214846491)) (node (lf 1144019871287591070) (lf 12885606464) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 105784551419033653416149022) (lf 7010438364923710062604) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 614411) (lf 3441009) (lf 7231979457584931782704) (lf 614411)) (node (lf 801734203301724323) (lf 837764092583657516) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 927851487757353094) (lf 16643981414) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16644907208) (lf 8560199054298754662412) (lf 16644907208) (lf 16644907208))) (node (node (lf 11879456909) (lf 1105972) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 12482723892) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 5534653800828964536328) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303956299961) (lf 8560199058696801173524) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84122774184073) (lf 15033524320) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 1117004865827602486) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 7010510420318724866056) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7305658335394219212826) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3162439) (lf 8781695104366632828964) (lf 1597603)) (node (lf 14966579355) (lf 10469408796) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 112163608428616) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144036915530023070) (lf 8191048000041778364428) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 112710479093893) (lf 3391869) (lf 1071961177267748926) (lf 112710479093893)) (node (lf 3288653861) (lf 7379562415175108132908) (lf 3288653861) (lf 3288653861)) (node (lf 5436416069) (lf 1144037459110969440) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291535) (lf 6125012668180596998164) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 123154362794038) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 1144024264971190324) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989720716) (lf 6051198663690790535176) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17181671612) (lf 8560009908611962896406) (lf 17181671612) (lf 17181671612))) (node (node (lf 85231410240267290920763402) (lf 123154362843232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 123152148201526) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120885273) (lf 8781442887394336833544) (lf 8120885273) (lf 8120885273)) (node (lf 3277079) (lf 999900282681540634) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 999900283486847014) (lf 13221568645)) (node (lf 87046201075363972919787536) (lf 102265050841116) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 1008916274539659336) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564941984) (lf 8191102043237306908684) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 647199) (lf 702645113813434392) (lf 999913478834339920) (lf 647199)) (node (lf 90067113590792198824411146) (lf 918828888829296684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035269) (lf 936831194120192022) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385142991847472) (lf 6125057704176870785044) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 86321931657349) (lf 918839882200645643) (lf 86321931657349) (lf 86321931657349)) (node (lf 401455) (lf 136347495612468) (lf 401455) (lf 401455)) (node (lf 13893198023) (lf 7305586267904576503816) (lf 13893198023) (lf 13893198023)) (node (lf 1153061708850118846) (lf 8191147084731138834454) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8043618171440365453450) (lf 1008889885857579032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 9371846811632964010042) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350227) (lf 8191237149027105013768) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326241) (lf 7305658338692754096160) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3211615) (lf 8781650069469870669862) (lf 1630343)) (node (lf 123708011454617) (lf 136349911810076) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342723) (lf 1008918473562914892) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 891813890684928012) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 864785695515344940) (lf 8560181070686570725444) (lf 1695919)) (node (lf 26941055131661) (lf 1008900881376870444) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 891809491094913072) (lf 13758980291) (lf 13758980291)) (node (lf 958517) (lf 7305703368091958116372) (lf 958517) (lf 958517))) (node (node (lf 711652314142883974) (lf 981894675969933323) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105564995944592) (lf 900825483422728246) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556937) (lf 7674566185375712411656) (lf 123709085556937) (lf 123709085556937)) (node (lf 3350935) (lf 8191291199919214952470) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 9371810764144247308312) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705567) (lf 9371954898024021098554) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 8191210140623480274976) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 8781442902787499622436) (lf 1204357)) (node (lf 2080595991) (lf 1008889886260592664) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 136352327729216) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 7674521151578461880332) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1663115) (lf 3359091) (lf 7305793455477668479024) (lf 1663115)) (node (lf 29140078338053) (lf 11543167020) (lf 29140078338053) (lf 29140078338053)) (node (lf 113263053914246) (lf 1117012562409111638) (lf 113263053914246) (lf 113263053914246)) (node (lf 15973564586) (lf 8560289126291302236172) (lf 15973564586) (lf 15973564586))) (node (node (lf 14026940553) (lf 123154362794036) (lf 14026940553) (lf 14026940553)) (node (lf 846771849111306380) (lf 1116994970222805044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082829) (lf 6124949611188743929864) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315186360) (lf 8781695095570539806740) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715094462601) (lf 16643981323) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184537) (lf 15033172022) (lf 136902151184537) (lf 136902151184537)) (node (lf 6376054855) (lf 8191102041038283653128) (lf 6376054855) (lf 6376054855)) (node (lf 3293455) (lf 7010528444612839030810) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 7231916401692590342182) (lf 1409359877)) (node (lf 1318945) (lf 85768752496668) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 119860189937736) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 6125039685380314759180) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 999906881764573252) (lf 7526974222789667537028)) (node (lf 7046832167) (lf 8043645201829859950636) (lf 7046832167) (lf 7046832167)) (node (lf 4899512329) (lf 936823497538797576) (lf 4899512329) (lf 4899512329)) (node (lf 139654017433774) (lf 7231817312605183361044) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 12013723795) (lf 136347495350283) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 112157031759924) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 7010429355525432049672) (lf 6376005711) (lf 6376005711)) (node (lf 14093884496544902529086) (lf 6494001593950499291158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102815008792731) (lf 1144037459110920203) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399648923) (lf 1144050653250650166) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120770585) (lf 936849886690279432) (lf 8120770585) (lf 8120770585)) (node (lf 3195163) (lf 7674737332057157451802) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 8191210143922015158310) (lf 11074183301)) (node (lf 123705863954589) (lf 864776896133988380) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 1144024264971436104) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 7305676342096147333132) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187975) (lf 900803497418096664) (lf 1071978769453793374) (lf 1187975)) (node (lf 102816082665643) (lf 119858310889516) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044949476249747652) (lf 999887086058979360) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974931) (lf 7305649324896429572116) (lf 974931) (lf 974931))) (node (node (lf 83572884127876) (lf 105562176667712) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737416605713) (lf 1117012562409111604) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 5903651732698609958920) (lf 16040714439) (lf 16040714439)) (node (lf 17249067257) (lf 936849887629803542) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143888236557) (lf 918817891968008216) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044787617948) (lf 9371864826031473524794) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122610245066955) (lf 8191246156226359771144) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 828759099197227040) (lf 3408169) (lf 3408169)))) (node (node (node (lf 79791760533807327459983364) (lf 3342687) (lf 999900283755282474) (lf 79791760533807327459983364)) (node (lf 8265006124671624773776) (lf 8265123215508996046876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490495621) (lf 14630469718) (lf 13490495621) (lf 13490495621)) (node (lf 108203214782563847118569510) (lf 1044936278015803404) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 2214731789) (lf 11543085067) (lf 8781695121958818873412) (lf 2214731789)) (node (lf 11068532859376786292772) (lf 102258474139700) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698504387) (lf 1071953476190060592) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 909828289731313684) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 13690830859) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 981890277923356726) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322191048) (lf 6272631650169745866760) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682645) (lf 8043681219631762702360) (lf 121506840682645) (lf 121506840682645)) (node (lf 96114251527134608588390430) (lf 109964048269376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 7674737335355692335136) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p42063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4953c4af09191e863d080daa54b01a40c3816ea54704d40b052a181c203cc1b8529f8f0a215a936c18724d94a763cb80da914322e445086eaa537106c1ba4819911a20628f8c0db23e2095a94cc2f306d94a5e097821f012a0ebc1cb81b724fa4a563da87c0a3ef006406d91f70edd1fae43e87eaa52704d4948c073047605da418c8a310614a3e146831ca51b04d4918417980e605e2420c81d10814a2e2158374a51304d40af5223a446036a943c05b061a4a1614682a48f331e6406d515181b615bc8a88796a507045c1b6528180d203f4053807f24ff1e143c7527d825e05b216bc3af05ad49ee2c686010ba1493e03a924ea4f30cf420a526981e649a293bc09505ad49d616587e31159493637a924ca4e70d6c211527187ce107a937c8c7101b22e4406526d80d2041410c824f02da49ae3da87d2a4d303841ba525b822e496a933c12106e9499642d881d0f29126603b85510931498e02f815ea4c30cec1ba52298132045c1899228a4bf09dc32e525d9152208a92dc31306e1496619d82aea4af1c4c92ac72f114e22e445b52538ffa1f8e44d87e2a41f0384076920ea4a301cc09a8178a49f0cec8f1524d8df61c4a925c8c710d722e4435524986c6107a454c8ab11511e7e3cf80daa48f1bdc1be838ea3a3107c405d1d110151d0638286050e8149161be838ca3b30e041fa83b29187231446191d88f531ea44598782a487046c0cd8084a483155407c523f8ac218ca91ec2350831488608992208fb71bdc3ed523180e608e40ba47db86fa48c235bc06d0f3a1f6c06d86b7055948ee16c87e781b647dc3f347e591621f9291cc0f501ee106291bc2890cee0ab23ecc8a30fb148d63e9878591461e12919c06b01b6481c0b95231871a470c1d9522f918a202a916c6f7071a475c389519180a646423c6c8b30f1948ae3bf8740a453016c05e522791661f9a912c21703be036c05492238f2e22c43c552218132014405e47779082036c3bb87a0a43f1e6c06d521d88a6486e06d848d0f364866451883aa42f115c2d48492a42b04bc9025213845e1062908c05522c5483e0298084a41b027c905c54f01f1482690380daa40b481406d47b591461ed2903c7b511461e6a902c79d231a05b2901c05b05491ec645887b0a40305fc04251e981b647a43c051ff80ea0aba3e1c88d0f8547f641b87cea3f7087c0b651f980e202123dfc8b30f7d20de4588836a3ef22cc3cc51f58f9e09428f9c0db23e347a43e741d5813607528f7c13502e91ede3db888d0fb547b63d888b10f0147ae3e887dd91661ea23bac7750fb9076604d813d03b147a64588796a3cf03840718418a3cb01d41a391e385160aba045c07101152266369877b8ef622628f0c07708ba126a8efc023006e0a928a3c057228d449e39f877f91861dfc45ac8b50e5d202604d81d888271bec8934411882603cc208477d8efa20228e1d1c31015477614986f2a3b702c429b51d98df6471a8ebc8a70ff322e43fc477991521de4411841ea3ab03dc31a51c98e5e190c8e488b6a3a7461401c51d18efe207a8e7c7070e81473640f8803918a200a8e5c3632275472645c8880a38f1c9c3a047fb8ff610843bc8822a38b230c8e1c8c50fed47061c791878e5e461c3fd51bf86f60aac1cc486990d223143e451bd8e1a1d5a408c871110a20428ddc8c510d146e643488c5114946de138865ca36b22ac3fd51b386860bc22cac59508da006441688b10ed946c62f984f90a5d1626393873d0da2230c46288928aff15fc07285888e3f1d7c38f51af8e0e0fb41cc51ad803e00d424151ab851e0a341e751a9851a0c2c17851a78aba45ca8d2c4050795468e038811d01094536231914ca3431d94392519fa326379c2588ddca33b0f541e7519b81c203943175199a3021c8a40ac8b11029465e3b1919587b21cda8c9c4c30956378224bc077092d4646038811b0342021a000c007000a000429e84ab0b4a122c0b7918f907a463644687b6a31708ec0be518981d603c401c5187915622ea8c2c28f0de5460e03b8557092d4606386862ca2ff068c0ac449f80ee127a8bec11b045a066c13d517b8ac203e28bcc13b0b3545de2fb8532a2eb154c8b94eb19d6216947885173846218ba8b8c7670e4945be01a8160a2db046c116819b04f945ae08d8071034e021243ac8b110e945a60ca813502b5459e2fb8536a2cb037c076827ea2c701c426e8088a2c31c34390515f8c9645762a98586a2b703cc13f515980e20474044515780e2136c0445155824210f41ba51538ade20dc8a8c8b110a5453e19f86bea29b027c2ab85008ca319443278736a29719243228736a29308c413d827d0ed2191c39b5141813e117c8a046318aa201dc265849988ba1262316c63101ea18b289ec5512279451e038811f09b202228a2c2310c96154c319513f80e244fa8a1c071023e136404351418a36153c280513f8aa2134c24b513d89a6161a89dc72f083e22dc45c8820a27317ec89bc3dd0e6d44d62fd8736a267173c3978869118a22d2898c29105e144be17f912d8e5e1fc444d88bca25717dc39b51298aea15f407c51278e261cfc4529125918a230a891c14503a5448635383610db1447e395838107c60ec215ac29106820ad288ec7290c0216342e745138d4a144a88dc3610d4e0bfa88cc2ab0595445e2b3856b18f1) (ReplayFast.packedGroup 6 0x45ea9b7c6410add4db6229848aa6d704d40be530b847201cc985536982ee4d9e01a8496a6cb094405493638f1a1f429b0c56126a54d7e2ae849ea2f70d2c8bd535d8aba12729adc7ab0f1d4d663ee8150a6af11749aac55d092d4d4e3a99330a6a31ef40dc534f8f5605429a6c37d07614d2e28680a8a693038c070840ea2c7047c8b14e979d1619c474b53478aa2125a9a2c38d0ff2208420f53438c8209429a0c4cd092d4cfe0b7918d00314cf62a88580a39f04548e7533b862e1cda99cc119040e14ac05f442f885e1cda99bc7db029d49ae31e85a104a249ac0b753358b5205ca999c84323e94cc61a586bea65f46ac152532d834a47e2995c16f252a06e298fd31f081d4ca622e849ea64f00a415253258756103a991c45d092d4c8602a91f89ffb14f47fe531f86961d5298ec45309194c6e2a8849ea63303dc20753178abe03e298ac8530add4c4e02d8115062e080405e52e38ea60d2c20b52e1847205ea966c03302c14b0e08c852901814ae64148420a55f118437952ad8446210a954c34b0e92105a8b0c75f22c14a961cc929d90061fda3bfc77f0e794a0608d9237834248ae02991f8a41f483c0bb522589aa1e7290bc851113d476609a8176a39f19442c3516f804645ba52ac09114a9467e393922a8d6f0cd435b459581fe48922c9c5930b29464e2a192cc85af025416b518b82124ae2462c097258520ee2a6883a91830ccc95748bf80de48da45ec545242d22ee048928088271c9c20948b98d02467a45bc07725c522ce03b92e09163086495248ab8a7a4aa2451c09125591f6e39587da91371cac8ec489180be0a92447c727239d22362629192911301cc8c5407f80d201fa2e9c7290ba5173e39485ce836f024c0db40ab812202aa16cc09505b106e604981b88377024c0dd448f80de123a246c06f0919029e04880a689df025c277448b80de122a249c06f092512460378490855b01b4156417380d605ca0b7c06b02dd05c6035817082db01ac0b644ed812e13b2054c0910151144e2b4851287231bdc1c8438f8dee0e3a1c9c6f707250e3637b838c85bb025416e44f1812e13c2389c6f50e251cf6393873c87631cac1d845d58e5217522e8c7290ba10ee639583b8876f1cac1db43b58e560ed21d9c72b07651cfe393873e8e871c9c3a142db812a0b6a042c073010904ce4558132910b22ac44448079156201a3f0c8ab0fc11e9645c87a4909b22e442647ef91721fba3b8c8a30ee1218e45188628f57228c3d5484391624a723b6c8b10ed920ae4588842905320ac41448139056204a400c82b10011fd641587f4910722144414871910a21c2428c88510a11f3644287cc8223226c088488b9136222a427c89b109d1bae46286ea910f2314443481d903a224243fc81d10fd219e40e886690b7207442d4835903a20d243ec87d111d21ee446887a90cb223443247d5911a1f523b7c8b30edd20be459882e8e5f2304397489f917e1cba3d2c8b70e5d1e8e45e872e8ee722ec39746eb913e1baa099c7a5026504463d1811080331dcc00c47718ee200623b7c76f00311db63b68018a6230ebc110832f07f547ee097806b23f54c1610b9304a61f044c02891f8a4b301d492c52458dee491293dc72924f51d063938740a48701c492151b3813a46ca8d4c09d235144f608f913ca2bf048c8af4501813e1402062c0990189030604c80c085e302741785131813a44c20bec07302f9021e0388086811b01c404640bf813202fa05ec0990179030e04c80c282ef01cc0bb408980e20222891c09b2245074e04d81d283a3026c0e841d78136075a24dc0770935127603b849ca51b0664946518388c6460a8acc05522b1484608f9210856b01d415a530d8ec21cda985c34b24814c26039805124854c1e0c9825082eb01cc116819d02e949460bf9250a3df08b4039819523dd4c16049812d03ba06da1a6c6bd06994c0e3fe87f191361fc2980c22d02f701cc0bd420b8ed244aa104c20b0e6a082296cc073045a066c96c52ff8ed20f6489552fd8d2a4bee23e8662a40301440898071240149f6110806d072e49f28bac64b22e94be602c8158a5ef07ec02c8162a5eb08c431b52f3846218d2978c3d50799206e43e881a889b1cc439a8446888b113439984449093207442451a380aa468a042c05301091ef645887bc855f01d401982aea5df045c1ba52ed813608dc96f51e380ea478a975c34923fd4ba611680f8a5cf038407286368fcf1f9c16e514380ae450a3cec07100aa022206dc79d01b54b9602a916aa52f01b494b52e389aa0222970c1250aa203e296fc12525bb154c07c5223806600a40be4a55a44602aa521ca4307da295296dc19b00e64b660bb801f248502160cb8084a5af0cfc1ba47ad911a1eb296ac33d08314b4e20e824ea5a3025491952cf906e1e02966c069012e1ddc95352cb913a20ac4148422a5931efc41c52c78a06160a962d26b04ad4b0e22b84f0a583049495e52bf907221164598844a57b027419c80f8a40f048413e483b8e7618723cdc0db240e05ba3cbc0db0f2e1e6c45888a30f0220ec03f800709154aee03a833b01f14ae625d856ea56f48d412b52af8442024c95752b581ca4ace07b8370a563158431b52af825e0e5c91942b180ea0ac2159c07505654ab601e80aaa55703941ba52a78a7601a422b92a6a553)) (q (ReplayFast.packedGroup 6 0x178c8a6553d865a0ab2a9dc14102f954e60898088a87307cca1c553787ba083c9ee8137101154d603980712a6709dc0d448ed91da053448b553180ea21a68ff802f01f1079643481e4aa5f1da48ca531b89c64c6c273552d80a6022aa95c22f28c946a635091a90d3554a627c8534aa4f1994331806328515496170869caa471cc42798532a42f485c289552187ba02ec18e551f88f211fc01c551d87da1082a8dc05d01895466223834f0da5545e37b9186aa2b365482784a920a1544e7a7903b072e421aa88c5ff0c8542068408e7f05ee424a351c0eb01d2027c04e870d0d45543e1f08756aa1b159c368550baa16387c2828e18aa17141c2848f6ea3ef115c8fb550987161bcaa83c277035554162bb865caa07449439f46a38d7e1a8aa80c62f0eb553fe7658ebb03be37eaa74c5f129d153f604c809d063953ee1bd838ea9c70f6c04c809b29c553c614e837b29e20e32a7ccec703be37caa7bc6f507ea104a8c3d187248953d645387f9248953ce92294f1900222bca7254ef8e024952a76c8a929c953ae38094e6a9d3027c04d86210bd5539e39592558dea4954a72c68f0e25538e2fc8271041d53863408664a9bf09a41d254dd803a00bc15254db8132027418f54d99106190aa6bc7a30ef61b4244cc8990f45535618e94c181d203741ba4ecd8f461dec36a4ebd8e561e92721cebd29823b340f08e42a9a720344024ebd9d7a3e12a68c6a5113d530e40094c2a99f1df445754cd813e0274350527f807a01fc93f88a2a99709a422454c983c6077471a54c78ef61e8aa62c735089d530e45787129d7b3af40f18e2ca98307740ef8dfca97f017406054bd852a1bcaa16d42d07ba02faa5dc635297303842c254b7a57e13c2a5ac1250b0952ce22e9340a963151c22b8677092552be33b8490a95b04bc3cd54ab812e151442154a985924162a53c3330452487aa52c1010216346aa51c63d0c823792a50c18b02e1527e31d861aa93b045c18480c0a93708d41e281d0a9331c0c39f54978242525611780f8a9270484a48c23101f1523e2af849ca91b0ce41b8548b8aa2160aa44c339060e521e14682f0a90b08bc19e8431081d520e08d9320a90339fc0228f049187230c452547fa8ca03e404d83cea8fb141c2828dfea8f70d8489d54798da651de3bd88aca7b34f642455475831637b2a39d24b0ba151c61d08720a8df00f4a36c507015151ae2e684eca8d3087c09781b6a8cf01340a85465813a0d0c07c5463897e1ea63d4807ea8c304ac0978dee8f531ea40a8545f8c8e080c13f545d828620223cdc06b0f354a5610f81b7252a05baa2dc28705f249daa2cc7610ea9515e1b583d901660c72a2ac325050e0bd416c54538a9619b4246545181ee03948ff80210111513e119944d827a05f2904c219241205c2a25c235078a0d0c2075449878a46ca1bbc11701810dbe1bb80e306dd511e8da8822a88b17ec05d8212a5ab113c11c92d4a87f50fc22754438d5a1a1c36954418ad21622a1fd3730cb950f6356905aa8771d9c39b5439826e07420aec163003e0572a1bc3e1089150d61a18416a3530d148d454338ac21afaa18c1190b0950be3d1877b0db150b608c80c0a8570174291942988be120aa13c37b10020e32a12c3e70769508e3528772a7e71a949f9541f8be61bec27c85e7283e1a6aa10c7690ca5507e35585ff0e7950761bd83ed0735506e332866300c61184241541985ce4672a0bc271089150062f99400a82b17d40e385e8a827180c2e954118dd20edaa07c3430829503641788548a2b15a43528514a817024404a835d060150261ea8736a80f4974210540584de097c07c540386c20c02a00c4f90bcd4ffe173869ca7fb22d41be922f076d4fee1e98736a7f30b9c1e453f7909e21ba9fac37d076d4fce04b80910ad214529f8c0930122092c0f243b987020fd41dc523d86860f1491e53ef812e151c42153ed8132045407c53eb803e0a929f4c5f30bd94d8e1279363014d4f9e02e80bea7cb01ac2d488bd231e05ca9f1c7b10f154f860f180a6a7bf0404284804901554f762fc8212a7b7010c254848d27b34b3c03f509f896612fc84f53d78be217dc0e9801f017d4f5602880bea7a708cc09e81d0a7a31784891465b8cb61cc432a53cf814e4d8c12853cd823a455e02b9156a79708941cb816ca79304dc11581e903a14f1e08180490a1a02aa9e2c1d103aa05142f353c381ee160a9e0c05902bd4efe0928370a77b172c31753bb8aa618d29dcc035093d4ede1008736a76b03cc0bb53b38eca1cda9d8c4650de51f9e04a832f075e1f9a9d7c33d08564e929d6d2af09054eae10193ab0877110c21d8736a7570804328837506ee03dc05d8584a75316840b753a780a248a418980c10bf608341ed8376a74b04941ba53a38a7e210a9d0c073047203e29cfc64b05014b3602f92cd11214e7621b8736a73700f425d850d273301fc9cbd27f01514e568e6841ea7271aec3aa5391823a4cb2918c19f24624e3e00f91f8a3eb1ec48fa538d87ba0842996c05326594e2e0cf91a2a7130cfc1b65387867e0dc2974c07325d14e160928582a7070cf493353818662487a9bfc54110854df611e840ea6f70ebc19787bd0fca4dec00982dca6f70ebc11081b6a39f0c548e7537988564dde19e8374a6eb100c07c5373867a08f496f5371847a) (q (ReplayFast.packedGroup 6 0x37c46985829b5f37842528dd89adb12946d648d3a0de3ab46bc88d31ada19a26c8c4372749362615b8dac9adb009c00d8029112235b48a548d3a0de3ab46bc914b11a635c6013801b005222446b6c3dd02c123de03b807111ed234e46986649a2f1c3438e48f79b6a12c46d648d38a52146c281906f1d5a35e432586490c8a56a4076807700ea01cc038866111ee4fec469914b084a10dca1c8da91b5a364c6b88d511b5e348c6b085a50a8603fc46048d388360d3c46983d90641234e68b8071294a03bc03b807300ce00a417888d31b663644a568d871a9a35b46c482191b9a150c8f954ad80ea01cc038804701561e443ea82b71ade353c6e6c1890432095a6c8c07500e20c9c1928d909b6701c403a8d1d056e347a68bc0ef00e200a417982f11b9a347417a8d2091ef3ab433085290a3641bc6bc864b01de01dc0398071004e006c9d2914b2b860f5c1ea815902fe52b447b8db31a2e0becae3cd870b4a353247bc36311ed5716a6194faa95b01dc03a807300e2019c6d68d931ae235446d78d230432169404b854301fe48246d483bd077635846d1832d2959570e756906f1af2146c8a580ef0052009c00d816107ba0bc43504d1780ee01cc0388d290b4a345a6e6c2f705f635fa6d9c95f06c224026bcc4a101e203bc06f807700e237046ef8dcd095612c42528de51bd2375c33095c11af21ccc3b493a512be160c6d9852906c20c8448055c18056006c6cfc527090535e60388dcd00ea367c07680df0cae068c47185bf135e35e413d81fd0e6d56e607780df06e134b66f185091a5941bead489949e27229c3fc94fa9e230e5c87349ad80ee01d44d690689dbf131426491049d5b56e403b80711a863ab478784c71e2641bc03a8eeb0cc20ae476f4ead80e201dcadc8d431e2201cc75695bd0c9606a40c588e0ab7b1284ab555b9896601c46a384a12b72239403880731a6256f469a95bf8312169447155bd8c9656ee2558d44ab7301c46a380731a6256a4adc8d35095616946a2864b135156e60388073047e06a2adbc83d2432463490f800d02dd56a631c95a8ab6b009c00d85fb02c15616ac28da08b2b024c2ca55a992aa56a2ad9c7f9072556c60f1935a9f1356c47c481e11c8d56c60f181dd1c6156be03b80731e62060c76855ad8df61cf2ad5c4f90d3548261cb8333241156a62dc85ad135d569e05d8536ab4b10b41404d5f88ae13b2699c21f2959346e3fc838c9a33346469a8d1503be34ca68ccd191a3607846af4d1983c6077468c535b81524d6c0a8471f8e1a1c7aad1c04300fe5686237882f0f0555c62448efca0df01dc83784af09763c22837c07700e2350c2518d4092e301d4039818b03263caa4aac9550ac601dc038906f12e14d161bd934492e325c4ab88954ab3f2084acec363084555c603b80712b3a2234ab8559dab3a15ac83555978b4a3ce29edc45327b525c64aa856300ee01c44b8906f8d2a1392823c07700ea01c46cd8f49a0220b0c820497192aa25c44d6c07700ea01c425584c51b3525567a4904720de566c3af871d135a03bc06f807700ea01c4acb86951b3a41a41ba84b3208a0d8c4aa49adab3a41ac2d689acab3b1a54ab8492786c6249aacdc0f101da18d2acacd37030a3532ac9c2bd03223b6aac1cd51030a34ea837cf49208e56543b3839f20de1c72852c07500e601c48528d4f03223a9a852c07500e2062c0c28d38a0df1a54472c8e520de26a42dd8972a0df16c42da897a91cb239446f85ad11c5417e4cc82ab1259411e07880ed2b253d26823807320be3ddc8378f489eaf20bc2364f499b9a01cc03a8f4901de0af49d28f56a0df01d4039905f1e92411caca839f11b616c4835c937055626da46dd58311b5417e8238dcd2b2a062c82f839f11c1417e03b90470b4a440c6e6807500ee41ac07782bd274a42926e6c07700e601c46ad85a51bbd35e603980711ab60e7c4718931031237342168d78a08f565482389ad00e626c407780ed00ea01c46cf8f490316238c1cf895f082e24c41f6905ea08f01ccaca807500e21c343af8759135a41bc6cf8f49275e062c82388e3073e56661b1895eab2f1a54ab55595ab2a01cc03b807521923d8482b85a5135b26b41558930ab2b03c407695950ebe18d2acac0f101da1c84ac9c70d0c6956460c48d529d973b2c0c3818d1d553b2e76581831e59563e15687b702e5442e013801b02bd442614083db04f9373603980711ab60e5c6e65077a21241d4835866d20ed4426ac791090cde442aac7c6710cee4452ac6c6ad0e79562e1f6888f2b13107cac3c829119d561615b8db4a88b0f74a2255838556239aac0cd6f057e35c2abfc0ef01be0dd27e9c2c105923f4aabec4052af70f4c22548ed91da2382abcc5f50e6d55de77d8d3b05823b92abac07700e601c47ae8dbd030e3faaab9c2bd0572405aab8c92b055625f2ab7c07700e236f4ab6c2bd211555ae07880df0b0d55a68fc802123fd559e3c3883d095e122c003807eaacb1bc414b5563828604e4106556187aa0f2aaafc5f50425557622984a50915556e0288113010d556629d850509da555e2368831108d55562af8496aaa73f9415e8fdaaaa3148caa7c45f0a0155361958101243d17862f08808aa9747748ff5549817a0304aa3c3d7226955162e681baaa87087c0978172aa8301ac113879eaa7f) (ReplayFast.packedGroup 6 0x39dc72982bd22fe39aa7c7c0ef01da037c03b8075004e076c0f18f891ca6074415e83d307aa3e3a87ac63903da0d9c0c6810501de03b406f8077004e094412b81db03c6106c7b58f8903a2386c1ea83bd1d0210747c7c36d1cd5386e1b381ed1ed6078c0c6814900e601dc70d807122964c4c7474f6b83b6063403b80710292037c039801b017e14a47c784bf1ed6452c87a9313835247ce2d088e29f1f037c0ed801b017a0774076807700ea009c18b83d503a23e3c15c8f9683db07b44c5420183c608026d2c30d017934a604a82890edd080607f80a883db0d9c038807700e6355c09580751b3636f40a484a101da037c015802700364e74a518ddd030a22342d085b3096e377c6e891f32ade1974aba81ed1b924f2c3d987dd040234a46b2895f03a2178c1ea954922ee120a694c07100ee01cc6ab812b00ea366c9e587b30fba0804913833301be006cad88d29262602f41878d8705e6369414282d6ab6301140f08150840301c403b80731aae04ac0ed820102a2011469441ed887201c403b80ef01da07b46b2840f00e201dc0398d570256037c00d83ab07aa5524694804503c251a40a895998f561f020f6c0ed004e07b41de81d0aaeb47cc39b556f80e601c438d864d035223a29b2c1e326c952b628480a8a9470d9c038807700e6355c9ce94a31aea06040a481a911c1529602280ff2b61528e038807700e6355c32585a11bbd4e76038807700e6355c2d085ad0b6625544dd517f93624e928b2c2fb01553c26a3b86d69def185c43f87ba9daf20a420f4db5907236ce42284ee9b3f37d46b8c2bd1bf1350e15e82c31dad350615c8eda9a4b55fc4d8c43f273919e63568678935b1ab41f6949892bf03b4013880911cb0f5c0e9465590020e4a21bc7bb10fe186a1b3c4a10056006c1b384370caa367c03b807111a7234c6de84bf2171234e25984a51b7519561b384a10056006c32a85f70bf2120c013801b02c201dc03888d31a8612fc78448d3896612946a04655886e0d9c25080f101be01cc03885810bf6234c472865503520e7c8b248d386ce128421b80f101be56d42c04655ab96262a21bc36711a617fc6da94ad086e19544af8d7100ee01cc2628f710b42262a4afc59f1315195607680df03fe068c13e4437804e006c32d85f922fd0d9e469843706ce36d4a56895f135a55d42ff84a100e212ac2cf865511ca26a40d195ce935b01dc03888b90bfe01cc6ee8d571bc218ec2d089a90cab194c32a871b034626bc2df88e292bf01dc2598901935a131446ac2bd21450d9e1b384b311a610dc1b388d52b7a17fc25080f101be01dc03a807312be3bac7a284bf09921684a529065120241b24afc43706ce01dc039895f057a3d4a4afc8d3086e0d9c46a95bd0bfe128407880df00ee257c77b909f294a13242d090a7120324042c1495f857a0d9a47bc71323ae0e3a46ac367086e01dc03a84b32ade41421b3c43711a6128407880df00ee01d403980712b8623dc6d38dbd1b2a354c2a4859f094a0c9c1138dbb2b7a160c2948d251b66140c013801b0ca207f40ac88d500ce05fc13b895f06c20d9c52a80050f3523deade88d30bfe570ca528437136223dca51859f2b765662a51c07700e601c46ab8de10e6e16843b294a2aba312c425e8dd0936317fca52807700e601c4ae88dad1aae16844d855d181be128407885830bfe5294038859f094a24046d589b18e6e1da4acc49018ac61984294832112021cdc340871b0ed21d844d7895f13624484a3b924ca94b1ccca528656ab8710dc46985ff094201dc03980711a76350c69e8d310b52566407880df0b0e56ee3b487370872195aa56c077295a12cc2628f0ea95b01dc03895bb1a8510de46994ad2b8610dc6da55cf8c7a35da21bc4372afd570e39985ff094203c407780df0b0e195c21d93a4a95b234c25080f101be01dc0398071295a36d4ae18dbd1aa6161c3288db2ab8736d425080f101be01dc03980710b0e12cc7ae85a10316238c32881ae9b6b01dc6da95a989661314863557580ee01c425988b90956379aa56c737087e55faa51c68d135d41be25f84c921ed40ce2d489a89ae317fc03b807300e235d4a518d570b4226a2469c8d30966234c03b8d711dbe26b425f84c521e61984756c2b9206135c68378ead11a652b432595a901e203bc03b807300e235c40d7957511c616cc47487210e1a1afc47388eb0d5a43326b8c8d3099241bc75694ad0c8a56a4ae1873700ee01d483682b91ae240caae1c8d3097e41bc75694ad0c8a56a407780772b86573c84f939d2749573e03b80752b9b0af483255c3a0de3ab446994ad0c8a56a433095c92b85572e2d9899cab930d3c15e9046ab871cdc03b80752b9210dcae155c980ee01d4abf95c3a082570615c9018a95b56a42508077219212fc26290f522065704a568656ab5312cc03b95a92192131432490c6ab531d943b483a291a741bc75684a100ee01c446988b91b6a570c4d68ddd1bc212dc6e886611b0e56a43b4957f1b11570e6da807700e222e42508075095612946ce8de71baa19846c595a90ed255fcadfc2b71b61230e461924cab5347cc32e94ad8e6e52960d18027003607f40ac51f38056006c2fb84829b6b01dc0388d799b7a12ac6df48d39d5a41bc6bc807700e601c432588d31b7a354c6d9cd73035e56fa469c4a101e2)))) (q (q (ReplayFast.packedGroup 6 0x8c0af563b80662022b1cc57901f158de38383ed0e7d58d612d80f8ac671d8c3aa51c3a3864d32b18d24723ae4932b17c45f0cc558b61468664ac571a0cac6960bac162322b14c233027a074ab13c1230b0d58963fd94faabf71014afd56038e4e580aac6c7032b192c0e59183ed1605588e8478fdf0c7e4242b10c261073e112245cc5af0b7230f2446c8b91119587e3078ca0ac3b183c85a561b8456112ab0cd5c1035d585e1b58320abf71d8cafd561581e60a02b09d3f523864912b08c5770ca5583e23e8668ac1b12041518668ac1722a492656098dea2d32a4cc6ad2931581e11580f8ac0b120429b56038f4a229c92656018e4e1bec92a55ff86c650baafec33906e9270612689c0abf71a643ad55f98e1a1d62afbc13702c157d638182ab24d957ce2d78a0caacf08ac13f53fd8e564ff2a9bc5f92a6d4f3e07f93cea4d7087493547e784421f9a9d3c117274d1dde2a487769f1f03fc7c746798e0619e2aacc1092acd554e22a95589fa73f4caa9554d81225532a53c06d294d4c1e0829306a977154ca5d549f8a7e527a9f2c22727c957c62af93b8a32704248c9517b813245eaad8c12d2b61459602391649a5301b46945569867655a2837c4b320dd55161119544aa5317cca9454af8a9652ba9a5c1032695522e092948aa8bf08c4a2f5497867a525a94ac12f25294f5e2fc93d6a7c301149f0539b82064e6aaf7c1a507410b5e19782d6907708a441d48bf866222fa45ec06f117922ee01e88ba88271bd42095199a3424662af4c5f52bd10a4e14982b0a94714eca515365846e4d92af6c2371e4d08060228200ab4f17ecad355eb867e4552a9cc3ed111d4b8e11e92e2a85b0464a165231823a48c245bc11d116d228e07e88a2a34b0f4c8d245e1846e178268bc75f1a2d4f460289538a67308dc9e851bd80b24ce2898c75f23790d061a09130abd3071c2f555e7838e57962f486f1079d578e049809527e957862b095df868a03e2aeec7270f45576e39387291369576637783c8abaf0d3c22555d58d061c4aae9d12d0601573e2028756ab9b0cec15947978f2e000c00893d8ab970a2c15855c98a021a82ae1c78100fd123e229848eab8305ec9b581b0ab7b046406155b58ac208f43a98632aa7b0a24a9e55af8ec21d62abac05f02c13b2e7658d531d9606246b94edf824a048432d4c5d8d1e1a1c62e48b99dbe22e2ab7c11d06e9223676f888d1bcd3b7e2598ede8bc305142f0517b80e2044c8bd556b80a21374a9c53d582264f52aa4c053026a065c0ad54a388aa1414276544d8832105c1e983cea81b05142f28808a79708d4a264f499e920af4ae0539d809e12e423753658ab2178c319536389ee1a6a993cc1b0b5e307a989c2e7063149b6356873f1192201c44283990dce19ea8f9c26907b61d8c224517f80ba02f287ac4b70a1a012429e845321ea3d5eaae8f57107143d625b850d0092040c2d8904788da50342b750018b6216dc6494777812601bc2cf82230eee55726aac05709b6021a4cac27d2a5e09ea480c08d0116039401184968a4f26542d7898a80cf240403384b300e601c425080751a9e12ac25284b11ab235546ae85271aa219846a6c2b71a993fce2fd82129fbb07ac05f4f8f808a4d927b5c36304ad3c9e2f181d29e230864085879a9d5b078c07f936292bf166c379490180ce16944c5452781e203bc06f93a50b06161c1b885272a5d1e4e28d858286cf089c0f6c5a902dd019e0f6836700e601dc3c98f5d0306019c0388149094256a40d6956b0c9647cc864479380ce07b403b87931202257c26490a700ee01d482082b90cc240624afc90100ce07b403b807512be1324735c2bd20d9391e28d848292bf1e4c3308e6a920307b4033879300ee427c03b8075097e573246ac31122fd1e4e21e957e80cf07b41b3807700ea23547f58fd712023f8403395b90626257a033c07700ea3f5c01f8e4701fa019c3c9878f014e0bcc8bf895f85723f323c9c07700e63cc409580751fae0524ad787b505724f2c1608fcd1fe6400433093af1ff212ec7ff406780ee391c0398f31025601d47eb81492b5e00fc07780ed01be009c0ed8f8903a20eac3c98ff3044a0ccc1cb93cb0f720ae440d8fcd07f6106c1b682f3060e019c7ee4793804e03b40e883ab01de037c03b842b29363f7494c806780ea01dc7eb8289065a03f4048806724ee1fa43f587710f260ae445182c11f9a11ac80086611ff124060f688d500ea01dc15e8fd691ab257c46a81ed00ee240246acf2711aa257c0f6836700ee01d403990c720d23dc4095957f083610ac788926c91ab257c0f6836700ee01d40ed81e31e4e41a474688d524523ab246ac07700ea23548344f27898a07b270dc5f30a65257e25080f101de03b406f807700e6386c10c8217043608747ae8f271ece3dcc7b5895f084a0ef420a86210b0d3dae70d821900e601dc10e8f73229656f270dc4a101e2037c70d85869cd7572403b90469c3707b41b390f50fa6386c7b5818d007e01dc03a80731cd63d14095934e9cd73dac0c680710292128407880df00e60af40d488d70b0603bc06f8077288a14a41b8909e9c3707b41b3818d029201cc0388e6b27ba386c0d488d69cd707b41b38105007e1f443c684a101e2037c7c78e6b258e02a2823d5c1208d45fe00d93269cd71cd403b80ef00ea) (q (ReplayFast.packedGroup 6 0x1a8434e855b0a02117c59e87110cc600ac8a683dd195a038c057831d296a55bcba5c4e10d2d5d261e4959b8e9e1bcaa20c1b30786174c2ff95d8995b2cf4173869d0d42156c04f83dd195a475e35e80f9081a5e02656c71107ba1daca048c7526620f3264fc711117131d61ee81bf03f203e45d6c33f06392cf6173869d0d42027cbbf91d72b365dfc17386a10d3a156cbbd83dd013e13a43558b3d0a0200ac22f978326ea198c1e68681036606fc07c8369063a02840fc964b18ea5a442ea886f10e2213c4668c9f175a145465c4bad975a328c39e4c9f98da51cc63e4c75995a327c63a8cb30c0a1c143529440ab370b9c350869d0ab617eca909197229d4dd62009374967b5dfc17386a10d3a156cbbd977d013e475c59e960d09ee149cb6551d7aef60f740e385f52bca0f348cb959b26e12cf6bbf82e70d421a742ad977b2efa0de41ee809f09d21404015845f0cd2198c14c86812e925e0cb6c974b0e26475c59e57838d7a101407c9781837e0f32ba5c6ab2db24cc41e681b30e26229c456886b0ef65d2c3685749ae923222ba5c5d50ba6163431d8c80967b1a941c6974b16795dfe2fc952eaefb027c1ee919d079206fc0e3840101f200ac280954708665482bbdc3dd015e0dac18e5779990e285c2da8c4693e3305c5ff85b513e15dde1b091210846158c11f865caeeb15742725773942e16dc6435771982e16dc4f8576f941e16dc63f45bf8b7e2832bb6cadd0b662b22bb5cbff0b66305abb4cc7f0b6630fabb3cc85142a16d4622565589ca59548fc5765838e17b2bb1c0e301c2105abb0c6530cba1894a02575fa28e196abaec33d082d5d6e1f6841eae275c4c45a4bad8e0a1c1c5d65759908a2152a39c7050c1e1634a39873caeaf1d94a8257558e0a449aba9c3d7081a06fc1e556c188165b041e457518af615cc07c574f8b6e2882ba6c6e90ba15d2e2d78b44ae9316bc63f57478b5e2b72ba2c6ff0e022e9a1d3c17f074d5d0e3f78820ae8349942b75503aa06224ab9fc0db10f6185ab9ec0b71fe55cee3cc884529454716a9c91c52ccd5ce6383919eae6f5c8c36c52cba5961b62b9ad723083d5a0e1b0947b0f4a0f8444a968322615cce1a29130ae630aac33d572f8ab218bab1cc5712c714c5e03b9316ae5b1a0468b572b82360232b94c569285d51c63869470a78308349e0820eae4f198c03182a4ae235c4461e85b113f55c9634a8d16ae471dec41257218d5617fcb35571f81ee0d14a80571d8ac218baa80c7632a015c6e091828101ea1612a3bd4770db159d6b3a872eae330d7436957178fba20e2b8ac36111313b361b08eccae2746ec2e857118b5a16ec506570f873e45c2b86c6052b195c2e02e8210ae13547c331570786f2595ab82d6cb286b0f3ca1a83caae0700cc01b859aadef1bdcb7b57018dda17b2b7fc67b2dd3221c449435f806e5ba21a9c35f06a6036ab7ec35b0da55bee1ad958aadf3039431a51c186f64702b7bc37b0ee646d4b5656f58672112ab79c20d0422045406056f1804200dc241477986c21de2b77c47b0cd15bb638086fd174158162fd80b72c095bae383873e85ff0d7417f526d8e0e49b2b6fc35b083d5b6e03388de804b026c01296ce91735b7c45c96daadd300cc2cd96b8adcf5b2c1e449fdadbe27f4b72ca152dc7400464256e1a89e06aab6fcc81192616cc62056dd8246476ab6dcc850b5a3112b6cc6fb2d3d5b5e2b4856b16595b562ac855b2cd55b4e38086ff16115b462ac863493af275c5b0860116b1275e302860316a127564ea89d70b6e2d4a4eac5bd0b5e2752b67c3cb079a0274b6556cd813602741e650ef8ac245ca4fec5bd0b5e16e44fe4ff7ad9a43bc3208ff6ad9b18f431d8ff4ad970e1c1c48038ad93026c04c8210a3831bdc8e056c7880a1122b62c20d0422045414056c38a6a04642c354718ebe51c2b60c3450ead5afe07b862ead7b05448f58250ad771d8c2028758ad730e1c379521580d64852b5bc26d08955ad61bc838cad67562439f56b18c1e56b2b57d47924995ab614e838cad57595c33456a9a30a0a92b53c29d2ccd5a963d2882108455a0e35586d2acd71d7cb3555fb87a657ec3b19682ad470fb43a05625829a0914b1256a1976a30b41f68cb29947183c3018ca2ad3f1bf437f8ca6ad3b130c25e84b121e55a6e171831ead33092ca8e56978dee509ab4ac3ed22751de63bc8712ad270fb49a256918b1a3212b47c7350bf2074c1e751db8bf6476ab46c1f9063d5a2e40086e107195a261259624ad0f008c8fc5685822a02f2ab4c11d2ad15a0e20295d8ad030adc6fa567f80424962b3ec6050e7959ee44388a4acf30aac2449040acef092c2115675905249cab39c5e50de559c6079827aacdf0f5c39b566d849609144eb566b8e1a1d52b34c05b0189599e1bd838cabcf17d41eb95e6accb119c37946558caa1cbab31c3d32875509ea13872e860744b41814517814a227c4288516acc3016c05f565f8b5e29c2b2ec37b2cad596e2d78c60a64f153c3294c25a64e3092b12c3ed2c49596608c80beacaf0a641c6565589be015c27252b9a572233aaecd5d90eb1594e5ce83ed191d59468ce83c9046a074ab27c0b90639593607a8416a37346e42ea564b87b250eab24c75f2bf1591e0da93f4ac8b0d0cb21c2350829590608f8088ac7f06cc9fa563d806a) (ReplayFast.packedGroup 6 0x5b1e1e996c6afa7180c4475617815e585abe8c05701155f3ebd08370af9b026404f8534af971bb43778146804b0f5c07380e9082e0092be4c11301815f1e1f38b12af8b06340c08d50af871efc3c157c187b609c49ee49d987ce2762bdfc23d08295ef6a07822f046a083abddc2a10cc95ee61158808af6f084c107813724c55ed682682b91b715ece01c81c32d9d5ec62de8c64af4f0df4bd34bf58e521cac5fa57af85a64d32bd6c733042558eeb1d82f0af33027cbcc57ab847a0f2abd4c3ed07ce2a5abd3c3e707655e969dd85ea961f0f8c5874ef5838a3bd2bd1c6350bd55e8619c833f0d395dc633297712e4f018c331534b80924d2a147c28f2e4d5e7e119979d827a05dabcdc23510114fae01993eaaf33117c01c5783af062f92bcbc2ab19215e560b7800d10855e4e095816e88cf119c28047fb8ff60e32b04c6f72c115e460f581f103615076383941caf1f16a4699578d87ce1082bc5d69119195e260e085e896cb0f9c5b25787807e01fab09c6a9060955ce14e9612aac7558c6c19573201d5e1614e82caaf0716e45e95441a882307abc0c1410de55df607180e108295dc635092850cc94b0e02e92c2adaf08ec0d75563adae558a2e9c5d30d395d2e2a985809b9f42746e782bd20c15d2685986411fd1471e1f391c724de0ed2b70d05721220af46e056d785860adc6ca425baee2307a0dec1bd02aa096c10456a1968a16b4597569f9b86424c15e9058ac6b084c108825b1011588e5f59245169d4ff637b93fc96d70f9c1f68b6aabeb09ac32d55e587ce0ec24f7c3e313dd558e81d95731b4d54de1c592ae8f2f01bc3cb54f580c2057aa39cbc507ea2deaa20c3ed07ce2dca8ebcbe10c1e2f8a8c3c807119144762fc93b2996b1a945ec4c75827204ec3794c3981ca03d4140426784ce58d25c9cb9320760b046d34c278bf614d25dfc5f50bcd2e1ea7a924c96ab1a948cf45d3970e1a842e986630cca018c1508bbf0bea117c61c855b013e1afc07780f3007207145aa4bcf86c6562a5dfc45f0ab6027c1ee85012aa217eca90833f06ea037c0908039288a04dc10745d398ea1a842ad86bf05460a845c386a10ab6027c07780e301e60cfc1a4834b0ba617d427f8039038a16645aac6350bd1174e1ee831d2a421614350802b0a0218cc01a84670ba5283e14487e693e30f9ca4c45d390120a8c150868107161bcc37c8b550d2a1c5438c8089267605f410182070ba6283c0d789f1184e183c84890b5083a3fba5aad52105321dac1d1933b04062d5437b911d179e0d8cb11903b177e0aac65a511d8e26229c3fc8c77a48a599c5b44b5587462d541b18b24970f1a840158c7518ee2e1a83dc8010e523ea6352872e9deb16642f44ecbab662252659c6a5285d32b6389924d2d3d31de05d952109f20cfc1ba80e104de54da63ac3dd063e0c6405792d6970f00ac1ee85f90e6e4ecc35082a105462e1a61ac3e326892efe5df8b9718ea2dca5e7c6f7182630d45e786a50e4e461a63ac72b07ce1a9489d4c398ab6027c61c4b93857e0b246ca4b1196020fd45884b878ab6027c5c384ff172630e62cc803901de1afa5c9c4ff0bf2156c04f86bf01de00e40e285e90c9a1c3cab186f2970f156c280803508ce0e2c38786f296ab41ec81d90871f520ebc59ecb1d05562bfa2e1c6a524a900ae1ee82e70d3a2cf401581c70bea579497183cc8057170c173869d0d42156cb70850108ce117c33186810cd200ac01b914d167a027c1ee8c750d7a475cba491ff015e0c741a7956f296a048465687312e961a546598379053213a435583dd17262e1c36b8895112e1fe443587e128824474104814907222d5488c8b08970f15acb6b8569170e3bd461c4b938e520de45a48ecb172631dc77ad11924a60e32765c6f70d4a2262659c68119122d1c37b8c63173a322c2b486a5055633aca174cad8e6e1d7cba54c7585ce1a74350855b2dc21404015809f195a0f7435f933101c631d41e64cad8b862cf4173869d0d42156cb70850108be198c01186ab07ba1cdc3b586950e361afc8a7933101c60c741e68089036607ac0f881b1289e174c5079473184f3b2c5064a0f83625de22e9c1b11d96283a2e1c2e70d3a1a842ad96e10a02117c3348299005632b459e809f09d21aac1ee85f927661cdcbbe876106f2170c189833f06ea50149ee820f029206cc6138edf0bfe326c2e9886d10e246d446683910e7a1c1c58645c3967a5b8465682e70d421a742ad850108be198c1ee85f927661cdc3b0802b013e0bcc18e80af0b8532be1b18898984f5a846168b5f176a0d8c9a245c3874618e434086ab26620f340d981bf01f20c8c6578c9b28e6309c1e681f103d60eac7ef907b1dea0b6c0c787e910c6170a613d47306c6309a657d6a1195e2ed4afa8cb2adc32cf417386a1013e1a741ee80bb0bf65834a9084f7063e0cfc150837501be048401c81c3041d32b6173869d0d42156c1ee8cad0bf21cdc3b0914f2dc1582eb0595acadc30b9c34e8b3d0d42156c280845f0cc60f7465685f90e6e19a438883a3006a13a4b70831caefb0f748ce83c9037e4aa2b70c7610d021aacb709331079a06cc0df81eb03e25b6438988a7114a21ac892977d2422196c2ff85d2aefb06c40bb8ecb2ee25dccb1b89e0aef71f943e756e18ec24cc41e681eb03e25b84bb74cad85ce))) (q (ReplayFast.packedGroup 6 0x44c27258798afa09d432e4f31809a3cc2b98c7092e615e169299784910f0dec38482ab2d5a19ec44387f6b0ef04dcaf6587587c61cac89d5873880a111aa87c41f0d56543abeccd8b096640c2bd5c6ab0dad57a63948772ab0b046c13e50498ac25f6280ec4f92bd1405611b97aa92f70aac4bd4d8da02a56146c65015a02a0af415c901ca02b40541619048b0e3087c10b82231e69355e0348d56a0970cc419683252095355e035806f1aad61be0348107064a036ac36c037005e00a401083d72dcd61aeb359373226156b630195acad7b04ac10c96bcb0d317c42fc81d2b0cf1cd418e555788aa555c27757c980a25f22c32c3f507020ec2b39d673079d618e38094e4b0ab0b9c1e683c9028657b43504e2bb0c66154715586383c638aa619c1e303ba389a5e6cc33179a0fd45c158618b4a5f8ac2fc21b021a1e82339c709055619cac2ec5510939474688f83e323a1405e80b902b21260adc82c5017a02e0b1415d903aa02f405c15f900eab0f1d8cbeb87589f0f561ca8e4e458ca6048c32b4e2f9c5e07840ee8e449c5f38bc0f18f869d6f3adc700585b9c8237d2c2cd3471d93008c0444ec19d7e077c7674eb79da2077c7604e419d6e077c7644e2b9c8207747155857806a05f2c2ac1e11f05614e02a96a8b0a31a9ca17584f857a3962020c04100fd56460c995909ea735442598f52b09b00f4053584b825e05bac24c12f0371611e1ed820eb08b52f417858438ab2178caa758418ab2553a4b2c219030e2592148c29123fd60fe2e581d2b07b52f48d94f2584363c92c1dc39702e160e622b8543091960de01e807eb06b1a94563583381c203d42c15831847654eac17c381076560b611b81d0af8b08ec0bd49bd937a5f1469d582b812a024c7145537806e00d4a9b52c584324b140b65829830237ea542d1470cb9011e02380a88f2b20d43ca4a6387ba4472126ca851392093453158278eca19729a1c10d2685293e52782ab1509483e09a920ea76b477415981412769609608e9260ad8b5b14116820cb047014c0af582182f605e4070801f010d607e2ab981d88c6127ac0dc4d301115626a4c83632b11606619f92ab229d4dbe255936eb02f153435c58158be218842f4581386920aca993c61f264e179ac08c5590a01603e4e785bd15c121de30b81b90f7e21daa7bc6ad0d0653daa8cc3e1112a5462c06c88b1195602e27f85e6ac071bd4b01580980c65e62a18c51f2861601e3b2871cb00b20442e858038b9a3e52c00c6770cde432a905c22b0136048c90553b784064edabffc455009e0062bfec1f103a547768ee82b0af8700fc09681dd020a06e4be1807eaff7127c01b82b0aff3089c2d09792afef1524aae57f58a7a1694aae52dd823e01c411e92dcafe7046c32e57f18a86115c24557ef89964d5abf6c12d042e06e29ccc4bf0a124e62bf5c63d043a4c1abf4c13d2bd9518e01f9462ab4b10d42148736a66b089c99a4f3188a612942364ea98232153c28f80bf004614024dec18d030e3aa24d7c569239125564de8820872b0e544aa88e31e6216f44d74f31a7f22554033972512e525569fc894f072a01dc03997e912aa1d7c8b085ff0eb23cc407680df2b495fa61ca85af0b6223a29fcc527072a268c4c5860512aa267290bc6a5242d3cc62d0859f0c7a3cc2886c6f1079542de85b8677216141ae0e3903387ae0f2a4dec80d130926ee27c93e8936f06d493d49a9abf6179a4c2c37d076525ee1c08398929f253cbf34965820a093c91a807e929f0e544aa870d131618144d14937ac6e461c8d7491f830606046bd49079b2a19dc6de467387020f8c1cc45a787aa4fe21cac39501e203bc35f85a71376019cb92897a8b4f0e544db86fd29ca22b444586870d56229c3fc906b0cf61b9c37186f5123e1e94033897b0d4a0e34bf48984872b0e544dd89b70d0e25542ff966b137a019c4bd89b70d5a01dc03986951ef640cc886439592ca03c407686f50d1e26dc37e94e5114e22b4452888b10065fac4de8763126e41acbf6839507320de41c0894f080a4694a80875b0bc61a6a1cac965126e1d8c07880ed07c254043ad89a9072a465c2ec869a872b03bc06f807700ea01cc1b8890706ba410479f8ce50ce6169c1ca88a0afdb41ac49b8763136e03c407780ed005219ec373839907c21a6c3ab95010eb61a7437785e30bb246948cb82f0afd71bf4a7288a5224a1ab4a4c97eb2fda0fd449b57ed920e4ffc4a757eb8d1e0d7435396ae92cb259406f80ef06ea26dcbf5852713755fae1b1807700e625542ff966b137a1ab485490331eb15fa614c960eafcf149c4ce56218ece5882b08c5f72c21556629e9558afc70604bf156c78ec65b1a613c0bb184d5d5e2fb9756aecb17d4bb2517b847a45ea989c3d5262545960809164a9171344a45545f822a517a9f0c0ff27c157e63af95f89deb17d477a4bf58e4e2fd29a7c185269d48260369208a40b01ac90253ab82324eaaadbc06b2b6d564e15c9592afcb012c258845308e15f8e10c9792a7b312ec021807e9163061caac84af231a22c400a800527b134ce0498d32afc30dac1b480f8afab1d842f897d4abf31c343aa834b2bf151dea3b94e4afbf06d42e857dd80c2120ab60c757068a5b041e6814303a55f6e13c97d6a80f501c38957d9867e524abebc409080e03e2beac6210cb1) (q (ReplayFast.packedGroup 6 0x63dcc9358fb89aa63eac93cdfb2bd637e2c7dc11b31f5563e112806b072e003c90f92330fb2004c156400f801a003cac7554386460cec19e8df51bfa0a241cb82ad0f6e550ac92d8fd1c095e0609f9780b2471b1c70459219c06607c700591f88564b8ac74c17f030e05dc6f658b58b52643ac1dc23d0ea61a64c5a8636a2a3451c6ff811f01121e748a88df31c020adcc6a8dfb1bf220f49d7918d307637f28a8c0551be60adc6fc8dfb023a02340d38df1057638240119151227e38128a8d15131d15e5642b88530f6a5e528a8c53b012e043426a9157011a02246ff947d00465554705991f1bea01b419a8dfb033e37b432084b704324542c8fc4d528a2125ac8ec071023a03e2c8dc30706dd64660ed81d0b22f086c1948842b22b0254197921ea5830c9c1968df9258237dac78c463227d56d6255810d047e115c037853b012e63c46fc8291322a211c90f82150436087410c82171bfa381c6f68def0a761b2c70584f10b9658a40ec95b507ae4f72c78d8f1322e05fc9e6947d023a0434037853b012e19049b7885310b2210c3ea832325374a6c12b5917b22e381c9e6947d1bfe0474086853b23f2007c9b7885724325fd49488decb22f4f34a3e810d0a7618fc2b788572432167cbf85915b22a086410b8ded1bde635cbcf5915852201bc04b853b021a210c42992192fe2043429d936f0b4a51f43658ded09b65f44c5f86971c16067c07180e522c21afa148c323064a0c9c6fb82911be96376113822331b9644e2158dfab2230864c87c17d1bd964362a08e0ab21737cc1628df8b20b00dc24b52dd8a924b7470358f7b1ee37d4c7fcdfb25ca0adc6f958f7a486382c1a491ff004263da921c6ab248637b4c7f8df931f26412c7fd8f9279a37fc2a598ff2aba20fc3ba91a31be6642c19d9908b21737d419a8677050a0ab46fd8397087a4e0c6fe59058236023426e9900a487046c0cd92431c0a640e26e808ca487382c08d822d320637e4921801d320a03dcc84d267320f10f46fd590580e24aec95e8df5246237dac81c6cb1c1564063658e04b1ff169496c8decb1fb1b3c6fc58fb811a63e60d38dfab1ef45ac6fd567facfe0222c7ac4cf317d63ce6fb944b1bdd63c610c821731bb63746f658efa42263b63648e08b1d70afc15b82bd1c1237cc68a86cb2422381296ec5430a7a380c702809f25b963a68c18e02b1cf1b3c7024ff387ae3fcac72d8db1bf5638e1618df2b1c3067cc6fc4b31a29636ec6d819d1be2085cc6ed44f1bdd636e10a817aa46348c470482bb1be64e2c6fd5231b1b213549188e00b1b30474c54d8d7011948c69e68dff023a025419a806d0cee152c22992d91be237ec918819f1bfa023425084dd091a62a470258d7833e37eac6ac67708a6152c24958d386264b0abd4c4cd2aa95b7e1ee80af042553feb6f94472d5938ae71594fe979b2f345fc83e3177953e65e683ed07ce2dc2556c9f715322ab41fa8ac493ef5ea455583e3156927be4ec89ef13ed3cd6799863b1e6927664ec89e6979735cc0c58f2c97032e041fa8bca9d4b062c0c881931d49384e1ea94f89c1b383417c82f51c25383670682f71e79603ec078ae4939f273c513814d15195e262fa9788b1a317ec29758cfa8fa3c3278ad8cf1e2a142470258cf8a1a141470158cd88a6514ac65c55f25d600dc24f58c9843216940b858c782564812c62c1fb318549fe07e927eb18701640b0584f9b662152bd1c06102c15a7e2af849eab031e6cadb9577802a122a6e1cd832056416415c8dc29b0755dc16082bb1b0555de80782c71b2953e68ce8235079134be131865a9a47098c32b4d1f9a5e53e469182bf1a3d53e616082c91c9d34be739984f1a5d47de5c9969e9fa708dc2ed81d493b327644ed4d7b9fa656046bd4ef18de60f043504b6f87ce0fb45b746338c665e8c07c4d8daaee36346a482bd1de13636a7c82bf1a7135f66c698c323ee35f46c698c323ee36025b2c3ed16c930a65d28beb07c630825f9cbf3175e0f8c61458c39b1a0b1416382bb1b2535f615f8d7cb1830474c5fc057011162f608e808c8a4314842ec9840a513018494458bb8996198a4c7c98f0b5e265ac5cc09f013a026c1e683d10e6a1bc42f655398bf24c327c3cf872a715e8e07580e7013e026cbd158b781320274399831ea9f30b041648ee49db70be417b8edaa8f700c424f4f7d8d4e51ea763c0a50a313ad6a7c8eb49c7b38f47be81e11d8d47de16082c9058e403275bc54323ed38fe0f08e3e9a433e2475b4d1d9a4262dc68e82f51a4562de17b82f91b0162d631a85f10bd962ce1fa919eb1631f1cc57c84909e162b60ef8250b157486424658a99082617a978c09d013635fa964c09d01364bc26bfc3d3079922f645e92c92a8934866908d7f05f6368ac53c037006a0e2ac52c0350b2e4fa4c1685e6b1470f540e782e32dcd073e01c81cf2d9d628601a82e707124ffc350919d0ab6073c280589f85ce0f54989989d863e045c05f48998dea1a0c44c589b86124882c4cc34b0d39625e2ad9330b12b178c8b954c38e02530cb335893906e217a967d2cf2fe162461388656b11f1e34100588d8c721612c45c8371059622629e91532fe161ee27184e530f6621e29493e6b10b0894bc9588382420c82c40c10927b1501e3809406b0ff32442de8a12b0fb05940d6587b8232) (ReplayFast.packedGroup 6 0x1bc92193cd1be237fc10e84a324394b1619882d8902f205c764d5cd1be9205e7648d150a7a330c03780d30cee382c2b0833f229e4d8439c8dfd102e4af407c8df701360a243f38dee902f0ccc0398ded044a0e5c6fd95eb2afe37c420d818707fe205c40c87b52ad2036a764c0d3248637c4a6695b51c06156495d991d1bea0cfc33b8e0a92db047c2a9807101a625b470494cd01f24b149ce83491d914e766fc8e090d92382a962c553023e034c70494cd25763b262478df492db047c2a984b91c02490c6f8807101a625b46fc92bd1bee533407c92bb26e60cfc6fa8dfd1c16086c9188ded0b4a45424b6d1472422047c2a984b91c0201c40698dff08a612944b68e03013e03e46fd8291248637c40858df3275237b410c85a51b22152c70583492d013646adb848a92db12e47008dff094a0a449218df10216047c04b85431bf64ea46f682190b4a560225cd355004612e4704916310cf008c45b8df90522490c6f8810b08c6380c04b845d1bfe00d40698e050a623c5429d8641096e15bc4b688533222210a25cd35508c6380c22e8dff08a2219c7028f150a76381425c8cc3248637c4320856f10ae20c49ce8df322b263f2433d355023e3b223bbc0d306460cacc8e8df8891f0aec15f8df322b237e20f6c7752a79034e0f68d1501a612842478e0501c262fc25b8dfe83db034c24784c51c09034ec9a8df5091e3814069853f1c0e08f46fe823b1bda0e5c1188df1046e51846618641031252ac96240d3891e381410a8d911be2034c6fe8239046a08f46f694611c0e18fc0c485a102de1eec43385c081a7123c7028cc303da034c6c88df1326a37d403682150666036c3ea949f1bda08ec703863f29561ddc12b54ab81c203cc20d841d06ea37e23bbc23b0eee381aa4fd9351bea01b42478e051986034c10a8333243e1f641cb82ad0026062490240d3891e381466199351bea024c0698def046608d411b8ded1bfa381c2d0958e9b23123c7028cc3326a37d410a98ed045a08ac1178d151bda37bca308dfd01260ccc1cb99392409330e084810d328907b60f68e01091e38146618d15248637c46c884cf1bfe19040f68e01303e123c7028e031e2a11549c5d84f0add36460f68e0101ea1272661ccc3326a0aa46fa4cc383da3804c9a8df501ea36446ff94b319853646c9c848f1c0a64d46fa806d042a4f643c082ab0f62210c049800d1bde05b41198dec99870b0470446b780fe001c24641ed8d6e07b244cc4a326d907b62478e0503da37b41168df10476381c31f865b0956167c62546b7891e381429e81ed1bda08cc6f78093042a64d46fa806d045a37c408682391bfa0ccc06d887b243e486411d8e0701ea03cc250859f293e52bc39c86bf1c1507b62478e050a7a64d46fa85a503da37c4c76822b045e34546f78dfd021223020f6c5a5091e3814255853d326a37d4036821519860434320818903da1eec3da884110b6219c2458491295e15bc2e380110d4a487c1938898891f64d46fa80e10d6e34549218df11b223824a558df9057637ec6f9879d2716134c2478ded1c0220f48c681ed831264d46fa98c903da6522247cd911c121adc68a99351bea128426984d91c0237fc338848f0b3e1694b108e06a9573644704993524fb0afc6fa4d918d6e34549218df1326a37d493e8df9064e042c6c8527d89ba03d407080f306e24e942c392ff3065364635b8d1509ba03846c8920982fe02326c8c6b71a2a1374a558e0724fa48240498def046a3642b10c23b1bd952ae11e8d90a4fb1524a558e009b2364d46fa86b71a2a48446f984dd01c203cc15b8dfb011a37e46c893a52c421a5a904c6b71a2a1374c9a8df500da085406d918d315237b49048e07047a08dc6fe927d1bdd62a607098a8a753067c04652098d6e34549218df1326a37d49d49461046a37f42d09208a75308549d446b7b26a37d435b8dfd1bf64ebc6b854ab8a9a151470599591c051adeca58e09326a37d410a80f306661adc6f68233047608b46f78e071be2024c082993932aa37e4cab94ab0f9e6542a55d9351bea01b410a94ab1086380c2a685491c163804268995988c65552cabc41b27496556c9a9953857a37d2ca8c63d04ad1adec9c99351bea0e5c10a86b724fa05c46f78237329f168470346b7b26a37d41cb8333042a03d407987b9231a206c15c82bd1be637e46fd93bf274a4554183841b1be237dc1ff8105012a0a2439c86b7229e382aca6c307277d652ec9a82c11be965261cb8dfcb28f042c08399459be2490c68a41ed842a08e411a823d1bda51840f68e06b287635c8fc59418f762104248593fa28e199a3bbc0e101e605fcc9c8d1523f200843bb993da3fe37d23bbd9391a2a490c6f881891bda08cc6f7817f01c247e402a8df306661ddc15d8e08b277167cbfb861b1aab21ec41e4777832634540bf8d551bfe023426a84dd1c0238140868776b27351d40c9822d1be164de2d48490b26b03cc1595933860e0dc2c98c5a51bd964be11c817cb25b1564703592ba49e37cac94c12125d1649e29d98ff88aa13baab4c00d02d9490e6fd98ed248638240d392e51be60b14ab48df8b1f3134cc2c58f78d8e3812c76cdf524863824c7b8e0b31da37e4c7c91a331f70aec6f958eda48663b2c7bcdf531ee63fc6fc58f7867e046cc838374a48763ec70092431c16))))) (q (q (q (ReplayFast.packedGroup 6 0x481415698eb002e0a146fc848d1be6128403e91591a294f9635b8e0100f637b40948027005a034c07d8cc301f238142a9854f1c0e4f9470154758ea64b9a9dcc6b71c0201ec6f68093043e04a406c85a524654c4615a869c9ae30cf46b849ed81ca125a3dbc07b1bda009c01680d30f6d1ade01a86b7093d1ede9b981251bfa4aec1cb8df48d6f01ec6f680d9025214e42ae85570aa2381c7018e05044e025c66187b70f361adc6f647b780f637b42ae994e8d6f1adca3a8d148d6f490c0c48df085af1edca9e42af8f8a206c3f58289072e0b5c1ad931080f7007c15780e300f6382c19f8df9069237d415e99431a2901eec8482af31fa37e419d8df500da04f46f7833d1bfa0ce46fb83af027e0f4435b809301b262ac3cc93b91c0219dc9188dfb1a2a041403d8df1033a27b29dcc2af01ee4ee2c84c13d1bde0abcc7e8df9067a37f419c8df7075e0cec6fa828901b2489c16e58fdb1d663866fa8d9f80660ac2462c2b71be61b2cc778e048d6f0abc07b813d1bde009c0168217044237c46fe9243292e0d1c6cf8d14855f00b401380d3118a03e407d86b71bfa0abc6fa806d027a37bc04980d9006a605c70498e11c02125c25084cd09a213546ff8e051a2a010c15e8dfb1bf210aca4b97631be2085ca30984f0f02381c421875332196386016802701a6231407c80fb0d6e37f41578df500da04f46f7809301b26384705867731d6152c6fc94971be2085c6fd879f085621f4bb198ed8e721ae2c70c8c50d6e37f435f813f0282566ac57c457315e1e82462c8c50d6e37f41578df5198620ec7028e0b31d637e4507d3af1bf52316c72853901ca1adc6fe82af1bea01b409e8def012603643d08849118a382cc758df932260dd2462c5390abe15842ad8e011c0e231470146b7855e37d4036813d1bde024c06c82210d6e20ec50785390abe15842ad87a11c02381c7018849118b1734462581781a60afc1608df9323a3452507c6b7107604f46f782af1bea050409f8035302e63845078e02b1c300d435b98e12d3e380441d813d1bde024c06c8221055e37d4036813f0282605c3d0884908ae034c27885cb0de61d3431b58e18d6e20ec09e8def0126036411082af1bea01b401a813f0282605c3d088491c0e63b470185cd09e2115cc7058ed9bde283e0368699141e37dac0bd8171c0e1524c70d69f1c0163666fc98b1857a3452c0bc6bf1aab1d34379483b804e00b406980fb198603e42aa8e048d6f04f46f782af1bea009c01680d31c161adc07d8cc301f238142a885530a9e38047038e030b9a167ca588d5510751ade705813d1bde024c06c8221055e37d403698ab0f4221243cf887d006a1adc70398170cee19bc7008e09303e126cb408e03099a38142e694a31bfd605e39d80d9302d1adec55803526be38046fd82af1bea19dc036813d1bde024c06c8221243e1e1490c97c502fe067cc7086b71a2962ae2a5854732410366191803323fe0362aa2d5451c0560ee15c8df281b337d41968df7066637f4c5883c531560cd470580d301b2381c3e3c7533076166431b40d99bea0cb46fb83351c161a6470183331bfa62c41e28def07560c9c6fc80d3005a0c8cc55991d1a2a009ca4b8df101b204a401a85cd2a8a1f043e38785109213c400384571c0255542509460b16337d41938df901a600b419198ab066637f401380f9065a37dc01991b306d6103ac55cdf5066637f419180d33156106419a8e0b0ab6380c2af8e0108ae1584703832d1bee0ccc6fe80d902520eac1e28def0b9a62c4aa258ab866a1aec70552c1866a382c06985552581613e034853f1986034c90f878527b205fc0bd9474ac4315042b18e031e2a588422a984eb15300dc24f981f2d3e126c7018e0b0aba381c29c992309aa133468a8dff28fa18ec22a984f23155a062689346acff150419b921ea7b701b46fb80950f02210c6fd91559bfa08946f682211bde04f410d8df101a606740bb4d298f0220dc3c184a1275e134426b8dfd1c0237fc199845327b637dc1448d290252455419f8e0b0a9619dc2465155a7b637dc9d78dfd0f0e1f543c087e501a64e949df915508360bcc6f8927705ae064c10d83ab1bde646412753db8672653290ec63f043a380429e921d0d5a64ea90ec63f043a08fc2ff8e010a7a158c3638e090cb6167cc9d86b5135648729d4cdff1c02114c29e806f013e128466180d30ab259fc70596811be24ea4038811d323a4aec95e833d1bea37dc6fe8677043662acc8a53a9813e59fc70596811be238046ff8d15275214f466193daad03158c92184e0acff38046ff833f2cfe64246f8567f81a6156419f991d2cfe34529edd3db02fe061cbe28decacff010c229853d00de330c34c93611bee37f404a821b065e487c3cc878527b205fc0c38ded2b9a4a446fa81291a51588666185631c063c5429d856eaad3157c069833f299a6472a57c34b25170474945515189ba049404680d300e253349208e0b0112008ca578df522a24d1c7005151a48637c40bf896d1c0e0874c6c8ded0b524542a57c12509ba59fa920c33f248152ae15b82bf1be64844704549fb1d637e2a30c105273b064c03f5383a73a08a410e8dfd1be2644c9c1539da73a4ea633b8ec8a73b0254198854b00de330c3d0884110861e0425780d3115664dc0038ded00fe05fc0bd521d9986) (q (ReplayFast.packedGroup 6 0x4f346ff887d1c0a490c6f884d51c024874ada8e072752380a25cd3cd1bfe04743e38ded241222f42d285a11c0212e470348bd90fa381425b92431be219042a08cc30f8e37b410c8c4b0cb612e470095b508a6364470185590eed21f643e91511bf121f643e84dd023e616243ec291328e1a041578e0b09ba1f1c6f692431be2047c904896d1c0e153410c8e0122c616a401080572b6e37fcc6a82b11be920ee2ad833f32391f1e00780d331ae05da3dcc2190b4a36423dbc53d09464c7230ecdf704366452157c61d023e34541578df932a61ade07182b28c3b0abc30e8df882e7086c0b9461d8aaa034c30e8df5057a52ac68a461d869254c216bc45d2f510abe19f81251c121554069914f2a6237d46fd95eb274a37c41b89197050a128426e84d71a2a37fc0828193008601fc694983a850b160c2fb858683db641c6f84173883a095a06cc125248101ee68a807b01b237e403b8e010a86380c03a8df51bf6037c29c82b91be62354692914b0a3a161203dd4cd01a601ec19f92de81b301d4ca9407b9a2a37e415e8df51a2a01ec8f198e280f70d24ca9400f81a600b4013803500f637b435b8e01050a37bc0a18145001e14e42a585490a8614f47058e071c0638142f185010de61d348a293651be25d442bb8349067e06246fa8df912da62c2007c1ed1c16367c6fa800f1c0e009c01680d91be2490c82498d881b305cc0f68e0b055e003c70382d70f8e01ec6f680d90252086430e41ed801e381c0b982d70f8e0a146f786b71c0201ec6f680d90252007c013802d01a663f46fc92ed1c0a07b46f8821911623454c8e811d0ab247e4701817f012e1e6a0f6c173001e381cc7e8df90f8e01ec6f68d9f1bea0b5c06c86b71c0219dc43e41738f8e367c6fa86b71c0201ec6f680d902e620ec70586772b1e37f419e949e82e703dc3e38d9f1bea003c70386b71c0201ec6f681290196330cca38e051bf21edc19f833902e6382c6fb87b90cee07b241dc7c71b3e37d403d8ded01b204a41a583451bfa37dc112839725a11f1e35b8e0100f664c21d3c55931290b5e013802d01a603ec66180f90aa63812007d8e100f637b40078397074e37f2007c7c71bf21adc700883b1c1619dc16b807b1bda089c2d480d902524f940079232874f22f46f887c71bf21adc700883b1c1619dc16b85ff050a37bc03d8ded01b204a40698dfb0856512c20b8df72cd602541d381052ade34521d3c2270b520e9c3cd48bd8f8e37e435b8e011076382c33b88bd05af1adc700807b1bda04a419c833d1bee37f41cb82d7266922f603d8ded117a330c9f28e05072e283c6fe48bd8d6e380441d8e0b0cee1f1c6fc807b1bda16a406c887dab1e37f46fd842b24cd20ee3e38df900f637b411386b71c0216a41428def01b204a4069833f10760abc3cd923310fa05fc1cb8df11bfa10c4090840f038609ea43ec7c71bf20cfc41d807b1bda089c35b8e010b520364094879b2466061cc1483971a2a52bc6fe47c780f637b411386b71c0216a406c8129328e0af468a92431be263ac70582af0c3b06243cd42af812a025c96e8df6850b0abc1428e0b1b3e37d403d8ded043e024c35b8e0101b204a4013802d01a60cfc41d861d01f2647409081251a2a37c470281870a7a37ecbc792051c0e0e5cc8f8dfc8c3b0a14705807b1bda087c04986b71c0201ac06c85390ab615842aa87a11c06381c70288410c390abe1428e0b00f637b410f80930d6e380403580d91bf2651c46287a110820abc2ad85610aaa380c7038e050c3b115c2d484ab09150abe6fc994700f637b410f80d9012601ac46287a110fe1e649138d9f1bea21f46fd83971bfa0abc1428e0b036600d400f8027005a034c3e38e071ae237dc45e8d9f1bea0a2435b8e0100f637b42d482851c16087c06c803501a61ce43a4861d0c36172c2e68e030a020b741d5840f085a10946f887370c7e14747024d718d6e380403d8ded01a606cc1428e0b1bf20abc43e8d9f1bea0e5c6fe8dfb0f8e381c2d49947043e0364049806b118a1e8443f87990f7e04a46b887390c3a173496ec6991c0535c606984190d320eacaa247c7805a009c01a801f0ea64b8c20c84252d961f1c1e748c580f637b46cf8df510fa0e5c6fe8df9055e0a1470581b30d6e380401a801f004e00b406985490a86381c70187530d3222f620c96cb289921f66fc82af1b3e37d435b8e0110fa37f445e92dd316122f66fc887d1bfa651c1428e0b00f637b410f80930d6e380406c8129246616a49b08e0690fb0abcca38d9f1bea01ec6f686b71c0221f42d288c090fb1adc7008027005a034c29c853d01f2381408f98b0855f651c1428e0b1b3e37d403d8ded043e1adc700812901a603dc1a583451bfa37dc1cb83af055e4ee40dd85490b96381c35e8636850b367c6fa807b1bda21f445e8df9328e23141428d15072e35c46fe48bd90fa1adc7008d9f1bea19dc03d8ded067237dc2d2954290fb1adc7008d9f1bea19dc03d8ded0252009c01680d310fa03ec661994727ca03e47028df9072e154c2a78dfd1bf6381c701842b264a22f243ecd9f1bea527c03d8ded1b3e37d41428dfb072e37f435b8e010a96087c06c809300d61e7c43e867701a610acc768416b1574a9c70142858d6e38042a5807b1bda087c06c809300d61e84420879f0eea367c6fa86770252) (ReplayFast.packedGroup 6 0x37dc19682851c0a330c1488d1500d2123c04a921f0fb254f43cf87eb0f42207414482af067a1ae416e83f51bf9123e6fd8df926f245521ffc2ad1bee0a2419682911a2a37ec1428e05198637e40f6806901ee14e42ae855f1c0e382c15798db044e37b2157c0950f3e1fac3bb42ad8522345415c887c850b37e4069848f1c1207b42a888691bea0ab42688587050a0dbc1488d15057237cc1888dfb27660e8a156c48f1c1207b42a884d107fd07b6032848f1c12380425c82ad055e382c24981ed07ff0a141ff41ed89ae37fc22982911a2a135c6ff80430942152c24688410f1207b2249c8d5091e382415684b91c020a4468a88171c06206c6ff84a91c02123c70484b9055a205c701881b1bfe114c1578e0b0a9601941488d1500d2123490c8a0f09260dd46fe8df10672041430e481b89ae1e4a249ce01091e0ab41578e0b0a96382425c80650522345406982b9141e0dbc6f98dfb1bfa0c4432885870502135c0ce8dff1bda16942298397044a124c8c794a0902f380424782ad055e382c2a5806508ae205c2468839244e0dd41b7833905e637dc14492c4902f0a44c6f42ad8972380403280d31c0a205c701881b1bee027495e92bb1bea20fc0398ded052234541569193066625b2156c219044a0ab240dce0100ca0a4468a8e05102e380c45f8d251bea0cb440d919331ca37b2692c4b901a621a603a833b10d122fe40b8e031c02381445f88d5a4c237d245fc065052234549538839244e0a24196919325ae37ec7059155258a0cf494c48179c02381429e82911a2a330c25c8069001e034c04f92bb1bea205c41f8df706ea4b5c6fd833d1c1637f48aa99150fb222fc1cb990e907f034cabf92bc902f12e4069809f257637d47008065102e382c19f80f900e637b440d86991bed206e29e82911a2a330c0348dfb085637f48aa8397322a1f64a9e48178a7a0a4468a84af19860194034800f01a60cd415c8df31bf610f42158df11bfa086c4338df727b6645490c848d000e63a403f44b99c0203dc40b8375256614e4032848f0522345440d8df5320e37c408288d51c0a12e470585610ab620fc7038e032432025ca53896db22637f225cc2911a2a0cd415c8df31bf60c1c2158df722aa4e0c8c984b891ab0a4468a99071be2041429c80f701e203ac034800f01a60abc96f854f2582382c7038e03043a025c90f9219316a52c241fc2911a2a0abc2ad98ab1c09206e9598735056a493c18f481781ee0dd41ffc9b11bf50ab61568dfc80cb57346fa848f1c12019496b8e0b0cee38041ff9183102e3814a4586310aa20a1429a481780ca4b5c70595cd1bea19dc70083ff2306380c1488d15102e47846ff48178ac6151c02184bb1e2a555a1ffc4a1091e382403292d71c1613442668dff303e38142a08cc3052234540698e031e2a588422a86390c8213bc6f8884705021e140bf93d880cb57346fa848f1c120a4468a8065270e0dc470580f706460cf419c86771c0252cc6ff804307fe460c35043ff891e38241488d15094213447028cc30a824f6c0f6d46103d90196ae68df5091e38240698369107e38141ff88171c0201dc0328df7012a0cb440d8e070aba51ec07c481b899a37fc1488d1531ba613a032c48f1c12133403b8291001e034c18392bd00ca1254c549188902f123cae68df506d220fc70282f31c120a4468a853d102e206c6fb83073075206e7038cc3052234540348095065a0a24c898dfd045248ea1ffc48f2b9a37d41b4883f1c0a38241488d150d2e0ffc7008677102e382c15c8df3060e644cb24914f0f8f156c35043ff891e57346fa883f1c0a034c8c187c70aba0ffc2af8e0a87ff381c701853b012e330c20d82911a2a01a419a99131bfa1cec114879f10360aac1ff47c780ee1f1c07c483f9c12034c1578e0b0cee38042a888b309a21f1e0188496895b0cfc98b448f8522345416082c7325637d2156c4311be10a461488e09107e123c70082911c121f1c6fa8671055a0afc6fc42ad891e38041568e0b05223824a6692431be201c406980d9067e20ec1ba8e0501f2380c20d8cc30a7a12b42b084571c0e123410e863f107a48643ea885704ae15bc0bf947d118b015c8fc483f823a047cc92448f852238241568e0b2ad237e4247811f31cd1dd602a9284891f0ab470595691bf2157c1488e09299a01c406980f9069249f2156c2911c120ab43368e0131ee047cc7c42ad852238243e38df531f6123c70282ad1c02152c1488e09228e37fc2538453091a20fc3ba87c71bea231408f98ef1bf2219c6fb92311bf637b41cb8dfd067a4a2a462c11f05223824a9e82bf057637dc43ecdf91be6219e19c99328f8f0a4470495cd2b96642a3bbc37105e64b1225cd92d1c050ab615685511c0a123e1489922855b0a4470494cd00e2003c1568df9057e0b146fa8df300aa0a2c01c845d0cc50ab61488e09299a1ddc9218df100e2034c08e92bd323a4aec6fb833d1bea025414492311bfa01b42478ded0436134c1cb8e05055a330c3ec967e852321f44628e0b0522380426a88672aa90a4625c8df9052221f47028cc3248637c43e38ded0f7314f410c8189095616943dc80112b01231625c8df910fa64023dcc18909561ee245ec4d528a2127225cd4cd117a12e470548bd90fa38149218df101a655a441d8e012b6a380a25cd4cd0972))) (q (ReplayFast.packedGroup 6 0x1da4aa14dfb8afa37ea44cc53d113120ee04f883aaecb04949c4574d81fa60da907c197241d50c62a79430ae6b0614bfc571f8b3e5fdab89c1dd2fd900960188024ac231d94b08514583f645128a8c1e922a15c46048982a83b308cc0ec56e38232621ab60c40b2d814d3e095934eada30f5cbd956a58a925e3a766c6a71d995a3e203971eacff17c4b474025803a00922dfc5bf2ecd54162fb9504acdf17d4b374c55989231543028c4e9def3bdcbc94499a306126429955df8d361a842af95deace304549f34fdd822a3f72694c5e31a51474e02f91d2acb303fcc565651843e612ab27c5450a0a18fca519759231558862fb852eabe70bdcc26479f80d608943cf47938a9e1e4a219c23528c9109e21384330e6d49ae0c4926a894f129cc664dd19ba212cc25584a51ba937466e884bf096e37726e8d0f3098a37421a3c347056556d679d83b69c3707dc70d55918c0a3812ac7c3632d495616225834f28f155fe384897aaad30f1cb2796caa6531814c59515d89ce4ca42724f87a2ba154c07086349c0b092c7c34a558d4a3812121c24314a950fe37383989d931a947644bcb8ed217e41ed943f1795555e2fb930caa8b06d4b895479a8f21c4a8dbc5f9236d104e35684129e133c24a7255438bf26242a9ec6c5083d54c63538772aa53155430d54b98d160aac83642ff8d4e0bfaa59ce450b06194aa58c5f309ea11ec29a54af8aaa161aa55c1a70119529e052912d06095286350869b293f0d1435f45bfa93e16cc2df549f93f616dc61e523bae22310450885b519013cee04a923a9c1b3cec7068e10a92b04841405491b14e4ec2a45c363104249c2a3ec6ad2932603433d547b85de0a5a1c8c37d072151ae2fc865ca8c73f547a081871b290ebe81c83af209951461b19092a82f47341cc541587da56229f2c70124af1bd492b5325880a4c94b5d4cb38ad232ca88cc2992231346e12592ca8fbf0dec68d87df05954f6e3848398a7b31d8c1e99872a7732214b9853a9a7522b2434a974715c94ea62d68adc8f2b0124236879501514e8e1f38740916314f44585387843209429c1c18f26854de60c79466a66b0634be147c78fb219a4a94805b061a1f1a995c47d0cd54c963b18449088e41243ab43b3901a21acba683b2a63f151cc7f4f6d9baa141c6e94f4daa163db279dc0a11c1a3cec17d8f4ca63b4ec424b5317868e4df2976c0e32ce14b7e53a8a13029a2d2a96ec11501854b463b493fa8eeb0c1c3ba52c18b82217c43188370fa6122c06b80cf04a14aee2a4863d0b3e122c959d8930b814a9e98f8758a53320e43c1848b019e01fa945d14d24c2138293ec3e307ea302a930c54f0a01493e25f9243afd648d4a3051eb831e4d0c8f59466a48304b4a3152338a8a51aa918c0f52971487610780590419482602f805b04213ade04b8eb6a3270f5417398a1005659428b3c13703a5455602c9658a2a304dc11581d2a28b045489dc059017d40069d8849a96fb2dac5be4ed78d420c7c2ad95509d93159c9654eab8c465e22705c3c50bc1382602a808a9c0f0b9c1ea831e9c0b15a43684e038d4a580a700c6f7227537fe1ee820c9bfb5cd43694dfb84ea196a6fcc6a529ad239647283c89bef00d401181589beb2be42b48ad89be74004b7185bd190137c604f8559292137be2bb91669bdb32743028caa9b3f08acac24d718e6a112268acd15142934a611b972e9a4b349475581911aa534960c581851a793456af98a109987122433f4bcb8ed20f6ca0b4a0f87b60f4c0e849efab222f2a28bc6a90a2d0c0e35480a506050bf617e9303071927a6355869c93b313a4355869a90d30f5c434496d86c63b5a46ac2ef2e1122fe1cd85a1111d22ae097932a90fb0554a224869a82a5d9480a96d0907f09740f7817b2f95206e11e8634902f0b9c35047d989f21a823e3c0bd023246c23bbc1190179187629f82291085186e1a59494892704dcbfe448f93b227bc1f683f513d10a461ed844a85171cc4bd641ed821a4e8a0b6c7c70d7d01ee08b8309291901960d483a0801f003c1488d15092637d41938333065a0ae46fc8dfd1bee37cc6fd842b3235003e0078df90522345415e8df5001e37e414881ed1a29003e007807b1c02019407281251c0a14ecc0e8e0280f70a4429e854b0a923814705807b1c0d003e00784931be9003e0b6800f1bda019407d80e501c603741488d1500d20af4c0b8df91c1237ec0928121085638146f881870432186c421921f0f0248649ec828b1bfe001c0029205055622ac247461b812a024cc79428b80ca03ec1488d15098a01fa0b6c00f1bda019407d80e5052234540348dfd044a0a2c6fc8125024238146f88187092637d41cb82c1057238240b68df289270a2cae68df885170a4468a82c3057a124c6f9828b1be912e607191fe8927019407182911a2a0af4c9e416d82da210c9028781000a4f6403f8dff095e123ea598e0082db01940928e05001e37b407d82911a2a00340b68661231a37fc3c393d887ff18fc30d42af8b5e305a069c4a12305003e00780d302f90a162a7881a80cb01941428df5052262c2156c64b074d0a161488d1500ca07b6ae598e280cb37e476482851c0a37e40f6807701a60ffc03285410a76382c701833f013e03e2032c3ff1bf207b403b80d300ca382c19f94cd01f101966fc8065055a) (q (ReplayFast.packedGroup 6 0x1da439b48e191d25f9c47048e9afce23a41b6801b00e601c469280272fce245c4f74971891241a2470d91d11c124b682f898b125a0db4013801b214a245c03a807300e2059c4b88d4e922f09c40ac48fd9a9a353a1d4c2b72b290db648b836d11fa42a434a83a892b30ae479f436d8052006c4ac807500e2037c077836d1af925f66bd81e31a3d256603a807101de037c1ba897d11fa42a44ac807306c60ea44cc8d7b221626f24ccc8fd01da037c1408a6304f525f647e90a92db625f44759725075125f64ac88fd06c603bc06f837511ce3d6447149738a7a122a4a0c5cb0a0124ae2e581b8924f43c4831867121d923f647e891780ce24ac033897300ce256407780df00ee01d4039837506c647b44be48fda152615447e8299124e25644ce86951a2e0d8c48b9693134524c68748f6891fb23f449888fd124e256407680df04fe18e411f817f06c6108c41188a930c6648c4cc48fd928201d4c9095b9122e23f482f829d20196486c90899d2e4a298c9fc592787ba02ec1904d7d854a35f2c91c01b004e058407780df06ea019c03a992305563b92c91d92300ea01cc03882ab1e7e364c095803f0b8e217c43287b10f0e05bcc92c0cb00fd648e03b807500e647b61558f3f0b4a4102498c07300e2009c00d893092830d8c4ac493ba3da5942498c1610351249e49383a32151249e49d893101de037c1ba89271eb25c944a04f5981e203bc03b80730e721ab435f8f58b2436154854d91f11c242a4bf38526b23301dc038865109c9605e10e8250afcf01cc0389918a15342a4c8f807300e223a40d7981704d65f9ac8cd919035d647e0bf807300e2009c00d815f1a4964762db898ab23309acc0b502da05a4092854d16101de037c1ba895901da01d40398417215203bc07886bf01be0dd4c8c893b0d5a249c84a591992b203bc076841701be0dd41f69918a15325041b195129eb33d642d290a8b2330d8c8434d6d9ada36aa816c6772059644e17783ceae170184b85591185ce0f3411e873725524ffac22c6f3078e6112992c3d3080a5b34992590f8d361a841a29844add35ba4369550d8d2a199aa67c6a52a1925ee1f1897b299e5752ba3d74715c164369b88df10d353ad6029808896a72d4c75a5607ac0e07840ef8ed2ac0f003c0ee8e489c7b58849ea4e25836a4ff25adc09b2c0d2d4e71e81e303ba38924ebc9d716a62d6ac85c5f10b3558ce73f81e31fe1402680486412221560626791e0a1e7103cb19841893db117426789ec9b233a34880850921e50046ac080111b213fd610c82251fe938ce04880971c6548560499214b2131bccc83c5df0ab2119aa28d94102dd3ec634794509ce73f9473981df1f61640e2a58490b2030f541e452658a76141c2b79265015563fe2d290989be7114c90d4d159be63452b52c0932d4943a62d085a521d1486e037854b243563f635695acb1f363e43174471809a11c2c7dc6f32a1716642cb80389e9b542c7a68e1d0a1a3dd2c7cc6370ec21d5aa36c04503c251b2c7bc6a50ad25cb436c55298ec256bc32b95290ca563ceaba97a30cd163be29693e6b1db205c2ad93feb1d74ffc40b82e728320f2470992a906961cdc20b85dd0e1a448c3794f8584ea049a5fdc7270e562fea797c7470c693c96172869c9e433c8410f8219044a3e12790cf21042e08847974f219e4a3c82af0c3d505ce0c72472c8e507a14ab604e95e096c7024c9564a5b8b425942522c0e101ea161a521ca43148a296a5a9cb630c1e2d4a626c6030c023132c74c40531cf0f4c1e456978e4e5a5ac72c63d0c76401225cc4b9011160060aa8208a1c34384c009058b1c727845cd85b717453b6e76d800eae0b5c1420858e18eae41243ac58dfa31e5942c6ec095064a487ac6dd3a915c1397e04a80911cbd4afe6af92bf2fe1494e92982d0a5734ae4a4c4f678b3e16847b3517f8a6645fc29758d987ba29dac6bc55b2a9d635635288b492ab06cc4aa58cd8cca632623e8696a82f505c21058bb8d2e198a9cac7290e562c6a339c3e3272a19cac5ac23703a920464089412861f0c3c18b866928561a82c59c5690db162c65b28bd6b15b046c3ce55d58dfa57524aac955084162ae2ad8500b15308bc9534d31831234c2c52c099063549761a58414a49b108492e924cb12b47fc15a833b063560ae1ea83d924f260aac48ca1714f205345a75887ab122d2ac39c2990cc9605e00d802700e2605ab84d7bb2e1161be26898ba94cb29943e95805b00a60bac2ac7110745290e5228a42b02f05840d64a658f6a5942522d817148a2992c27d1ad2f4529161fa8a44b09b391413d8656b097047cc81583b942a29dc0a68b4cb06f0fb41f38afe961f2c3c590582ba81e0c6ac14c0ff015560761f1982eb02f0f9c1f18a52af1b1ab452a4f3784965e3276aced5123e3cda7f3cfe71fc61b248034fe78d9e1b1c7f3580d8dee2c92197c333065e40e2bfed32729655fe60ee978cafef04fcc9757ed87ea1d02be1c3f5111d31c62b5856718e1596610b9658adfb1a9cb7e5529824654a299ac2172669493e021924eaf671524c9b47b9821a1ee2bd6c189319159f6382967c89eb13d4c5257a987aa6152b5bc3db2d6d5e3e04a986ea73f08c49cf53278be24c9ab0bc3db2c2d5a3e079968ea9530af4a544d5f8a86357abb3c505324d52be09294aeaa87) (ReplayFast.packedGroup 6 0x1c347b6966aa1e30f7405d96348e5b0f7439650edaf3e5b12874d8a7263942a6314875aa14b10143b196bb2e3a1d5a836d33903a60e2437940df8c42037a476c5f911d9418e08b80c28037006cc86505f80364ab25adc01b16b5412600d98faa023006ca85500d80364c927b6c01b2a513da600d91d29eb3006cc704f4b80365c1279fc01b2bbd3ce600d97088867006c2194bcb80362f2a772c01b2ad1235600d88d49be3006c6f84e41803648326bec01b3011036600d80d88c37006c30d4d4d8036628a0e7c01b039d18ce00d86329a83006cac34d27803661aa677c01b2dcd33b600d97e099b7006cbeb4cd780365f6a669c01b2091317600d96d084cf006c1334c5380365e62628c01b26e9313e00d97509893006cb1c4c0980365b2a603c01b2d9d300600d951e9597006ca9549e980364af24dec01b292526ee00d94649353006ca3f49a38036525a4ccc01b27d925e600d940492ef006c9b8497580364dca07cc01b01f1253e00d91288073006c01c492d84965672476c01b0ec25d82475c68129ad239e9e285ea91c7006c05d94452b4e309c905821091af107c169834f2a4120762f8862102d652cc37693268f8b09acc13477987b617eca1d472d81760c7a357c1b5014a079a2b6c6ed08ce641c9c9456587b2113a1f5c6bb2cd50e562e68c48837748bcc6a416987aa6442077d2e30d390316062951b00b619a2023c727008e311a076d7a1250501d62b08634808f06ec3af870d0e3a1a0402380ed00ea05a407791310d560e545ff416983761d7c386871d0d0259acb2486ab02d20e5662186b9171106ee02381bb117103be3a587530d361a742ec80ee86db1a5ca9342a78036542cc058038837717c43b0862102d61bb4a0097fc82d7006c31094e92a520c020b4c16901da5dac604416981da2c8c0b4992f027e05aa0b4c0ed164605a40b5c0ed00ea2ddc1f086e50dba05ac1c687f710060e641558c0682d70a7455b83d5005663aa0b4c0ed18021c3403a8b770816011c39587290de20f0c1e089bb302a2ff4602857f0ad2335c66d8cef02d205ac0dd87c52a961fac67582a7065a0b72180c62128b103c62f9873681df0eec39b4047808e03c41ca966b00ea44c4206869b2daa18ba023c36d072a1ca40788c4f01da300c4bb897500ea1b743968c5301de1c4c45388ad115e1fbc3bd882927fe2b2c1b0912124e6107c2b485650ada086c12583370f321a743c682d32236011c180436d8e525cb41b643958e523144343872918a21aac40e40f18e5203c43868c5307d61aac3a6874f072a03ba1f5c07507d60bb434e43eb80361ca403a80f127fe2b2c0768c030e1a314c5c58c5118921d8431c897712ea25e436e872d11c6235c3ad862701f203ec34183610ef203bc3899477066e0fac35788a7115e1e8442187ef1052216c3e784230ade140c396869b0d3a553c28082d3006a0c040be80a50a1a334c0b3825091af1ca403a80f127fe2b2c0768c030e1a314c46b8c5091c71ca403a80f127fe2b2c0768c030e1a314c62887610c4a1d6c46bc3e10ef31b74341877881e31d8403a888701e218949c9488788161af43ab4335a4e65c8cb7e40f18e5203c462983351a2e1ca462886ab0d021ca440ec0ed18062e2c35cc72d0dc60d8cb74973087371a1c46b433580361ca40788c5312f259ac898862701f203ec68b86810e522e2c1f08c4901da300c1b1872901da300c4bb89750dca1b743968727083e208c41288070ef60e6c1cc86d30db205ac19a85410f42207415586b881e31d8439480f10e5203b460180750dba1c4c457882901de1aac3ab83e1083e0d849ff8aca81df1b7439480ed18061cb41b1947881db006c03a86dd0e5a1ca43b183d3080a4bc407680ef0c42189c312888718a6238c3ab86ab0d7a314407c868328f209e4aeb48e381da03bc31088870e5201d437798e91716314415a8c5d0d2e235e1558cec81df1ca446b888701dd237e62785af1891221e39480ed00ea10143719131166231443558b8b0d0e221c565802b2f51235e07680750c52235c45c88db873e48ea46bc01b080a4bc499293d92d8e1bbca4982ed31d1149e16989e8872b5924394836d98a603c63418c5081db01d407684052c9222e2077cc4f189216bc62940ed80ea1014b24872901be5da462940dfad761bb42f889a880ef18843b0865680eb1cac5e94073af72084a038c7292265019e1e281d480530484afe40279eda349a00dc01b0a4e0db403a807300e200a41cf802711c65b6c46d80670b4a3ce46a782c70d2a3d2a033c01b0a4e01dc03a80712022366c163869520d9009e1b6852700520e7c49680268053647c29380ef22c203c435f80272fce01d447588e711b650f2013c36d0a4e1d9c013894f0e41006e293801b004e45849fc40278a4e0db41cf839480370db4293876701da037c03a8027003600a44de839f00ce0a944cc83d914c617dcc34815911da02fc0078d4111ae268c46f88db323239026a0d05f214926f61b689bd04e2149c8d097e700e601c4013801b02b234944d149bd8a4e4684bf3807300e227bc4d1c5270d2a5b6a4cecd9d2b7e362a470c2ab0d0e49b2293c99d11c2149a4ccc01b00520a948ca836c93171ca492b49179dca350469d42598ea61a6a129c2590196094a470c36d11c20e94a9a801b004e0584474c5f907b6)))) (q (q (ReplayFast.packedGroup 6 0x2de65bc83f507da2f0a5bccb6707ce2de282ed4a72c4d2fde5fb90e50956438a5fbc4a5096e439a5f9c0f72c992f1e337866d20b92eee5fb8c3107c62eea5bec0e301ca1afa5b5cbf316fa0fd45b58bc68eff1c9c3bf4c15982a41ba87ec7270e52323a87bd69d313a43f425590f6b13b12dc2529104892b118c24a94a0a8e7627418c4c299852445ea3983e707da2da261dd1171875633e31b865a93eb09144fa56138d761d6a4c7c98f134157461138fb6a4c3183c62d4cb1a4c2453426f4c15982a32c43008ca6a0df305465b4f5fa15641c415b90349e2b13dc3504f0b9ebe42cc1cb90549dab197432b81251d7f154c2c14eb3814a584a4e5c3f513953756c8f8d18830f3b540c681871d65316662c84c9097a130c6ea4dafa0de57446d7497d92fa36326ecc4bf1a31272615589c88953348468c84a91c5e003c6ec81df1d7d3b46aa794a09d9f3c54c678f0a9bb33b3c2548ed09a6f34dc15b8d3898b3316425f84b71bcd31666ec84c521f930ee61d856918b1247e48f8d5cb23f2d4c15c8decb23b460ca47869ab2330ad4c09869cb1c363846ca59178696111ac88c18b1e8136666cd84a51b316436c86866f0ce24332c86d0510cda416ac83d0d92182143473f58fbb1f6367425f9066b1f7131425b8d98b1d7008c24d58e1a0a212bc82a58d582425f3ac5cc34505e162c60b6869ca3e303fc8f842f9a01e394417c9038b15362a46ce84ab1b3562a625984c520d1316e85a8f61072e415a62ace3f0891313607180f304f9312e6258c55189a316ac51c10504ad36be8378daea05f12fc259909f058640baad4c751089535e6ad48d78b0d7047c046585ba6ba523cb35585582461612b3dd67b0e25611e4bc921caff35e9cbfc9246a9ab027404c94d4b03b17c498640778be201dac05d3d11b292b4e2d98ad2b0130f8c92457ff965e16cc5a2565bacb63192bf3d6a715cd5f86084807eafb74f449e68320afaf2d142d78b48a80f0f8cc0e81dd280d5ee6c0f84e0af333004334579586c649c2504ca1f0ad2282255ec35d15795d86c9380290e592ca61558b28aea31bb4ad7574f857a3f7ab36c2bd210d57ce08692ac938359b44e0539981fa4e620e4c02d0391188e2f886229a471d84691546d820651b24bdc6fd12f5551607e95f287ff14fc1ff536f821a4dba458c105116146de3b491b680cf08d403347c58bf21f1227ac5f309e94e7e091939e9c67024c71948bf8e0a22fa772c72b2a893b5e76b869c907f07fc41f43bf877e3b9275bc06f1d6d5c760359794ad8303ccb60539980924e6243bc22310ed4d3e01f934e91ab027446a524183224902b84c10b322d07b610e81ec87ff08741ff41cfb172073a9b7c53d26dd545e04b97fea5931caca8b4d4dadd22b92677d2c91a9928f6b668cee9383270451e57058ace4482b7cd0c12196128c86c56e9959216e4570565facbe29ca2dbc9eb0b6e2f82b73cc4f0cb15b6e62385b3190d543e4578829115a1dec1b0950f2df926a6206840b13515b46c5495aead9f09c42fc97c1026e611ab65c3f516310dde1898376ad8f05ec970822d0891587e2c6860f2a8938fe0d78e3f325d4b462f892d0a4bf1da492f54f98ed209dca825015973e16bc5cd4f7f84ee06c271fc1b1026a06ba603c235255107360e68c070bd61bc480a4c07839a17b20e4c3d5006a007c6778c0705be072407c4bcda9f22f326f6d85b186638fc7bf4c159bda180cb0f4bdf982a0f8c5ef462384ca188a95ec3d3257952cea598318ad8b045418e56bf836a0eda836c23720d95af608c9660ac831bec39f5639aa6e120aa1bc3d3286d58d607996beabfb09ec32d55dfad3e4d7c3aa55d788f6198aadfc69d0d421aec280431788fa555c18b8deeab7333b413c83d90895565602d805f0425561e1338212a71b02ec9c655698d4e1a9456b555fa022179aaa5c4490cae25d432e413b827653d2217c0e301ee1612212c425085d188e3118658aa6b03948ae552ba99a1a046008662aa5354a42d7952aa5d747fc9759524aa571a2464855298d12320aa8fcbe10b5e2f92a85cc950b5e321a157c2af1835091612682450496287a92ec23524b952ceb30831c851f0a3c33254a781ca03d413f5497990616dc50954938be21cdaa3fc01f0181519690e80c1308d51660d581af00a65902a23c1ab035e055c044543d87b6557aa02c0e12df14fe622e9554a743274c2db8b44943b4e840d745bda7f232942de8a1ca7f316bcba753ed9f1e0c129ecc23d01f14f162b0833f01f14f0e35494a682d717c40b553938be2197432b8623129d4dd6922944724e13db63b08f6ca6e71a94af4537188ae486a992c61f09fa179a893c727224d4c7609b815aa57b314467748e38bf6238a956c1812d7949f62fb865ca4db13fc34d4c4b98aa180c3078c4aa41b0f74905c0bb0bf6083a8adc149036637fa867c1b5116a48bc44d4bcb8bee60ca5e0c27129c62f2caa14b6596ca2ddc5b2927d17812d96c5883e316ca2e32691c6271a4507960f285d49edb3db43aa50bb81c64f0a73cc0e322b509ee07280f504f539d60df8cec9a5b049c66d4d2ba19e34ac28385051ce934ae85d850d1cf1009e0138d2d0a0a143469550cf9cf6433c28490bca3db533466d51d38eae0cfc225407380e60842877c75921de1d5a899c809308d44a6a239272a217) (q (ReplayFast.packedGroup 6 0xb840158665323217e4a9795390746098c26d8ed12556558a145ca370d1e1c040a083dd2af21c4c452912514d222bc41498b70a261c44c8c84410ed63c4c0a4828b047e5674157428b8bea0f746ff828b2dbe07140e080b532923c949364441805619a4332868f0e020f74abc8713114e20342fa9617232e455c220950b2a3e58c48ad889a8883110c220956294d305041ee9579316e17d4388952f2a720e8cbb986650cd2646401582631802136c77a94970c9a2f0a51bc71102822134289870129e25d1a426c665323223a41d1995b0d2d144e426866908d21c0434785130e220e8c33299190cd205042fc8a3707ba00aca9c85d304c6135c26d9563303200a403d869b0cb6610c107426388225f6c1314a378e220e8cc8c995b2ffd213633484690e02050434788e90a272ce45a494e5115a1dec453884d0a25230e1558c98839f09dc32d4141839e199433490fd09b6135c34781412dda2e3c5cf86a50ad26514a3b8ce3058632fa0a0c1cf02821a3c4614a358d4e1a9454e48c38dea2e84b768b8f2baa1a9445493732c06539c5ce8ba501be2da20e7c8c30d1e19a40e7947b146a29a4ca24a358d4a596a0e7ca3715a2230c34787010e26229c3fc90fd02826514b0187290cd211e423f8a352fce29a41e98ac7080a073a534c72b2a3d28de34787010e26229c33486f5146e51ec5b086a5167128de461868f0e021c4c453884d0cd211a45458a8d16922ce451b85691d8d230e34787010e2619a487e847f0282230c96883d928f651cccaf82d314d21a9438988a90dea495c9b98b8094d3229c4068c6317b2591c53452d191861a3c332866921fa135c0a08ad10e021c4c45387f924ae580c39497e7146a17c43109420946b5a9c56f48c38d1e1c0438988a7101a19a487e847f02821bd446183d928f651cccaf82d3272a28d43d24b619d7a2c5a51ac6a5146a2c54b5f8b3a918705043478a8b1186495cb0187290e562d849688b2091872a2c0a0868f0e26229c37a88c30f494c9e13b844a9187230c3948b46a49b31acc328bd8a3a31a94c594d55823a0c82545c6a50d4e2a2a461c07704ee4e8240ec26104e665520a0c7110cd21994c6481408b6f13e4ad585f3102e52842b080f511cd16ce1ea82e71dad096e27c95ab0fb20b9401c901127d250040a18d5482830504334881d28f61044332868f0e220e8cc8c825b09b6098e61497b484b71c441d185b3309e22e42df976b2db64934461823f0bfe5d7c0d8416b96d62d942448bcc828319a440e947b299a1a3c87e847f02825bb438988af1052096c34e94730d7a1aec0b5951f055e602480a416b8e6a098c0b5425b85a60b84172901104b660742f8876102d64c9c13141418cd23b04169881d28f6050412dd1d106c60aba0a0c68f0e22207487e96ed0e26229c4358669299a3b041728c0105c21994c8c83a308f2136c26b947b0ec25da42ff86272c26103c63a97b502821bcc09f81ad04b6638c1f185b68283162c0a08d25035a2714bb797df0b6d5da632d86532ce200a4b82c735064151eec4f805d1c0d43f633290218e221a5a569d021209a0adc8434ac7870e51ea4d6c1b1035a08b40be498bb17e046c0d5481d8d1e20744c599632db226b487e9256935b5b6438988a5224a1a9c4d6498b903a5b64347898b0e2622b43bd9704903b19a4347881d08fa1c4445c87610bee5bb4bb58713115a22bc3bd88292eee5db240ec7111316207445c498b8e220e8cc8c995a903b1a3c3b0881d158e5bb44c59768958f1a9c3528ad3158d658e2f9917f89f256aca508b7d0aaa45fa4d6ca9f15762b8c4d68ae6ae0b2b44b0197048a27144c4ec8a54aee70b942e954978e2216dca4b825b13e25dcab82cc2115ce31acb828c46b2c30ba495e547bb23251eacafc769292565769b0869ab2b7199433484db06de558acaccc69014a2b92bdad7b520413bde1138ef68b672dac2d98b649893312429b5957a5021392caad4cd3291654e98791a3063945ae96e95bd0cb92a1602b916b150965462aa85530eb5653e69495fab29b65243ad4d899e9236246cd594386c6650a1a6c40b05da0d32ca5c4f301f151e63539478a4db17d49369578b2931af435d80f8a4db0a9c3a3926cb28f116c90d437780b60dda568c6a70d4a2b42ca2d6ed24ad650e1ae8ac2b2830b4cc9ec4e90d41346e1b18d1ab2770da421e9939929e1972c9bc4f90be617ac3a395aab19b633433451cb87c6472ac9ac17d035151e61ae94789a5b1d8c696844ab2671a9c3528ad8b2635a3ca4357158d4e5c52c96d6650a6961366428c8d136e324abbac4810cd105ae3b0816b0c4201dc376984d045617a2a53d77522b9098e39994a704c564ae350869b0d7a521a760d5bf08be1a82717ce2f1d82003ac91c7450d356486c088754b23f0bc48d980f301ee1af4c7c875cb13b075411a82370eb1474680a82af23a2547ac3cc4fb2f731aec34d56bf87025afa76ccedb1db1257e957895eac271d34c08869aa7271404c209612a4db1a7404e926d0071098e07c826327255a762b094a097775ee42974b818e562f8a5b7cbbb16de2e02b26c47b00713aae75580f8a0df04948374f4d8792383420b40279d9e009c0c18f4c9c1b0f2411a83ce9a3b03dc8ff491f9c1a060c68e4187830e247c6a454a78e6a1cccc3c506faf420dca5e1d6d72c31) (ReplayFast.packedGroup 6 0x429e08d9156a07b20a440088132ff139aebe38b229c2b0a8c15080389bc3597c53b45bd8b7a326a6e7ce15072e39421e8cc0907a136b66d68dcf1bc20afc6cd4dcf859239aa6d6d0a71b5a0b048204d979b9e365c16482c12079365e6d482bf1b2d577e08a9660a71f01bc04b8543243d0a463b38290985f17c4c67424d89b65f42122c17f049a09141238c2ea6eb05ec0bc80e1271d4c5ec0993169b5f31649a38dae9aff0f543b184051afe49928edd1db09f2309cbb6517f8be616dc8bf5177aebe149c897501d86c64dd20e6c3d70bea13e480e81cd229645da890c6a124da521a6d2d12129c2446a2b8c29d259114c623e866929421a8434d80e50ae2539c298805b1b49571e15c82b71b7a4f348455597a30661748f0852ea83300ac709c3d5299e4ffc173960d1e2a28f4604834b2832384c7a691232b35564e14c92c8aaef1a9c897971529c30a64a7050e9a1d2125a32ac6f70ca950b69d897592945454e02d942d22951ede28691530f6d4ec629d850523150f0e1e1945c9ecf20aca514f3d8f6220dc2d485492aee0d9a753c04300fe62040828fd89d4b5c0c8c24d4b8a3a1cda4e6c35d06c627324acc9591a96571c15b8d890b4a353a6a5cf4905860af4acb4d35845e08c4b244c3998722df4b0a86be83170644ac9818b1d4d34c67528d31030a063c6a54d319d4a34c469a4d5186c60d7455d49f3944227941f689f29a774ec4aef49599a76169479e89591aa13d46c7f8f5092633d9c4985965ac9244c43139948b2c70b8418f4abd86c62af298bd131262e59aa6d5d02f1a7612946d552ab81ee4aaacadc2ab145927264e489c2abfb4d7424e985d2bf9612e046984b0236609abbbc2132eee0842a4ad49501e6499aca5cd8d1aba06140c88d51057e353a6aec18503223572c9bc2b52b9a0c6ac64d6650a0135569878d55011962de04697f3823e5fcaa49c7652256524ca938ed12a161a6c936827b2992196ac59cc591ba21c6480058a7867a44c2c52c4b3313f12ac6d84d3b9b1240621d4c07d31520ea469d81851ea561f61a398132261009e0138c369a330aac0b38ea6895f346476184af1a416076034806f1b79581e2a6854b2191575e9ae948f0ea953262aa86bea98b1cc4a62540fa0a2152482b5005b1221ab496f432d80da0cb27f3d40f24f20c727f2cfe7200a402c3658fe4a9635a7c34d432d85120cb479d4c53806a02eca588c5290fb575c43e981c9317613c4c54f8d9c5e34842518ec3ac0e3e34b0394c91d85481e9038448b03b5eec01c82a30cc95ffe1508668ad8b5b14a5953738abe4dcabf3d3d10a615f7e2f9964aaeef08aca4a547d8e0651f2bb9c75f22715dbe8b7931a9e271a14789576d8cd213e4c95576b8d4e2a522efc5df0c5d11169148444aed3016cb4256ffa9ae1b4437186dd2dfd531e35386870d5a531abafc6a7298f531cb8c573d8dee2cbab6dc5571e7d5b3e1868534ad9313fca8582a6a40f481c22356bf94aa3032779c0b3024d3b6e0078edb05f63bca876d1d921d95a762b48b40930b06d44c2564789ee309aa81d5032df943ae1ed826921d51dde02d87769ae31cc46b851b189f246c42b894a0ac630b9415355d1823e14da4c5c98b035956e689e8530ab0f0274c52555f85ca1cb28bbd1770d361a84058905eaa175a7434d54f189ee00e203ad1db07ae01d28edc5fb07ae1cdc0e39936854f17d477a82a68af315e48ed54e789e61554c684f23a9ce574479154e7843e088c7b04d7f9afe57829b1d3630d3a0bbc01c50eb82ae5cf2748c69d0d360bb4ca540758bf613e4ad5901d039a01d2221d4e718b905debcf8177071240ca145c4430516202272cce590cee3a42830d0eb0cee41824d4c3d505ce381c05c80b31e2a02646048a3d1c1a26a4ca484f30d3d3d361738f4ca9cf0bbc51e54e38ed20f4c89554df90564c52a67c4f9102d525e01a81d2a8ff0b4c35048bfa24a200c45f51af856e46baa32c7270ee5500627e869aa7430deca7d839d029261f29b9d3d527ce1382994c11f0b05238e1ee88e28c471da431150cf8e56433a992c70526514b4606e95b8a1e35b24ac34c538bf643c241fc269107d091620d824481df0f0407746b98d0e1ae2153cc53054d485610f9214a4db03dca5043bf81360efa932c2e72f525762926d3131c0e585c04c8d7f31da3142755d4e30bf24c947554e758b5e2d626bfc2e7102e35fc9ff855b1ce9456e17398b0a23f1b8488f8894a2671b9488fc7f92d593c4e35694ce9dbf0d741824ec787b60a44a6f844699c7629cb324c538136027c2f54bf587b655e25c0d2e71dbd2d861ee9578958f314caaf4a698206499251bc6a70d4a2ae2464c6a518c921367a48d891b0d144e33484db0cc90a2ea3f828a888709c42fc83db28c9110663a98f2851709c42fc96cf2265098e23f847918b905060a0828b202905060a087110886098c2204443828211041ee953914d2232445496d929c911060a0871110990e061c083b6855f149cc32428b851628dc0a083dd0a261c0434787110cd200ac76b82d304c6110438988a7101a547c88f82ae88830f743348ed705a600ac38094e5114e1fe440684430ec6547c395924727ea4d3492a814903660f8435284412f6209a450244438e025394453880d17ea4954352924c88830f7410483090895098e1ee86691dae))) (q (ReplayFast.packedGroup 6 0x49481d832b023e365403481191ca200f404881231faa03ec25f94610f02313c82b854d043a210a627c125023e046472881231faa3d348278d95007a12fca308785032601a481d80e5189e3e540ef821727325534829854b20a2118cc378496989f1e0c3c687811e9a413c092903b0656047c6ca80690232394401e809102463f5407d8c4f2e12210c82682191e8204f4055850920a6178cbf481d903b655141e29038815702ac05482f703b6526c81c4c4f81c2038c06e854b0a8e4144829953f0bc6313c8cd4f4d824a40ec195811f1b2a01a408c8e51007a02440918fd501f618c4828854b096651843c0884304323d0408f812301c257027a5c17f1b12518a76fd44f1e813b46a318e1b831a36268ec8ee69af31d7c386966b26fa1d5a697c7cf020e19047b54d2b8ebe551a62dc4f92b56542ca5085eb0aaa386c39b4c53a3be4fac2cd4c278e120fb435696b2980713e48904a0384220b4cb1f4169838e0b9c0b448d787c6235a4fad7ff2f761a54b78497987ba0c8418c80b52c61238e20f97230da921f605b84810a691d163e387d905ca507c240901084f727ec533814d165d051e13d92ed16b64ba40a34245848a27d238bc9bb20be63e238ad9550d7d01ce1ee8073288a482c09b871680e721f42fd83dd0e6e01cc38b8c750e2a174c3a2869c8e2b01cc38b897918ea05542fd83dd0e6e238c33187151a29238e039871710fa055460183a1060e520c0198661056247da38bc7172c1a533470a955f00711c5e23d964680e725e4015807318a6238a039c3dd0bf602ec108822b299a25e4b068737005621f438b876b04b601cca2e81450de61d14c91952509e6099c68a4979a99a17ec1ee873710fa02eca9c86510ba6548c17089788e2f0f742fd80bb0422533439b887d14c64bf45019761027a05140a198ad0de61c5c0d6923a980721f4bb048e390fa00d4011847b2dba0a04079815f11c5280e43e8e152ec121f62fd919701760f7439b94cd1406199443e97b7087609b412e952105c203e4279952329921a6a501d60d299a0f745019445241604dc601872d0cd20b94b264c03a99a1984b238e14940717ec21d826d04ba649ca90866105c2309c72095a690fb09a443e49ffaf4252ca0b4c1692bcd27e61eb953893bb0f843ac87570bfe1aac8e4841d0da9255639883dd015e620cb6f48d792aa052492387f70ff248bc41088d7269925562fd80bb07ba5114108823f12a915c635385708767180c0da83b2877f0f642d382e727fe205cbd48f150dde0f34a2b855b1a82453c1df498b87b20b9c9ff88172f5257ec2ad8b7d229e52ca351c6a72d4e0a743fe87f11dbd1136169993d0ba908be3939694833b041499941758cb606740ba819b304105d6c5281750eca06743298b7d0f3a17dc2fc822f131619a2117cb7d011906760ba948f1af205d43b28721314a194c39a85f90bee17c4a4786ef0d4608bc226819d229e2df432d8c3d13f209dc218815d1a4a280c4ee926113fd27e619f938917e63d34b08444d86920cd615a98b0845f196c116962902f605f413b801f006a46b4a1a8f4b1ba22d9461e90b50b3e42c20cec1752ac605d48d0948f0cc2374461e98a502ea46843b287210dde1bb4340948f0ca617dc2fc87350cb608fc355822f089a24c40ce8b65066a0f241738acf07530fb454d422fabbe08bcc4b834b082e09dc0ae86611a4a34ac4fc419d8bf211345bb8c0318b505d6a4798a50eca194c2f885f70bf21cd432d94ab02ea57acc098ed131621a640ce815d26020ea461e89592bbe198401389fa8753196c98085f902ba37443308959075262a44f182ab1435067632d87650ca61cd42fc85f70be26294a55948f02ea57ac768981304ee06746c48d2e9da303dc93683451da21404b6291df0cd136266e896710cc20c846c44d2fb14a1d94329948f0cb652acc588d2f04ee105c0ce81750d0217dc11f86ab2e7a30f44988b6505ce2ffccbb8335306905d63b286530be217dc2fc87350cb6223438e86632a4e30f4377984f235a5bc4768926d02ea47fc07a9869292609dc5f994352c21524e61e8663292610f46c68c3f31224b7c3078b8905561a1c83a54ab823652aacbbc047047e563ac52c65b2c92458421694711a6a09d4caa4d8992b2361c6c48abd31492c0e5818b36ac232d94498548196820a7456c450b8b3e142a897d0d92902434c5348e7e93bf27942b489de9417282c2b48a208a171294b8f883d10ca171a16ac5e330210a6e3c8850b0a8a025c07f93e101b6093c14d82d506a644ba9ecc55327b13b6eb088577294d247e48f8ed99db63b629c0c095270165d63e887bf025e06e4cb9c5cb0c5965c62e68876b2df077c73f596d84da03e2cb5d50b0bcd65a6aca82a4ac374a84b0d5967adde0502c7fc3db0ec644d2bfec23d13755c6635397189807302c2ff860f180617c48bf97fcaff34a1c108568badde3172a3dc72f2d16495a8e1d1c3248d461eb0683d505ce4ffc40b8f15312e28f22d9c02b05ce19a42d987d928f5223e3838399230e223abecc40507a65d62be3c2ab2ed95e161ea9758aedb5a9c1ad9784aeb300ac93257038d0e0d7415597852d4d5a4e343975ea8f31bdc75e511f8d4e51e488f9718acbf1a3ca3c56158d1e530a9bbc3632d254066bb193769b0f5f6426284ab1b0d36066c084b32031) (q (ReplayFast.packedGroup 6 0x4d2c9d8820125d91ede82985cb0a76537ca514255989e415412a9051023a40ec36586cf20b6416426a948e84ab044c728809102363f5408e903b0016313c82a80fb1da2413c3db85030a0e414c22f984105aa172c7ca81df042e0954b8981b91dce04a40978f41032e4a4212ac53d00de19043e187bd01b61f3c1ac82548f6f313c82a853d02363f540898e5100164df4070936f10ae215490c88450f1a080477387b7000e122c2d28f41032e47623dbc1131ca2046c7ea82011dce03ec07080a90f6e076c7a5c1df0b96459c7ca4ed182363f540898e51189e415407d850d00924dbc42b8855243220c43c697f51e6202a47a08ee703b65522534cf951147610c82947b781f6038410080a91abe4bb230cc1151faa045c81d81131b2a313c82a90510a7a01bc9be80fb008601fc3c0878510561b2c82d9361209a086cc8a97670c3240e2287c6cf2075002e627905520ae18ec0054351989e4154033c6cf20b1002e627905520ae4df4005905100ce39442878fd5023604846ca903b007a1edc829938906a229a23dbc11b1b2a048481d87b7189e415429f937d01f63b442b788550f1a49844514ed1824240ec08d8d95012201bc62790550a7e4df407d80e10a1a1a648279039064a3b443f492270fd61e143cc95412e9a088c7a0817f2f3a3e52768d455201e1984a544e1ba3de3d02287c7b7012201bc62790550a7e4df407d821d0a1e07b490f879910a6386c913856f1b2a141c286811d20a6413c81d86cf1da24162287c7b7189e415429f937d0a1e365408e903b06520c9482690391e96215c42a9219108a1a6482984570a0e5fc491984ed0b523e542e58f41078a07627a5d37d189e415407d856f0a0e186634c90528a1f08743db86ab189e415429f937d01f603946738ce91c36215c43c856f0a06141c287850d20a6413caa786990b960cbc30c97550c2d386e03c823f26fa038470d47b7989e415429f937d01f61edc82984570a0e4e2a3dbd05b1e9640ec08e812100de1edc7b54e1b8f0a3d323dbcf4b207604847ea821d023a365462790550a7e4df407d80e50d621ad43db904f1c36215c43c856f0c32140c9cec5cb2a9d386e9be80e124321e14bd9974d1e8205fc70d4f6b9faa0244627905526fa03840f687811ed53d2e62786cb20a9019e005905120ae019c7a5520b8d96416a7a5d05302263654627905520ae482c7a5904ea4174ec442a88452ecd3d2e8298457022a3f5410e8117207601bc62790550a7e4df407d8f4b2072637490c859f09153d2e08b81132ac60c34330977080cf04547ea821d022e40ec0378c4f20aa14fc07d80670f0a63743658f4a80cf04547ea821d022e40ec0378c4f20aa14fc07d80670d96416c34c903931ba4e7490c920aa73b04547ea81131b2a4df40039460a4174df46279055022e40ec365905b0a7e03ec2b78503022a3f5410e81131b2a0394070848b0b523d0434c8b7d20721ce4bc7887b0c32172cc2b850080cf04547ea81131b2a01bc62790550a7e4df407d8853283e045c905400ba0ae019c005520ba0760cac1928f4ba416416a033c06713db607c8294067989e415429f937d01c24e7442b88550f0a21143c680672076045c090811d1ca23f546ca850704023d2cba64067989e4154194832b064a413482d903928ae3944033904f05ae52a44f68d9480cf528c9a585cb0b9a076c0338f94a8af0d3c08991f720b6313c82a82d72ece413a9ced37d189e415407d856f0a0e1414728904f022e40ec195939c8017313c82a9057001639440898117022a365481d94570d961b3cc0f905b20b2414c16b93b1209d515e6ca80691faa313c82a853f26fa03ec429941f81562d8c0bf946327bf5e7c7ca40ab80d2215c429878503da000c03f400b989e415482b853f26fa03ec048800b1e8201ac11388430f42214c43f856f0a06141c829914d0b96168430b400b8122313c82a90570a7e03ec07280e301ba002c7ea811b3252365481d806927be2d8c30e8f95015641329cec6cf20b60b5c82c40ab827a365401e903b26fa313c82a80fb2952507cba687830f1a02ac365939ca83f05fcbcf53dfa6fa313c82a80fb10a615bc36594a9273b143482d82d7209d4e266ca803d00d240ec0488c4f20aa14fc9be80fb01c6141c534856f05e60bdc429956320722d8c30e94871f2a0f14826400b8122313c82a90570a7e4e2441581ed00164e74829850709dd4e760348d952306020c9ba5389a6fa313c82a80fb0f02214c2b7850d0a0e413c8299183099e365401e939ca6fb313c82a80e5094212dc255904f26464142976cee71e4f3c9c82951f583c647d4bf151218d9640ea768c69920721984a2a900e9bf30d6412b4c4f81f6046408f8e511b2a00f4627905b1da237e4264807e9bf3313c82d811f1b2a37e4264c4bf099212cc827905905ae4142793c1db03be3e5409b8f269bf3049481d81191ca2047c6ca8c4f20b63b4489092e919ce33a48fb85630d0237e2974d27f24c30bdc905c69920714486829920b22424142905c781106e313c82d811f1b2a01a408c8e510122048c7ea81252076150cbf897090b3e41349b09056a243414c3c1878d189e416c08f8d9502323944092903b29520b5c890904e9da3047c6ca81231faa0384768512186ba4f7a7b5cd951faa3d36ba68ed182fe3b42627cf4d209e) (ReplayFast.packedGroup 6 0x41343da83f902e121fe0ed81f11146394243dc10d030221ec43f88590fae15bca31938690f341543db90570a7e18ec0c080031ed63d042d092d7044e3e540f491510456172c13e8617034221e46ca878531014b5e3db905720aa3dac7a085a10c76060452d918d0f0e62048f9cd95034228627b5c003032a08b4042827d1ed636523dbc7b71faa4a0428584690f6e3f5482a8d9509c23dac8b7935e8f6f1edc7a0823b26d51ede82a8641021a142c25091f327364b5c7ca8137046e57b43db81d2a5af060497b90550c825964728810d1b9a47cc9cd850b25ae3654250949310ae4dbc2b790510a82135482d917b278d524e00191f303024bdc82a86412cb2394404c810d1b9a4b5c6ca850b24325fd482884d520b24f1c4bb8cd2a78f11a4826841d207648a433552f7a0aa47cc9cd850b25ae3654320810d09421f4c3e887d724321e3442d97f50ade41442a0853b09aa416c82990590d9e40ec41d92a105e64f1c72895f1318547ce96b8d9525ee086482a86410302076c9a187d30fa248643da87bf0f1a5fd49a590511ca215740f88f95025e65d48fd81b7309245842e5862f047a41348f983e318494b5e10c90550c82043428584a10302000c021988100161e1c3c4841b0faa216c9c381db2736462c2a0836320b64b5c81d546383b64e6aa2bd8df1131511e086863f1e7a1f3c9c3539b8006140c286913b1ca1496e92d8dc29ed706040ed81fb1ed54cf641597669da341448c18ed09ed74e6c7284eb586460d641ba903a8a1722e47b5904f00064584285923b288e415475a862d0b9606046ca98810f0220aca5190530ab24bccb6b86348a17142c82b4c4b9d6a3652285d1610e223dac8278c4b0a163f52625d19123de36547a084bf0b4230f2285cf6b209e0604001863d0a1641448c1905308aa1514a2b8d95008612fc082807f18961e042e5882b2c9e13b482a85032679515e91d8f6b209e065c89e8f4120aa168425b8c3c9ed7000c03091e120a2515c82b859f1ed5515e45c923b23c24144a239055095630f42d28f41032a3f543208c40a88f45842a993bb25e608eca2c541fabee3e529c5c1810a52146c7288ea720a547f68fe97f09ed730f42598f6aa713018409b9389288e057a9c4c06102b662fc0d7537d8b424d5482b5361800612dc262904f1b2a01840445353830255640b9918d1faa59448a88f94a527169494981971e814a4e2cf85a520ae4a4c7a051a78c8218ec7ea91a720ad4bde001922aa5db620428284552b414ade2cf8c3ca4a3134c6ca5201800647662a78584a28b45147285109b12617127b5c0891b293c9e0cb91429d4f12cc0c84d9faca23e52697c4b30b4a0646967974c8307169461e418183023f540c18190916318c48284183916241540c08fd50306192c82b817f2286413c69784dd09a64164828971f107220bc94094831dce5f948074c4fa5023f520c1c1811faa060c9408ee683df0d1481c4183916241540bf9143209e06047ea8003030a3d04116916d189e1cc42fd85f503de3e540c19053085e39020c1c1831ca2142463197b10b9a31a482b91810e41313e0bf814903023f540c28f4122da000c116910903065e7c108418383023f549008182932b265491048b1916205fc98788b103023f540c1c1831b3e3b9a0c1c17f03023f546ca8183189d367e0bf92f699a71b1c82d48b19162413c0c08fd502fe000c462819183223652627d3011e8122c60bf80031162128425d808d1b2922c64588d9503023f540c8c1911dce47bcc8848b19ca222c400e805500a63b9c62790170a1a01240c08fd5031a334c6c4c83108e934be0bf89bc99a7143408181811faa05fc3c78857269615bc0ed81e10c72367c7ca4c4f82fe000c04684d521ea4142458c17f189d06362a0853f20b6334c82b418182fe000c0c68d9511623d040c0922b1dcd313e00191f88f2b14343ca48b19162063c77349bd80060232458c18d1b2a000c042418d80f208fc0c68ee724a2518a451c50d2e824d2a30cc06f20a10d46029816084ab04bc7a041738b4a22c2033d3351f29002e3208193256e5182001c3511ca2313c82a81172076482c627905500ce414429e83511ca209546ca81151faa045c81d800b26fa05cca3080031146186482648a3832601a410d97091a5d05ce627905506a2394412a8d95022a3f540c98641022e40ec00580fb0f0e1f5430c817320991866072935280cf186482783511ca2313c82a81172076039422e8497099a019a30cc2551b2a0d4472881151faa064c62790550c82002c9be86191d4e1e2442d93b120a6118c9af435184aa36540708d8906a2413c79380dd01ca002c07188a31faa26f481d82551b2a4df462790552e9a49fc3c082f7105640e4365905b0d323b46bb3905286a33c9c06e80e50016038c4518fd5137a40ec12a8d9526fa3b4493f82fb201e19841a84f4d8a76414a6c4c17f322206446c44ed184aa36540bf991103223b447734f278016313c82a850d209e037407280e311463f544de903b04aa3654a5486612ac53b4607091d8914709546ca803d00164df462790550c8251840c987830f0e1e243c687d510b659647ca8ed1209e3c9c281850711453c9e9be8c4f20aa03ec0708201015215bc773853b1e4d3b4612a8d95007a4df4a30878910b61e0c3c68c4f20aa190400580e10a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48643da8f3d28a6594482b905b1f2a07cc9b287471a95033e285800b030212840ca81db14d2140c0ad851f1ca202ac82780491a6636542699051000602147a085a5019e03fcaae8fd5107a07a48c68d9e9a675d3407e939694d3002c900815a92775f5c5a6419582b6002c00181950a3e44ea0cac1951b2a142c00584dd0156198a237c7cf1bf106562858e510016056c2a781950a1612840c0800b02b6153c00185850a0649fc17992cc832b128472881812e9a1e0c3c68003201e1614281927f22ca0bcc17c903b254227a20adc0ab209e000c0ad80851b2a010c28584a1032a11bc728893b28c205c40fd8fd4927711bc728800302b602146ca80ab209e414c22a87810f0e20ac3ea893b047608b411990571faa3e54bf5923303b6140c89d493b8f0211bc728815b09260654a6680030016056c04280ab0a16138c2a880f9064611bc72891bd1b2a01a4829904f03b607ec10281f11faa1cdc7ca8105249e085c9f790571e5e416a249c135318511be001815b010a02ac2858d95209e414c22a84a1030203f428495a2832b000c0ad80851b2a02ac827905308aa002c28584a1030213448288543032a3944ba6850903221e042cf882b20ae13b42a9823b27790656829850b0016134482885430156413c001815b010a36540218069012e128404c819503b607ec0f88fd51f2a0414a30924f042e1e0482b88430aa608ec1ffc32301f1065602c92a302b7414c055904f0016142c250818100063d040ca84d109ba41446ca85a50086056c0c897f11ca220f4420913b231a1e24281965128c24afc7ca8fd50b9608ac2494195832a014c02f8dc2832b3d04055800b0a1606542d085a520ae4144269976f1b2a414c055904f001606040ed93991ca246f40fd81f1035e34548cc97010e4506567a090530156413c005850b094206040ca84d320a25fc441c883d0f1a4634b288f9507fe076c0f481f11faa394402480ff29590ffe0c0850b0942002c26990512fe220f48c696511f2a02ac827931d03423f5410c816f000a0ffc281850927aa39421ffc50b09425fc441c882f0156413c22a846e832b3d04829850b094206046ca815b02e21e043d89651283d05c66ca81812e9a47dc6e192291ca1056e055904f0086142c250818103b64e6472881fb03e23f547ca893b28c102ae005850b0942060426c84cb1b2a41440558f410b4a056c82981912fe2394441e96e3231a07c46cf415b9b2a41447a085a527164802055c00b000602ac28d91d88157414c285800b14d204d4265905109b2365403084a1030202acb71815b1ca206442cf81708157142c0058a691faa132c828905309b2365425081db251202ac0b8cbc320ad02ae2cf91fd2fd5002e82a8171209e018405586411faa06547a09055015619047ea800b20ae05c4827850b094206041ff90510b4a34cc26d8d9526a655642e5918d2ca23e542f19053257e064428191449a670ffc285905501561904cab8fd490b3158407c43ff82e2413c00583ff20ad02ae0b8904f20aa142c0558a691e82216429e853b20a2414c266809f20b206342874a6980c2065609a819490b3002c82b8171209e29a42d2885894d302ac0b8904f00c234cc8288a69043e3e540f495f69d6b141c7284d338016415c1188171209e018482a850b0302000c22e84cf0aba3654a66810901f20c8c6998f95026e07a49e4956732c200e2534d0550a1612840c0800110f61e0453497e11b2929a694080ab82e2413c82a850b094206040018fd5021a02ac26784db010a414482c8f410b4a14f43dc8219064621ec3e78dcd0d9e106c43fd56f207521ee41b87b1091600540b74879821a000c89d85030a46414c29d856f10ae21543c2884528c205ce00384ee8157365482a8fd50016415c0b8904f01563d040b98859a0a20ffe22e935e87f304340c0803d2e9a1e0c3c3878d0faa02a4a3796590a0629a2055c1350016222482b400b82e2413c82a850b09420604001863b0a7e002c0ed80ab1e8202146ca810907fe3f54bf583f90fa61f5c2cf878510b64144ba680410ade1334728900f0a060ddc8fb43ff81563d0409a8171209e01840cac19502bd0fe631d84a103025fac3e987d510c655642e390510d1e1eda055c00b03b6415429f863b02e2413c28584a10302089c2d083f91b2a02ac3d883ff02de3f54002924287f3168400581db20aa18ec0b8904f0a1612840c084cf20a2511c50c81a11fa9002e82a853f0c7605c482780610a1606040058fd522d23d042d083ff23e602ae2d084a103020fe405590510f6f133482c43ff8b42089c0c087b110ea296c30b8f950b964542055c63b01550fe6084822700023cf4ae1400ba0aa18ec0b8904f0a1606040058f410b4228647a085a1047e18ec2508181035e133c26d905120b23cf4055c85f0d1e171a005c21d20aa043429f863b02e2413c28584a10302000c0428d9500d202ac2b7850327ce3944048803d2e9a002c3c0841b1d6a07b2055c21d021a060442b885901561e143ea974d0082628c7288355201e48a481d4171a0aa142c250818100061edc82b863b0a7e21e47ea81711e8202146ca9881249e1e240ed885b2736462a0b8c21d021a14fc31d81810b4221ec1ff86170b9605c47ca812f14b649ac3dd81db10b64e6c2b74171830204dc43f939b03a615bc11a88572e3a) (q (ReplayFast.packedGroup 6 0x40ecb2c818d1fa905be0028181000644ecb7185230a064154829853b02de365408484c5019e215c42a8785108a05cc03f416f80c2000c2678088805b1174002800b0c7206040018129026a04dc7a08f9500d6024c10f802d1ca244ecb71905501564df40b787bb10b6033cc5f8d94819f0014b719055000644ec0058639021213140f440ab8a46414c29d84a1099e13346ca9059021207a442988430646496c5c9402d826a3d0409b8f95043e024c035802d08ba060400180ab0942133c26684cb1b2a416482a80fd2e9a033c3c081df0f623f5452d905704621574af880f920b60c8c9bf40ab826a3d0409b8f95043e04a4005863903024df40b787b5231a1f4c3c396591faa46446ca974d098a013e9a3905480830014005863903024e6cc40929f2315001600580051ca209540c08041209e013c82a81fb1faa07c47ca82170c72076c08682510fa61e14c408d950fae216c90c87cf096e196c13580ab20a24a4c44c40ab815645342b7850520a509ae0c08041209e013c82a80051ca207ec7ea81f11f2a085c005863903b6043412887d30f0a62046ca87d10f7e000c2e5984904d502ae2a0853b20b602ac829425583020104827804f20aa001472881fb1faa07c47ca8217001618e40ed810d04a21f4c3c298811b2a1f5c42d87cf0a06196cb1084b70ade150482d80aba2f61a64826937b2071013e020904f000a39440fd8fd503e23e5410b800b03b618e40c0804f1b2a010c08282510fa61e1425f807e809f001472881f11f2a081402c81db0016000c027855109a6021c0cb8f410b0604bc31c851f20a6452c82b85cd0b42151443b404f8082413c0028e5103e23e54102800b0bf24144252804f0a3e15dc829914b20ae17ac2cf8394809f0104827845300de001472881fb1faa07c47ca82170126081402c81db0016000c06080ab062652748a5900f2072415c02782872e3e20e43b7808504a902ae31c8181000640ec08582510fa64864b8f905722a6154c2c184dd202d01060028e5103f63f540f88f95042e076c00580ab0c62010412fd1471b29010682886390302041412887d30faa1e1412f900f0966010212fd2c30a52634c1869153207640e4a07978e8157001472881fb1faa07c47ca82170126076c00586390302415408682510fa61f5c3c2885b01564144037853d2666097c6ca98e1008207a41ab900f06ee40ea12fd0550156414429e80051ca207ec7ea800b0c7206040ed810d000612ac28540ab800602acc7a8d948157001472881fb1faa07c47ca8217001618e40c081db20aa043412887d710b61f4c3c280790156010480781e906ee19848fb41e98a06148c7a6856e8157131482a4005801617e40ed8639014202ac82780051b2a07a47ea825f20aa0fe425098e108ba1264bee43f981fa0604ba683f90f0e415c3ea981684bf097c7ca81e91faa00146ca80ab209e002c04d80fd03b618e40c080030c624144259974d0f061e1c3c687d504a25fac10d9057209a154c219897507e740e4aa2903a84bf07a47ea80051b2a00f407e80a1001617e40ed86390302000c0d99659041e1f4c3e887330f0a1e34ba680a90942140ca358ebf0cad07a600280ab209e076c00581e904be09c47ca8e1b0302087c1f9864b20ae296c3d987bf3092172c2e6914120a50fce6ca80fd00d2024482a80cf20b2131c1f9853d0a76414482984cd2305131e82a8d9501fa06043c5878128de5d3482984a1230663821f9c21f03021ec43de884323f651a419183f30756103c82640cf843e00f40c084c71a665d3428185070f02414c3de98490b96635c6694005989e001482a800b0156413c067800303b618e40c0823f0cb6056c82884ab0a7a142e0fe826b810a3d020fec219270e169443d87ce82b7133c9ab4005801602ac82780cf0006076c31c818109b23c9c8c88f411faa4e1c3e987b5000a414422e938926fa367a002c0ab209e3c9c7a081db0302002c31c80cf09b246447ea93870fa21e343e987b50f9e08640358003178202442d2816f000a4f3c05482f30a065f7422f90530b06150c07b855510860dcc82d832b2075033e08180ff20aa3f541359142815702ac07e80ff189e3652055c00301563d04067815b032b3e540058639030212fcba687870faa59648f78fd482b702146ca40cf9dbe02ae02481db001618e40c080ab0b4a16848289057019e07a47ea93870fa21e3405485030a1254fc82940cf8aba01240ed800b0c7206047ca821f025e033c28180a90f161e443de87d503724e1c2e58fd525ea07f4aab40cf9f2a04bc10f855d001601242fc81db0c72060406780a90f161e443de87d503724e1c2e58fd525ea07f498640cf82ca2f0402481db0302339c674850d0a12415482998f10c9619248a691831b2a3f5403b81af2cde128445d8965091e3df2055c00b178201240ed8181019e20f43c880ab269602a482890550a061424829914d0b96056c7ca821f1155056e2a881db000654fc0f490571faa493c9288582819f076c0058639030246343ea9651270e3e540f48fd48157114c25280490c720604bfa971f09165fc482a905701ae152c829864b20b63f549e782f32eca498481d400b8302000c28584a1001602ac827815b032a076c53485030a3e39440248d331b2a1374269808520b241447a084530b4a033c054878f0f16) (ReplayFast.packedGroup 6 0xc01698f5005a033e8f090551b2a04240028ee7007e060425084cd00fe41643c087870f621f54067812fa99a000c36786c7207612b482d40cf8c720014773805920ae196cb9a822d1e8101660028ee7030208ec11882371e823f547ca81dd270d0106c40929f276100b60028ee7209e013482a8003096e00b47a0812b00b23f5432d82190aba47ac0f181dd1ca23e5411b93d70cba1d840204059a09e415431c818100b2033c0168f41209e415425b9183187a414c2d0850520ae30dc323852e819f033c13b823f20aa339c67484d520b246843478c1f0d9a563a067d04f20aa12dc0c089fb09aa41648d080858d1e2852016c02d045a4b6c82790550c72060402ccd9531021e2442d93b113d900b68279055096e0014773804d0cb6157411d802d0bf219743998761041a010631b85cb0bc6554c829402d8cb63f548279055096e001401681b10082299c26a905923421a3c53b404184760014773800303c607747288f9500a202fc9eb97e90a5d00b60028ee703025e7c4e281dd1f290016002802d209e01047a0813500b241549cd95491b2a05cc067405980b201047a08135005a413c00295491b2a12fc0974059810a41442a88059092e00148b74059800600140058577227639443c387d500823d0431c818123de3f54b2c804fa89e3e52020c08520a2001400586390302000c02c8035026e3e54027816f00824154b4081710f021e1c3d887d52ca2296c9be90570aee192c89d8fd52cb23942020c16f1b2a01640429051005a413c02085412be2416a0b7c059010a41440b790550306135482c95f119a5060e04290510006002c91581a10cb615749b3416f80b200d4042913f20a1013e01a808520a200b482784a1096e013a02cc02d209e000c02c84a1097e312a02cc165000a01647ca816f03060d446ca418d8a1e41620c1cfd5005a413c002800b0c72060403c8087035e1e1c3ea965925f239420b7c02d209e0014005816f20ae192c82a939b250236540b998c51ca105be02c8f950302000c52d918d0f0e04bc91b8d94825f00140c0974d019f630c728405980d600b48278005019e415c2d08227025e05740d08d9500b2415429f804080b300149e4915102ba06846ca83ab0b96021482880030aa22d6c0b08323001618e40c0805900be394480780912e9a03f43c0973f0fca1534a2d81ef20b504be0678165010a4144002800b0006196c09781af02b904be029981a819f026c0b2806b010a4144016904f000a000c2ae82372bda459c07c90530b960c8c04b815d019e3f540d7821900a6022426990550a760434b9d40cf805a413c00586390c96068482a942d1b29021e0219460810b00140428e51010e124c7a04087810e000c002800b0bee00b482784a5090a06042d28c3d0aee415429784e128ae48ac7ca81a1026e57b432d4085810e00b482784a50016021482a8577019e021c005802d014217dc0978534810f00b482784a5000a0604001913b1ca2021c829850902de3d04aa48d9527325d3475387810b3e20ac8f790571abe3f5411d8f4a82df021c82985430006001489d8e51005a413c284804908a612942d28f56810f000c002913b1ca2021482a8485001618e40c0812f1e821694043940f0c963f540b798771f2905be5329658825f00b482784a5000a0604aa48d952e9a1e0441b971f20ae5fa40ca4087800a00b482784a5001618e40c085a526da20f48c688652ca2171c7ca8141026e55d2042c02d209e1294002800b0c72000c29e939b020601042b78d9510ae021490c97f51e8100b6002800b0302000c030808731de17dc2f88e51005a41440c1816f20a6450429098d720aa415c32d940f20b6040c2cf915122d23e547918f412d4a04bc3589450830700b482884ab0966097c82a416f800a000c04398ef1ca2002c2f886390302150c22b816f1b2a02149158f41034216947ea848b043203fc0fe883d2b6e077c8c687d51f2a5eb46e6916707d208d4826416f8a860014001808731de394400581812e9a3a9c3c4859f10b6415c0b7864520a9033e0c18f40810f021c82a802d20a2451c6ca84b3010e41548a38d95000a5b8c728802d20a201840c0974d0f021ec40b08135026e3d047ca85a52ca1021e0169051000a0604001853d0956033c42b88530f0a021c829818d1ca25d346ca8085245606847a08fd50b4a086443d418d8a4644ea067c02d20a20634255853d0ac6002c31c818104aa365408480cf02de15bc72890530a065d34bee878709ca1f5443286610282171c2cf85a520ae3d0416a91ef1f2a59647ea4255805a4144255853d0ac6002c31c81810006021491581a11e82497c7ea85a50f720864086832310f61f3c6e6835910fd0636255853d000a000c22f8df720a6021c42b816f1b2a62fc0d084771faa4f9c75a936e82df002c31c8109019e3ad42b74087895600140058639030248643c297f10b4a4a4c7a08d9523de5d347ea88791ca100b6030800308ba00b46ca84cf010e065c7a0937d02de41549b08c3c82df00b46ca845d227d00b6016863120a900b60b78e51005a117400581730a06141c829809f0aae45340c6905b0d8e4d0482c418d8ac6000c16b90590d9e40ec19f80f90c4649a20b9c181098a5d343c4885b0f0e1f5407e8005001618e42b7853f0a8214ec82b905b20a657b404f92e91f2a))) (q (ReplayFast.packedGroup 6 0x3aa401a802303ee202406093ff2296652491f4011800a3b9c00180a1008a00447ea80ff03c607bc00a905701a63e5411b8e4101fa3d0495686391a5103f62f197e9029e07641eb93dd085d034e0088fd503de415c0028ee703c600540968217041a08ec04287ab26f209ac82787d122821efc49540858fa60eba008c09f000a3b9c0c080851b2a03f4069905109665d340088f9503c2490414d801504aa413a008c08509d2116482b85e322ea13a4042845920ae178c6ca80d320a212cc2ac80fd20aa00540ed97e922e600447a040d389d2021422c90570462000c6f885591b2a027c002846301a63e542f182ad002a076c89181d303aa5fa400f814305da06b495e814681a7118c0028ee703c2034c1f94085810a118c89f80850306413c2ab80a1000a3b9c82a80150a1a076c0f08f9508ee3d048c183e920ae54fc2f18def22e50fa6081853f0b420fa20c1c00331e902168288085209e0d4482a84ab03050216828808508b63d040028ee7094a0e9c0c183bda2be415a042d051000a3b9c0c084a10306158c1a884dd209e41641de8f410336021482b971f10721f74ad893de810b066c9cf917101090ef68288453000a3b9c11f818119ce33a42d283a7077a557406b97930f6620bc23843bd808a20e441e882f10ca11b42e0851123910e9eb9a918f2e3d060e82880051dce060482a80150206076c0f08f9508ee3d0400883a720ae18ec0c140118b4a14f40028ee70302000c31c818320ae178c6f8864d0c8e62d41918011044a1cdc1de904c83071694095853d044e3cf4a28818310a6217c2b785c70d06380a23bc22b2fd245f48b6813d30d2508222dc19b137907be2748459000a3b9c0c080ff043a078c31e801504a20d443e9904f24325c7c0f744599b2a03f408043f98a3e460c26884d320b23654083903b06ee360a080d053000a3b9c6ca803f00d206040809055098a01fc3c08787106e21941fe83f9209e5c7cc0f905087fb21d441b853f0c76414c0c085570ab6414482d859f0d8e640c33a86ad12e6171c35887130c2a11645b191b887f3040482a863b1b2a131429f8181000a3b9c01f807f0f12216c2b785030f021ec4b9a8f410f0e219404f80690006553c2e5806701f20c8c5b18f95027a0a14b7891831afa41440a0859f0b8d0a166ca9055098a00147738181007e01fc3c087b12e6a3d040338875106e18ec29f828520a213942cf868112e6124430b861508b608a4a3e4285825e1eda033c0051dce08b411980671fa904066ca80030a9e04042c2854f000a3b9c01f81810006140c28f851d0a36394482784bf00fe34cc3c081db03c6078440a87b11faa3e54b9a8b5b2ace3d04191841b087656949e9903b209a0eac974822907fa1cec82d4101800a3b9c6ca803f03020404281851b209e12fc03f81738f0620bc23a41019b2a000c1fc82850f2647dc6e184cb06ee4144728810102e63e521fcc639000a3b9c01f8181209e12fc03f87810f0e20dc432971f0b92414423196810d1e416217cc0051dce00fc0c0854f0aa2414c82884b30b3e0bde967807e809f0bcc80782fb2076028417c833900060dc200ac0051dce00540958f41025a013a00ac18120aa00541fc843708ee365445d82f3090a018c245903b05ee4a1481c448b80065f3a242c2f30142000cab1948d05f111de00a800331ea11dc281905520a2005402b83f908be027c001848309b64164242859f0b4a415c7a08559047603e4bd0850e890b41541fc801508be11dc28180570906136c2b49059000a028436386cf20b640ecc6b883b067e19948d1956f0c460984a1e8a7a88ef415408180051dce01140c0935a886f12ac069905087f3415408180051dce01140c090530a0e4d6a00ad055209e4d2c3c5882b002a12842518ed0802b41548278181000a3b9c9a5878f0f56040ca3380150f290fce04f80051dce01140c0974d1a66140c8a682d50b960a6c7ca43e9812200147738181000604ac113879b2f260c8c3d98b5b0f1a08047ea429b800a3b9c0f0812d0f021e0c3de878d0372001477381e10006088c1109057209a156456589a307e5053eb148ff303b1006610c80051dce04ac03581e301fe011404b81810006339c67497e323ea1ecc3da918d0c721e343ee87d30402053c2818509209e015c26c84832e96114482b829b003109ae0028ee703ba04b40c0826b28ce36541a8904e875f000c720854f000a3b9c3e0930507d240ec4f4833d075d0fa60028ee7025a085c3e081b90b96060408582510c72153c31e862f20ad0e560c0833f069640ec0ca904c86a3117c02b84d91c8d09ae0028ee7042e4e0c82a81052fd6490482b904f2fde450482885cb09664cd2106c217000a3b9c0968f41041a3654082934f24821f0482781b904ab172c8a0420d847e00140d58f411dce04b40c09143209e519c3d387b130c207bec789050832b042c9694183825616a421b83668203153c31c809f0006060c7ea822b16b60c8c0808229209a0d0c30d869c820302442a7809f00060654080903b01b206864f4869c832b167c2a4806f243e5cfc90c85cb2e3e450482741838122152403780051dce0604001821d01fe078c999825106461f4c72087b504663d042d4979282e70014773863903c205be0028ee7025a15240c0859f10ee172c8a0904f026b5c7cb8b9466805b) (q (ReplayFast.packedGroup 6 0xc0648553137640e411f801120a60cc40808975013602647ca82091c56394446885090b29040600890532072413c001903b02021374908900f28aa1fb442492c7263d040681d86c920b103f6064825f019203f425988b081fb04140028ee7007e415c11e80030192154c4dd903928c21e0c3c680fd1ca2078c053954505e640ec19e93be81fb1e0c3ee87810fca1e1408280051dce00fc034823d0006154c4dd903907c2060404c92c32dc625dc9ec897505e6076c82d832320764b149c082db28aa004c10b93368193415c0089053000a3b9c0c0800320aa021408686411ca202644bb905b0192365401f8041098a518482787810f121b2c02e87e510b640ec0f480c1293a0ddc1799039201e0a1c96240c9810a394482a90570022414c0028ee701fa4144080904f0a0a03240a34101a0aa000c82b80851ca202644bb905b0d8e416426d8100828f14147984101810a02e207ec003013225dc82d823d0aba03e419e912081a7128425b84ab209e032e9ab905081734f447284085800a3b9c0f18014805b533400186cf0d8e40ec9e2905a802f0d9c2d487bb10824db2008c0111ca202e402880fd002e413c29184cf2851005e01681db01fa118c2ab80b9002e3e54042905704460014773812d002239440c094670f4e1ec43de973503723d042e585010a3e41548f580ca805b03f40088e51017201440429057002e3e540028ee70302000c05f851f0a46415482784b70c76034c2e085c90b421c440168f411bc245b40ee8fd481a70014773812d0302218442f87dd0f62519cb9a81dd01a503f60088e51017201440429057000a3b9c00190510b3e03f405f85030a3e148c82a904f1132622c79840fd810a415c828859f281e02e40028ee7002e3e5409680111ca206040ed8135209e148c1a89055086e18ec61e887709b6172c82c98d7321a286cafa8ca08173021482b80171f2a004472884e90006365408080fd020e415481d854f0a3e0fe41bb9051096602e40ed988d02dd02e62cf81812dc6050482791092e3d02160028ee7002239440c080850a06147c291852520aa413c05c8d9531021e0c4178f3120a22eec8c140b9810a00447288523209e147c82a8503000a3b9c05c90511e6220b4418883710ae5fd49b780d39e82032e9848fd4817302140088e51019602e4291851f08c6034c82a866b09aa22dcaaa920b2075034e04280111ca2032c05d851f20aa000c91492250319032e0028ee7002239440428523209e013428f9055096e140c00b8f95025a060400180cb017a076ca3387af106a11d2065c0051dce013425b818100a236540b99880810b15640028ee7002e3e5409680111ca2060400180d3209e021406180c12f92076c0118d9528ce490428087a70196172c9a84085800a3b9c069904f009a156400b8f95025a024c0088e510302000c17980850046014402d85011b2a403c2e58069097e4cd47ea8df106460b8481c828705b21fa43c28771310201fc229905507f24142042c0d3209e001477380171f2a04b40088e510302000c05f81db28ce1e9c0428fd50406051a042c0051dce005c7ca812d0302519c3d5821723d64154042823b0419051e0ed8f95013e00140018dff1be20b8481c937b209a25dc34e40d38ab2005c0088e51013e001400194bf0a424f9c1ee8dff0e6e37c4118864d2a4a652431a40c78c96161200bc0111ca2027c00180c720ae15642f1823701f2005c0ed95ed03aa007c0a180bd0b4e25dca92401781a641540088e51018e415c2ac85e32aa2413c25b80051dce013411b8003013e03e40c081471e8204aca3387a70f5e1f9441b88352fea41448a6850308da005c0a798b503d63f5432095f2829f0c8c1d582ed05ba40e20a3c0c720ae04f444440c99062215c9b740c781a641540088e5109d2001477381810c7603f406380c903d63f5410e8147021a09443e987cf0f6a218cb9a8f41046604f40f2904f0a4610dc0a785570c320ff20a7c09f0006053c07c41e5821a18ec0c0821d04a21f4c43187ab0f9e027c27480051dce000c25b9379001200341fe83ff03d9032606380111ca213a4069905501fa014431d85ff000a3b9c9ea85230a4a413c539865b2842194c3b2847714ba29dc7a083630d1e0e9c81d9059116e4142063c0111ca213a4069905501fa18ec29f80051dce076c9ea85030a46413c02684b7018e15bc6c48856818f034c82a80111ca2076c27480fd27aa148c82784b7000a3b9c0268503244218ec29f81b303020324063810d021e3f5481d8477061248a47a09039201e16841438ef70b26079207ecd9502120402069c0111ca213a4001851f01a6415c07e85dd03de076c9ea95bd1b2a0404083810520763f5421d83150ca2559a0f7c0fd0bca000c0088e5101a6415c28f81ef2f1208ac9ea96e31faa3654927904e83df03f42ee80030022394406990570a3e153c2748e4103de4f5405f95bd2cc23654080801f0282041c0e88a7720760f549d994b483df03f400180111ca2034c82b851f013e13a40f58ef51faa08740a3814f1b2a0414080414f86460144be4803905e60b841418f2520720b64bbd8394828f18f40c0845108be118c8279051094a167c96040fd8006004472880d320ae147c2a781811d5255448a6850103d6413c82884511faa129495d40d38a3e027c2f1823705aa) (ReplayFast.packedGroup 6 0x2406980cd00ce035e2cf905080cf12840028ee700061544b9a94cd1e82019c07c40cd809e01e407e40678022414c119980300cd006606680051dce013c827804d0022414c0c080191b2a035cc2e90512a2a0bda07ecd95209e08fc0028181036212fc4fd40d7800a3b9c027904f009a00240c084a100fe1e1c432863d0b8100660089053009e413c22a80090302006406ac4a109a64aec828401980323d0406b903b0646013c82780051dce03540968f95013608cc4599051094a30f206ac0191e82035c81d9159201e0354066804f209e002410e801120a600147738181000603f481c832f06620a1c826905b2a2e4c2ca5787d50136026431c8c3304a103f600c8f4101ae40ec191804f209e00240028ee70302027407e905b066e413411c88b320a204d40028ee703b6078cc4d8e5081fb004482980090a8a001477380d9295e08cc31c8f9503ba65c206bc00306520c94195904d2072416c04e930a80330044829804f209e001477380092fc6034c6ca80191ca24f440028ee702560044829854503021284269801720a1034e8c687870f6a1f4c0668323000a3b9c027904f009a002410e8181000601e403f9515094215442c3863901ae095a027c009043a00147738181009e03fc7a081012fc61ed43e980d30646033407e40d3801203fc7a08101000a3b9c09580d3094200448298545043a025c0c0879b1e22041481d98c11b2904062d488b081ff013c8a38d9501fe3e5404d8233020a01a400890530012151410e80970302000c31e82f907fe067207fcd95020a00147738069009e004482980090a8a087404b81810b9a5c4c3e187bd01b61f3c19180fd849e035e20d8355274a40ea069c04f001208740028ee70c7a097c064c03f28c248d4983404f800a3b9c0ed81e32dc63942004c01120a6415c00485430a76414482a804f2fde413a027d0570022414c004854320a214ec82a854720b6013c0028ee70192365401f94610f0e1f543c1882f0f021f9406b85390006115423685030a1213ac728933501323e5411b905f01f2036481c83952076076ca2a9661201d032682b801120a600242a190510a7641542699357209e016411d9857268d01660028ee7047e004482981811e8206ac095955b02de3942027c4a1291d002682b8009009e034c82a404f809e416c00484c91b2a01648a3904e80b3013c82d800909421294a4790508013013c82d80c9209a086c82b801120a6025c0028ee7000600246ca803f020a518406587830f0e0ca4197878d0faa40ec82f80fd00b208dc72886411f2a0c2482a81dd24824b0c8274009809e416c064904d20ae08fc0089053000a3b9c00180ff00120404197905f046e08ec7ca81ab025a07740859143209e11549bc8471106a1eba085c0051dce415c027905b0006032482680ff00120404197905f046e3e540ee812d04763d0410d818120aa19048f581fd209e056c8284009a0ae0044829806b001201bc7a09051021641540ad904f0a0a0542085c06f02e6414207fd057047e001408680ff02164154728903b01320364ab58237274e64fa080d057009e416c2b080c9209a086c0089053012e001477381810006487c3cc884310621e343e780fd1ca20264028810103b6077405f8f950a0608dc07c833f2076107412b86390c82022482a913d09b24144798904e8203086c0089053012e210c3e7921f106206049998195268618e481d9055295e1364080904e81fb086c0028ee70302078c04293e1032a093c179903b08365d92027c0c9209a086c0089053012e0014773833701fa413c0c68e51008a03fc042804f04be032e03481e8809f03f482790570942013c6ca84b30195013e0c68e51010a001477380ff01fa413c064904d066e086c82b801120a6025cbf7905100de12c43cc90590f1a484402793e0831b03f482790570006063425080d320aa154c96196e30a5207920c6c0c9209a0cdc10d801120a6025c0028ee7031a3654034803f020a07a68f49460831b03f482780c9209a0cdc82b800302b64144037818d20aa154c96196e30a5213640f2c3dd229616020c6c21b0022414c04b818100060434320985f2666216c0a7c1db03d24f9a07ec0c9209a0cdc10d801120a6025c0028ee70302021c6ca80fd00d600240378f4120a205bc728814f02a2141482a817389a625ba0a8c01120a611540028ee7009a0604236882d106620ac3d684ed02a2172c0ed81dd2c523e520b7c509294903f60089053012e0324826821b066e021c6ca80051dce03f40a78e5101fe1424c478798829f12849e840fd8022414c04b80c9209a086c19b80871b2a11a407e810d01fe042c82a8e51207655ac82c8101105a20dc253905109a6456433541018022414c22a800508e23b9a07ec01120a6025c10d8337010e365422a80051dce01340c0921f0f324fbc3d58831244e1f3c23685030a12394402893d52f92076c179819528ce40ec009949d258a40e2043c069097e04148f480868193415c11f801120a600147738003047a03242a989bb207203f4827804d08aa04046ca81b100d212fc08280870f061e14417846d0a12394404c897720b64e0410b82191f2a3d0409e92908203001477380fd209e415c00890530302000c080905b22f625dc728809b0a1252940a3c12d1f2904060028ee701fa413c0269057047a)))) (q (q (ReplayFast.packedGroup 6 0x5c008905320a200247ea818103225fc472888410f125e1c08393ab2075005600a80091faa0004250845b31c1005600c80091faa076c00a8e5120aa000402c810900a101660089053002e4144bf888410f1200640048fd503b600547288001000a3b9c0c0978700a34c246ca4019802e000482880091faa004482980051dce060400c905500a245b46ca98e1007e042417b40518032415400b80091faa000411690510022414c001863900a2066c02c8e510206141cc4484a108b501669ea89950a5a38f2028c01920aa004482990510a863654c70804a8033005c000905100123f5400890530302006431c80510336365425992b32fe1014600493011fa9006600b80091faa0004008905320a2115c0028ee70302000c8b68d95007e3a9c2598e512fe24a64b71883d105e413c4328f310a061714b308140802f00247ea8001045a414400c859f20ae014400b905522ea4eec8b08de100123f541168011000a3b9c001953b02fa513c00f8f9527d2078405f8e50802f414400080091faa0064028916d1b2a12cc0028ee7007e000c116827d04fe16742d1801120a6115c2a1806f012e06046738ce9002e0424025904f00fe16bc3c08783106e1e343ee983902fa513c00f81291f2a1db40a9946d0cbe0dfc72886eb114263bcb4287f7100a592c9d08ba280a341442cf9057003200247ea8001045a004482985430c72192c82a84ab00964b6c6ca404b80123f540089053000a3b9c0c0803f0212010403f904f0f12216c2b785030a0e59c47284019803241440ed80091faa000411680112a7605f4a278129009617d42f6404b8b3e415c6ca84b3000a3b9c01f80091faa06048ba905502121ea200cc0091faa4b64000d0511e821694000801120a6414422b854300ce004482990511e82000402897f10942115c2a18019000a3b9c095806f00123f5404b818100065e4c1b39651310a085482b8f95209a1e74807804b09de211c3b88283050e40e4a258acb247a0f14a248431085210d431481d5276e0c82028c01120a6115c2a18db480333d04828801120a6001477381811b2a00fc00c805100b25fc2028c0051dce00047a0812b0022414c82884570a86060425098e100a2415c1b380679b661eca028c00922be3f5200ccf410b4a414200bc01120a60604c40933d0f0100060028ee71e8204ac008905320a2150c0048fd50302000c281800120aa006482785091ca20144a8a801720ae154c0634059907a21048c68789324a5e4a028c0051dce04ac00890530a8600247ea818100a24f547ee81db1f2a087c25285a528ce21ec3d340199e82000482a850320a200247ea80030032394402c8d9509b2021482b822700cd0216325974a80cf01646ca85a509b20014773801120a6150c037818100065e4c3dd87b510825fc42589059279a40ec2c1954d0aaa416a02cc01120a6060469740199e82000482a801120a641442a180091faa001477381812dc607ac7ca821f003240ec8a38d95007e041c25985a500fe21ec3c04019a7565b8a000c503000a3b9c095801120a6414422b806f00123f5404b81810006141c2828e51209e0174b3894bf1fba076c7ca821f0032043c81d8309062640e480785a500020a1c99f4019843e0014773812b20a200247ea801120a600643d987b50f7e4e3c0dc83230b9a415c11889990ac2416c195833120760c2481c4019843e0014773905103021694bc94009803202147288059001201a4c0540098012006482a863f021a00448298545043a025c0028ee7030202ac90f879926661ed491381db03ba3e540698067209e00240028ee708ba0264b9a8f408133000c00c80851ca2019c827805d017a0bcc04c813d2c524f4c01c8cef07560f141419277207102ae033904f00b202ac7a080c901a64fe482d832b01aa40ea069c01920aa4144255801120a6115c90c801920aa034c4b940c9803202147288067209e017404c800920aa18fc086821d0bfe00440028ee70302000c3e9825104ae076c0ee8359017a63bc7ca903b06120c4c09e9629158e55942f340ab8646006400490550c7e043410e8181000602ac81d80d520b603243da87d3253503260028ee70256019c82780590012060406440d5864600640428e5100ce413c02e8003066e0cc48269039293a0c24296842706e502ae00c90550d9602ac82d40c986ce4fe482840ab800a3b9c0958067209e002400c90550c7e043410e81810d9e0d6482c825705ae1f4c82887b506cd019e02c8019010a394400490550c7e004482981810082602a02cc0090032415431f810d0022414c2a280051dce128402c904f009a1154282904680b3019c82884a100320214728800920aa18fc10e801120a6025c0028ee70006133c6ca8069019202ac02c4067894200640428e510012415431f810d043a004482981810006115c033904f0b3e25cc41e92190faa215c0a7934280cf004482984570012006482a863f021a1514282856f10ae034c90c897280b3076c9f3404f8a123e3a00cc04f209e004482980051dce00240338f9500b200448298097009e413c0048545043a00640438d9508aa060406a4059812e151410e8019010e3654a278058819b15449634067825a07742e693792b325c4a00cc009000600640338d95019a034cc2c905081a7167c00440cd89a6035a033c0190646) (q (ReplayFast.packedGroup 6 0xcc61fa96ea84fb16ec029422f8e4e1dcc403827d045d0cbe2fc913686531a54bab932b29063b6a192c7632fb10836a66820c832b086c0ca43238bf621f2156d5cb326d07363b482ac80eb073403a4315846a0f0a189c43f32750c0e83698b486031cac8e542f9aa96113a17bc09123e10b76be68c4885b7136cbed42d78e52587a16ac6a728050ab607092d085371d94145d1a1304e195c5e184dd22c6516400f8888843f0e7c10f42878d3a0b4c88d42858dea51ea13ec37b235e5a5a138d4cd102e00ac6be8e133141062621683471ade063c0c48d39251a353a135c6952e1d097e1df898a84af1c24356825684b76304334425787da540a128c713114e22b43f7877b049f446c29396fc845b0c0cca08516843f1d9ca65421789ea096a10ac6f70d4e227a106c0ff0b6507f6955938483df556c04697d12ba107a61ae829d24a65ab20f2c3a30001037e35686832d5d01de06f807683733964751410b8206228a06fc0df0c421d842f8810b0bd6179c376875928961a82085c0df0c421d8408583010eb61bb4c0a944b0d39042e31087610be2156c35e8e4529d218845ad861b2ea2605206fd4e90c421d8406f807704ca335c13c80f90d7a1d6a06fc1b90c42037c3b085f101ee039407a81e52faa153c2b999510aaa042c47341e581ea188406f85f104e213f447341b98ec217c48ca418193a6325c5868347074a0aac0c041b18ec655f20cecc5b22fd066e39487a4832317dca04418d85561b44b7f88970db64ee20c1d30125c2112a0b9c7650e1a05cc9538bcb0cad05ce32596d0803b00bc00e94fd054905c613d92df091228320b7c7592fee1bca0b4d7270cc9057e7dc996f1fe1056e5d08b4b2d4e2b8a0acc73507920f341c4986882a7017c0ac41518e065aca0a7d1df250a57220a3c4032af504d6b368db8825f6434870412d857240b2086c14d160d042e879828b0dda3aaa084c711319a0502080d60f028103fe40b82a10546628427f803881fb476c3e340d79516580a06ac60f0b1a5ac44ec85ce81a70aac00040cf9dc63bbc15c8d46819b17ec1ee80bb14061cb2064c6fd2cf619ea063d92f035502e62fb93b28133371415e9094810b241c6e2405380a62d2202ece091aa9014e5cf837b19221c24bcb805900ba014c5708997323200041cf8a11010a1a5479c92fd0cca3204c50829902ce2f941ce929d2489021602c805d173e5e5cc8c8001073e2844620807d010a0264055d7d11c1219a204ccc65188215fc2b38d9c810b016402e8b9f2f2e6464000839f1422310403e805315c21de4b068a7302ba022c0a68d3880bb2e7c60d836300ba2d241bd841f10463244bcb880727b501760298ae100b20f841f683e3192a2f943af978480b3324c3478c9300b2050414c8b9f29862d2202ccc93173e014c5708b4900b23254380899700e61a3c5398713114e2294a61880d224a0a642d9874517ca32240da889a80b3324c5cf870100a62b845a4805d17ca01640398a730d1e530cae287130532229c406940718360f648cb85f3191206d49fa82d3063e019e29286a080b3232402c405d96922e7c649805d0532585202ec0530b662b8202ccb49173e324c0298ae100b232442d982990d06530a02ccc93173e53ac5f2405396922e7cb818c9080a31a9cb7b404f8d4e1bdc14e9176809b17d40b4404b899a4782020c5f7028100fe3b195ce805b00b401f8deb058640da01fc2c9058a363a016d0ad1b6e0b1c80f4019b1ca402200bc55f0aaa137a00ad071222619dc8824011a0e619c4883400991862e92002cf1f221e3dec87f911520163a8c0c282270c7a013a001c053034a057a000c0010032415a000c003209e000400b84cb20aa004482980050a0e394402e850300123f547ee8f95002a365408485cd050900660048fd50006413c0008017099641542669059046204ba002c181002a365400b84a1000a3b9c01f80010006413c2659055021201fc3c4885b0022414c29d84cd20b200247ea856f0c76415c118802c8007005c25080051dce00546ca803f000200247ea801120a60604976905509a2000c3c1974d02e239449d591f6800700147738181002a3654008905308aa000400b803f09424bb482a84d120b20b1c80780091faa000c41787dd08da140c2848e512cc2076c0f5814728cd005e00c8017209e005425f8d948033010482a80010032125c01180051dce00546ca80091faa060402597872e9a041c728903b2756473cb42404b8022414c0258017209e11540028ee7002a365401f95a08097010482a800100060332020c01120a6005c8278455002a36540c0810909761414ad14019802e413c00a8d950002004482981810aa2157482a9057097662040208c3d0f0218047b34017802a365400080091faa060422e8631092e555482a80f70a72157482d9057019e131431d804b14021b2c1349267207500560008183002a4154000801120a600147738181209e013422a84b70a0a11b4aa988330b96219400b84d520b21a3c2e48639234d005e827801120a6005482a8505096e5f9c61b4015a28e0004269855100123f5400a8f41045a066c9b44015a09e000426980b90022414c22a8509000a3b9c0268473000a3b9c0048fd5105a1ec4b9a83bc800300247ea81810002005c00a819b141900568288d950966001477380150032) (ReplayFast.packedGroup 6 0x1be41d686a7146a1cdc2fb8aa487671d9c8b083d90cd20ecca9297a1322d0ece1ec915b316252242279213088d0eb639391270f4a54621c2c23900150b5e6cc84bf09664192067c49b093a00dc68e400b8ece1c943408b4b05ae002c34a80cf176e0dec1c28079070607a408d811d0aca2bda1c2cc57323a234a1c1c79d0cd1033e06787670e4a1a5462140cf8ece45843928b4b05ae002c34a80cf0d021c8437785ad17560dec1c1991d0cd2234c03c93d1315a1e74908915903d25d248f395e115d50e0e1f083f517de0f4cc738447089204844338668819f329c65b85ad18bd002e3b387250d2a002c16b8b4b0ece1c9434091e10cc20e0c5db8c57019e2bda1c1d1e100162d2c0638383008e2b345c486a723810e0e3b387250cc2002c5a586810b5a2eac57580cf86f60a740f484b32049002e3b3872507b20b6413582d7018e458434a866100160e0cbef862d182a033a1c1d1ad135a48ea005c3830c5a305400543838ece2d84bef984e8017002c81482b91b810b5e16b86a50d4e319c97f8ae285af2d2c063916119321c9c8e08ba0843f09dc3b387250cae196c39a8c5505b2484433440c7843e2d2c10f916119320eb41c286f70706087c0a487670e421be439382d700a6319c30280c714ea15a4352801323922f9c8cf823f286d0b5e1d6838502921d9c39086ef22c22f0413b95071efe513c9ea829b0e6a17c46b894c517020b5c20083cf0eea381c1b843ad870a1d9c1d680530bee09dc14543ad843e0e0c3b387250d2a16b46214385843e4b7c5e083830786284a1c1c21f19050b669e690a7089d0b5e8b0876725aa06aa135c3472b9a111a10fc21f04730aacc8c8000843f087c5d08b0702921d9c3928b9b1492053413589e1289e09247bf814d13c209dc5cd869517124f44244991d1f11087e0a48bc1018e2e6c02985b113c1031e1ed87670e421bbc8b0821f04d238fc22781ab018e0cf408e944f0472007cc008371241a5274a26426b8ece0524086872517362784a83824980a61a542d68b88818f1d9c06384488483268c7ac41df8dea1e944538713050a5b4a0c5c1e70316077c0c288fc83cf245c6a18d3683bf062cac141d1a036411415d8f5e833b0cfcc5341338d2a1c7a098c2b71b09032e065853b1ff9032e7ff85432005028e1bd91c507da562c15b888e8027181438287390e4e18e40ce85030d4a15a413586ad0d661ad412082d7233e3af445a889f264a47242d885ad07ee217491787cd10a209249f981d1002606cc1d681df242a0e0c28a858b0b1e13a405184f0802718140ce86a50ad218e4382850304d61acc35a87270482467c99291c90b620fdc45a922f113e214412493f30e721ab42d687cd03a204c475e885d05ae076c1d580130a2a14640f384e9010e37cc22a98c70b560e14278858b27a6028e42485ef13221e82009c605033a1a942b486390e0a140c13586b30d6a1c9c120919f264a47242d883f7116a48bc44f885104924fcc39c86ad0b5a1f340e881311d7a21741f3877303b60eac05180a51d5a032c009813305b20e0c2ce838527a635ac89e8fc0870b3dcc89e8d5a870716acca386ea85b31c9c30285ad0d6a1ab438286e9070616ac6f98eb7242d04ce2c88385026504c60ed83ab076602940ef8fc527a63ddc009c79f240a1fac009813105b20eda1d9c5030a323a6c04393d51bc9074628181db075652eca0283b30c6a15642ae81d103be146423480871be636449ea8ddc83a307441f993d31f864dc47df43f39eea4dc47b841d18b4a48147df812903a10ece281823704760ecc794806b318e48140f3801302620294ada43b383b607740ef92151d5e44ec70f4241833a140c352856904d61ad435986390e720ecc31694bb0b960fcc123824904820fe440d86351a0608dc11d83f519b2485466a43f98ab215746858d05012e01bcc5743f38e7218e41d9862d0b96067428194bb0d4a15a413586b30d5a337497985590aba342c682845709e2211c90c85ad09190ece0ce85030d4a15a413586b50d661ab431c86051a1e15fc25083b319be190cc2a88810aa2153c4358d091a1a26dc22b94b730710ece31c857f0942091c1248241076615442a78d091a1a115c04b921a876715fc2508585296a047c08c8cfb19823324034974d0f0a5532135c6050e0a1ce431c967d0efe162446588cd0ef6220c36a864304d6344c68785550b0a047c1648cc084d7076ca5d94051a22158431a823719b207740ef8ccf227633120cec26b033a4bf4135819d08fa16bc39c8639192e5c34463886b236261320cec5ad04d60ecc1fa86050e0a0674463970d0e7a1aacad5869d05a62e2c0da89b710e6204c9fa8b32833b09ac1d983e70b5e21ac4db819d28f21a9c5ff8c3f188a5f7c564419d90d626dc13583b30b5e0eac39c8e6b166a2cc43b385f303390ece3a088cf1052231c1d985af0b5a3cdc5ff8b2f187e3114a3c97df0d4e2b22135c3f307f20ff43a088cf105216c41358f3718190ff61fa8b8e87f316bc634426b84d628121f9c5ad186d0fa634e98b116fa27fa1e1c5b100a50efe1ee968c877b427c6b643af9e2a551c51e8c070d390e9e1bd92a529f50e5637a85692e521b74a3b437f8e0253b21bbd1b52cb90d9e8c3832528310d568da88a9071a1b84a7243518dee3804964872f069e0a6440997af0631))) (q (ReplayFast.packedGroup 6 0x3d0c70790f51e8d007600e800b02ee0e7c2f892e526420384072857d2e4a633a00ed7250039062611b9868803b09f40058177073e17e40ae95cb003a10f413c864f0d2a139cb2a8d8d08f25a7c16c810c817b1a1c83c401d8ece05dc0c48735003a112c2f88b810cb615d4433914f0d39007600595cb053205dc1cf85f902ba1cd431c800508360f8421592e1003a34c44e981890cb615d42be80bd18a24cc44f592450fb60df43fb9871245e0ec4169904b30ce477c34a849f1af636b468f824d1aae152417b41898c8a1a54a5341778ece062432e857d00160e7c0bb8a8503df4c84a8641778ece0624a9786952e4a07bc32e857d00160e7c0a9802d263652fc13e93eb24c6572c69897c12cc610944d889eb1b2e25f40bb41ef83de1d9c0c4865d0afa002c1cf802323f21a5423c84e283df1d9c0c4865d0c6207bca9791df2a1906263b38189001507be9af849f0aea508203ec2b301ee5fea016c02d0bee592c03e418988721cda03ec76700160e7c01685f700fa054e98097c50cad01f6005802d00fa0e7c2fb832903de0014acb89b13232256203ed3eb11d2002c1cf815302f201f433085f72cc60ca470487672b2e572c10595bb087260b432e8d31017a27ec0c482d680fb002c1cf83291c1217dc3b395972b9601f447489b102e109f634a866482e336b46c6994b02e100b697e802c849b41dc96f8eb0843f1a5491d4183856a573418c407d82ba498c89c93ea800b01f434a866500160e7c03e97250306001402a9321250a2df434e400580160e7c0c1824d27d605e4ae5800500fa057434a827d043e0a4421e8d30849b274c1268a1a852305746c68d1f3296273c4e380a5140d060e005839f141a002cae58005073e01f40ae8695030610f498092e53295060e03e87670d2a1c7413e83d9001600141cf815d2e4a0a44698817b0306038443383e885b34b7c8028687055641e2148c3d926ea654c8d1809d08963ce491e97ca84fb4bf403e421f80fa0014005839f261e1a54c3d92fb0cca61bca9a9660831734c421e818a83cf079c15a8318831f0fd447040bd8232016cb3080bd0a56592a086c9e1021a29220c4cd3113f627246ec8e2e82ef272c4e1407d80160e7c5068c3d19061a2c002800b073e01f40bb81890556087c046937501c6046c159818f030a3caa10fc14900160e7c10f82b1056600cc01b81791a62357421c8c4d0e324774c85943a843f063c0c28d6f2602353a0c4cb09029a292a0bbcc3d19060014005839f02ee06240ae807d0d1635242dd871917520aac69c82b3276a31346984189987a5f44046952d30d6038c159818705560eca0c3ceed096e3ba20bbcc3d000a002c1cf81771472061c641800b02ee2c241558c3d00fa062410f8d391a7e61f415a829316b2639cb65421f801600141cf815c82ef00145388c3d00160e7c0bb8187afa2556c046952d01162404c3590f701c209e400f8f8d30d2612a0bbcc3d00fa320c002800b073e05745cd8709055606241d38d3930fa0ad4149977931ce0fd45f040c7a542051a002c005190500b646d800a802f22348f08c58800b0014005839f11d248ea002c695000a031c005839f0ece1c7468b86ef049a005c987802d15de2a8434388e107c20fd45589033037e05dc0f581f1030d00b6050829d0d0e5c0c1ae86a7175e0c1435687f5113a5c6200bc00b073e00b410f826d25ca005a124c727298d00b6002824900160e7c063824d1a2e09f421e93013296604c15a95cb005a247c3568aee84fb0824a278d30849b278cb8189d08493002c1cf80050cca4fac931421f80160e7c3b3871d0dde1bb468b821f265a4e44072811f052246dc8f3954710d258f428094a0843f345c005839f0412087c08e8b7d052248f434e421fa642005e4628666800b0f6c005839f0ece092498793750d2a345c89c824d2f82321c13e821f087a04748d1943d0426082446291f90c5a0efc0118cb1002e1a1c3568004802f005ca4f421f873e0f6c3b396b7043d09f61ed842d0856084c104923d30cd093668b800b073e4dd498782ad03b64cb4940939101ca03ec08f8b7d236e5014643963d3046127c09490770d0e3f94356926b1ef5092634a87670e3a44e468b83db00160e7c5fa911d2302092421e95cd06d2321c34386ad049a28645d482ab1fb6064c6d0424d803252d4a64855120ee18f480542498ece1c741ed911d17ea4604a1d8d1705e612840ed800b073e060ca7e824d055a347c79c883f052235ec1f0827d194a1a1c124427d8d0e23841248ba8849b07e410397cb1e71092631e8de9032622ea10fd30f26420c82063c0c71a2e2d643b3871d0dde2c2415586870d5a23841f083f51632639c819906b056a06fc83c92b12a86275c83a40c78d2a002c1cf89d3187a0f6c88e827c8017002c1c28b0680170e143b387250d2a1d9c063800b075a087c8f0824917120b643928681049a2f04356815d07e64bfcab88aa1053a0eda1f9d1ad02f234944f042498ece087c3928249187a278c1d9c5bb1751087e1d687670e4a0e1410f824917350b6600582390765087e3b38725043e09dc14d8bc30e6a0b621d9d16117490eb61c29161174a0e1437b800b018e1d9c392869517120fcc1d984890b5a0eb41ed8669259a477c24d8efc87e70e145cd43b79d965c621d6c00b0d5a1d9c39286810e42) (q (ReplayFast.packedGroup 6 0x16a471040d181223a1c7408e170b5226ac4d98603134d02d639d80bb137e18044da405f809a00340498091012a017c11b823d1c6638a434c91310c59017e026802b001a5cbc8c08e3328ba1784379404d809a01cc1ee805f00c31d7cabc405f8bea00341ee8093012202541d6805300be083c71497bd1c5a0fcc7198093012215a427e98551c69017e05a940501ca038c2fa81c5001a023c0688bbf09fe05dc0e082e50072081c02f80610cd1081e27f808f0bea44dc70a895483830f7418f831d24c65dda0bbc5f507ba43c40ab82a702ee453c79240d187ba00340e08fe70bea023c04b8091012a17947308e831d2a0b9480880bb01a243b40ab90f081a3025c04885a11c3902ee4b089b307ce252a05ac3dd001a07047f380b50bca024404b8c291d0502d6047800d0bea02ec1ee80b502ae034434e869b05c213f487840d1b2d613f434c914f063902ee0e283dd017600e40bb82e52f4262c205dc0372d9102d60e281c10bea00341ee82810426498c190996306e900361ee83b10ebe55e41d8875f016a02ec1ee81db0126025c4fa9137276e081c975800d061a19a4332869505b650ac6b38f9905723e42006c00d01a2024c04a86a11d823e0475c94311f4247ac7d2423184624fca1d8c0bb07620ecc01580530126025c0488095077e212c28a83c312ad0ece4df83b313110ec605a80bb0bea014c1d880bb0126025402683ad076e0fdc7d28fbb061a0c241a197bf12f10fde04980950ad226244a394251026233c9d18980876f02ec1db856907e726241f38946876f0f740498097012a3f0c7d283090d3255e47d68fc90d923ed438d8fc6876350c491897a4875b024c04a8957128a1a949fe8912816b0ec41d681c1015e02d434d86a105ca417c15343ad875a1d7c05d8093012e024404a83b700a60efc425851512ae26241e1c94713062044a1243bf8126025491783bf12c626d4a12894c877f48bc8dd8093012e0254a0985d52822254a1dbc3b1102d0ece0498097012226d44d9851527ee49ea1d8c3ad0ebe0ec418685d2876302d405d86690cca117c34a8482875b07e489b424d94c609321d3ce571d4219dc747439f9336024c04880951c5238cc1a086991c4e38ec33b866f1c62134471c43858e7624341b0896a849b2464126911c8653024404a82d4862723cc38391c6860b251449296fb12a509361eb824c85ef024404a82d985aa1a9c89642adabc60a46407827b8fe20b52126c093012a23fcab98948848f0b54ba192728373266c0488095037209347268e530d3219b472d41b99336091c04880951cca1a640dc424d812219bc3388e930d32397a123c09701223a5c72a423190a2534210fd4cf041907be002899e825b17ecc688537016e04b20f3c5f3232d062e6c398a9056e0ae4c4f884c831328f4a4b83cc82ef4a3c1904171806e0b9405f41678626112a096c09f29e102fe34e98ab0d4102f602989d31382091c519408d825a021202ed80f223e2752016c7310e664822013c06300aa138200ec23110b1002e1d28005803a00141e1801d005a002c1cf80bd004e1a1c504402780160e7c0468d17005a007405e8a0b13be158c02e8027017e038c08d940516fa0acc00c8a1f05561ab483c40bf918a07ba05ec08d1a2e0174005839f000a009c9ba801d017a02fc7bc85a10b4a4444882935f280a5a1a05fd147023e07ba05ec6871425023634a805d80160e7c00e923a804f0074005839f043e345c00e802d000a002c1cf86650cc6572c02e80270c6210bca5d94c9011a27945108a1f05561ab405e408d9426285c3029076804f009c331847909ca607ca58405d800a00741e14027803a00b4005839f0afe005c4fd805d2b96198c8d694f502f2009a02ec00b073e00b400e857f002e27ec33391ad2de253d40bc82b10315009e0058d31087a652a00ec8e9003a00b4005839f004e05ec98097c501c203d42c1865a804f002c1cf801d005a001402e89012306127406791e1093661740728023017e059c01389fb011a63ea013c15d0b6a009a02ec00b073e0074002805d02cf284c2da8c4280bb002c1cf815d003a00b4002805d30d6059c0bb89fb02e21224b7889e105620aaca5c89c51dd6366c72986611e92078c21e8fd682ef002c1cf801d00ba61ac0ae8d31087219420b8c00b073e0074c35802d13f6278415582d721760aca0b3c00b073e61ac0ae802d2d7a0464b7180bf00420ac40c589fb05ae023615589e080bb002c1cf815d003a00b4002805d261e02346e889fb04f634c421e84392bbe079c96e408da61e0574b7893e70562045c4ac866102e10176005839f02ba007401680050ece01748d697d12de20ac404689fb002e1224c548661109a272421e8ed51baa062432d408d80160e7cbe88d31031610f4330994a80bb002c1cf815d003a1d9c0bb808d00ba62dc32e8dd1031610f415a82ad123e2b22046c00b073e05740028e092b9637440b38d1917110176005839f02ba05dc00e805d1ba2062c13d82b52b9a0ab476c8ac880bb17c439a800b073e05740bb801d005a00143b3972b011a022cc5e805d0cb6038c010802308964b9c1599811080a46cc0b38d191db23b3c54e4177803a00b4005839f0ece27ec6e898b72e56023404598bd0e6a17c432d802308966044a3a869a803b007413e4167821a4b7c15581671e8a) (ReplayFast.packedGroup 6 0x599c211842105320d3c1f0964912920f54a0483210bb61764a2f8f8a801b003447740b5801a23bc05a80d1803201dc02940198032269205ac04d27e21f249178061abc62462026c1ef12b500660f7895b043e25240498095284a2034a45400d801a24fc0068921001a0064485800d009a00ac4a8404d801a07bc4b486f701261cac46b83e3305e06ec4c34019801a07bc4b48091012a5a9c13d87fc801b07bc126800d00c20064482893512365c0c4cd4019923224bc00c804d001a34ac39488ff12fe01d635496f6809b014c006895b00c201d4aed804c80eb241449a891b00ea0deca7f404d8122025402680b5121a248c37b82d8809b024c04b894311e6013448740b587da024c04b941324965f4a03ac93507da26d2030c01907ae018400c800d00ea256c02980b5121a23c447d87270dee08c205ac0970122025405a86a705aa1fcc42885151312245437b95dc816b024404a827a809b0854438941280330064026800d012e024404a8411016a034447a8953124a0fb48418e8306c2426c19c928281a3003402680b50126024404a80d1121a250c1f18291305d0346006804d016a024c04a94251026233c0688939274624ca068c093012a509440988cf101e1fc419489092d46240a05ac093128a25ac4b389291136204c46797ed12c1006604980190bfe02d406889451252226c93797c281a3003400c85ff016a034402680ed060903460498095062623d205dc0950fde0b5205ac00d009a02d200cc04d001a02d404a8019017601340688945082224941f6908481a3003402680bb012a034404981370e0a471c0e0413792c2013400680bb01a203b61f380ec81a3024c04a88f911ea0c4c48640bb809a003405d80d1026e24243028902826f003402680bb01a204dc0298605129504de029800d009a02ec0688603012602541da880f109e03b44b184f927e6255a076c093012a0ed440787f101220b52068c093012202544b5890d01a2254a05dc04d001a02ec076860500a503b6486895301260254ab9892281a30a441da40b5812202544b5890d12a60ab44914019826e003434c8341003202d402980d101da266cc0f907681db07dc0fc873703d61c6c7f7864121ad03460068699003202d40488ea11d361b2c1b78e70816b006434c81370a9e50c40488ea1001a0d04068906f1ce21b2474f80b50afe07142c340b5812213441d3899a8033003409b804d02ee006407680d120de02d2068d23125fa291205ad6450d320614ad581d9016a607c068418593365034b228341012210bc1789845006605f4c0f86ad037225ac48689b312861c641b08dcf1ea103b600c8177001a04dc1b7800d009a014cb22863b012239bc1c28e84803305dc0068699026e07dc0fc81eb28621cdc02980ed0c7a061431d8fe303e21c6c364801883e307ac0f8979103565f24ad581d8830b07ac0f8863b1da63f8c10381852f3e3cd2103c8d906c223720bbc177026d071607195ab2c7505de048800d009a014c34c8177199a332c0e28563040e18144818ecd12c1081e4b58ecd1219071634c80910c763a720bbc0530d3207aca18863d0c76401a09bc1370d320034049809102ee38dc7e594311f8a03b43658fae82ef05dc0498091038a50c4711863d00a50716006854f28620e7cb134177801a024c04881771c6a3f2402980ed1f5a1b247e393a906c2256a0bbc00d009a014c31f8569038a05dc4b589570c0656ac4b141c591f62434ad58603120905de0488095048d04de04980952e223e9ca188fa500bf18ec029404d801a023c0498095009a5b5402f81372c9259ac34c8fa72692186c7c0971101260254a1880ed1f4a3e7431f896706c2242209bc05f009a00343af813702ee02540498f9f2e224edc0768f811f3a107447c8945038355cc4894177809a003409b81458ea61a7209bd6d50e1a1a64898823d0bbe60f202fc04d1a525924afc8235081d01363af800d009a017c04b8093012a3e8c006813723660a347c883411f3201340768144826f00340268093012e025489881371f460d04c5c8f99051a03b47c88145856e3eaa09bc00d009a1d7c02fc1f703f21cda026c70d1c660134b2485e1321d01363af870d0122025c04a8e611c6646ccc1e82951c163a5469d93cb1d160dbc70e85a9157a39b2006c00d009a00ac02f81371c6605dcb24966b2f360c540a2959a82ef05dc00681371c66024404b80951cc200ac0e08e832efa10ca0e0c097026e024400681c11d320134015805f016a3a520e0c00d0122025c09b802b1c664974741804d03b2387402f8e950b4202ea0bbc04d0056003409b805f07d6024404b80f71c66076470e8e952c863a0c0bb855f04263a2a0bbc09701223a5405a8e98826f017c015804d001a024409b80f701ea5b542ad8557082a081c0e281d901a2266c15a8177074d04de02f802b009a00340e09711040e04dc38697732c920c54c64413787ba5c445d68091012a497472e82812a4249a409b4281812a0244b8881d91c22398c8a68e5f042716a405d4137901200d409b9267288a1402103c05f005659ac2088091001a0254733805f2cd6398c015804d016a39720e0c05f0056013400680910d3259ac208899b303e0ad40e283a703b207020e2c05f2cd600ac026800d0126024471b8e3b016a38b20e0c0d102ef02ec04880b51d26))))) (q (q (q (ReplayFast.packedGroup 6 0x11349fa4183ab96060a143c5690d4e3b343d180950d561fc414c8286852b1dcc1bb809485231dec8e84281a7d605f213dc4f70a6109c637b86910ad609861ae985084af34d4313865a81b30014647870d021a1284c03985b30fa0364130825684d71a041bd829d03d201e484f86611b0109865ce8c19191e61f40868c8b04bf122415583632081095e0868b5118462e9c64e825306c60aac574867320822fb425293130cc240fa06cc10d0942323cc2d800524d24aaca608c7f191e1d7c386824101b249f4c3e810d19162e7463184890556159c83440d981b2349a129c68b2f8d079e0029470818f43bc063410d991e2d1c0f3825304be043412b814105321a3ca618b9117622dfc35283630729095e12b83d504be53541b34257821a2d1c12b88de832f0a64130410d832e097c5a3810d04ae30fa130c713114e1fe49228be2821b1d84ba2940900820a8413898bb0ec2502402082a105320f54a9c955724ca4ffc8c998a1081a4b8ccaa83792a5637ec47b94c30219097e1928be3168e097c0808299248a2004457974529c9097e46f8325168e5d1412b8bd5232e010414c94f284af5d14080829929e62f8a048c4050122097a129cc8f032e3232126c3612aed091e33192fb2a9d079e6478b47032e079a121d24529862db20f3c1e70d1e2b7c14e94c3173908e6343971883cf079c64b421985560d8c35c8ce519d61aac6934197ae4a30fa0afc35d06c62afa085c3d722390206671850080931a9c12596748077146cbee4007a7a239fc11c80e101ca03ec08f811d02364364849803b021605fc0408243032e091c0068ff11ec6086403586411cfe01240ed815f22ce460c2e590d30a76141c00387d10f320d646e64007908a1e3427680073051012610c93cf00924c8c86042438472042c040803b02363fc408e811f27a23c1412696331cfe3c149f087910faa43643209383043a43749ab9183218212dc897410b920200ee11c811b1fe20474849811f21b203ec9e88e7f219601bc29e825301163824a9697d1007640ac78290c1320e5be417d963313f6042c1ab824284a708e408f90d90a7a046c7f8811d212603ec9e8817f010219042558253032e3d8c2d287b9043221ec23742539fe219048498e7f1e0a0934b1993e10f221f541b18252849b424c73f824785e60bec8409285205508e63ce98bf0cd508d6998834b22b648e2118c343013a2b2c50e421588120daca6699490d3903de1a380f684271994bcc869683e31c340f895be841b074c50780ba83f307dc3868c97055607e4343820d07b21d8c39b875b0d361484334420d869e0a643ef41f98ec60f6405d870d02ee0e943ad81f9089609dc13982612a0237c4bdc42078d2e198427041f987b20da4993963481ef1c340bb83a501761d8cae682b33026112c07b875b04ee45ca0fbc70d192e0e8c11c41f1ac1e1a5a049c70d15ca1c345d1870d012507be5289703145d079e5da970315e902ee05d87632af102ee03b870d0176079c45c81ef03ee07c414c866908fe11e46778be90e561bdc634809500a507de3868077127507c638681ef192e1a1c5d1870d03de325c0bb80bb03ce0e94a6687630556599c3fe87e305960d3c22596c504e609841709949215203e20f7c0bb03ce01dc0a081c585325f5ca9494c3202903c637785a6817702ec3868177074a1d8c078814105321a3c3b181c101e21be40e287630d562074ac241d9b28a071651a94c3151502ee3b180bb0d5607063ad869b0bb21cda05dc76301e21c3464b80bb161a070455440bb8e1a01dc64b868732661ce40c680bb2e065a7402941c18d0e5c640e091331129070637b96928373034c0dc41778ec605dc22394cd0892099409098d52a5e191cca641b984ee638a0c2c299021105de386876304d600040dc818502ee06ee1558ba283731d8c135818502ee0004155901482ef1c340bb8c96830b09ac641800105562e6a0bbc5af00a503b686e86712191034638691970cca1a5cb0785fc819b158434d40bb9bea01dc57e40af86fa1cac37b86a50ee646d4b2b80958ad21a94334866508d21a0490b89d929ad024eb818c96812310141ed87631afe0b9caec93ff015e0f3411b994880d30524066404d968229040528a94803301b403482ce801b003400c88a70099023e27994e70d3501861069192803320340478093003225fc03083671291006647f809101760062049c503012a0a64049409582820032049c7f91232599c4974019801a0064026d4e5001a1c0437f89328033229c4ad8019009a0c944068093012a034448783811221013600c83d9114a4494047804d0d5603b448789230662244409bc02b012d03b600c88a701a21fe404783670b6603fc14c96b52325034640695e31291025e173836707d1013600c88a7101a0134453880d2bc64ffc4a4404d81260254487892327fe0ee4488401991fe1a9c45387ef281500360268019001a23fa00cc99f00320a6414e890f06b600340f780970122199413e899b0d020dbc1558257124661f433490432856393a00cc9190dee0d840488095003102d6405927080330bf437282f6801b00344c98093012e00642ea858d131900664368873236a204c48c892f2cce578c14c85b31291003648c81ef12b60034068899f00321d7c49780b503de024c04b93f104961f2c3e691b5104e) (q (ReplayFast.packedGroup 6 0x44c4b3584070035031e34d94cd0ec60f648cb83252a4a37c43aa875b041a336c27e98790bfa080c41f8e150641010600e8c973232007c3b18041280247b40e0843901a62e8a020c69b0d3a00743b1968f1be21d6cafd84092b4a10b48d999310066144c0be85fd03fe09a46928a14803f007413b9919003e5c9464b83a50371007e132827932aa1a6ca6680770ec6007c8cb95a50eae1d6ccb296130d2e0ffa00fc6472a4e59ac34b401d8e22007c0e292ff003a0104132827932aa0db434d4041803e0714388801d0d2e4bfc06380412836198ca938353083d01063b1801f038a1c4400e8697232e010497f83d901fa112c1b588671d82198a00ec01f232e071402082a30ec60cbc97f83d901fa1c44a668325028a1944132827904ee577c00e81d5074a0574b6381772f9610cc66d41458606051400f81c5299a1d8c1ec8711042a0e94b768dfb0cb6158c2ba8cdb08961d6c1a786ab0d1e3c2210ac01f232e0714020876307b21124227836b04290516a66801f232e071402083d90ec61894313914b0c8e33b4696844b061a0512181d4cd038a007c8cb804105461d8c19792ff07b24f5418183450cb618943138ced2b5200721a2d16309b2198a181c27729050076a6681c5003e0c9497f83d901fa1d8c181842701020c7434d8345087656bc22581cd003910ee66b87530cb507160e28108886b4f448ac9866842b219c10a43038d7661e4c9097b8841b0f64a42843a80cf3b1c22580672bbd031e192801f86060834a718405003e03f43b180c721490c0e181810886e31c44b2f8d4c841b007c07e876302820834c95856d19c64614c8f95be8607007c07e93eb1d4a314ca84420d8ec6007c0a0820d0606221c38884052d7603f4763919b06e10c0e0a0820d0ec603f42fe93fa841b007c3b18405086e5aec80692f107a603f438888e90c4e5b0418180f9234a46ac13c86f107122244c29817d03520e9200fc7630dde11140a08443086a0f4c20291a5088e586c00f820c886b111407e844d004610d4adf444d888a050407e91df250a02fa221c8e9088510d6222814101fa1d8ca43828d3172101c21a4447a50a63a2222c4430e2263fc2228277088e11f42df44478e22198c33497691bde1a5a222c443299a63fc3888447089a198c334869729f237bc1d28444889b110c3b1844d090217dc94286a10d3a146c3a68658889b11f487e44478bee1d8c20384090ea25b9a221c0fd08860424c98869d0d1e1aacbeb911f2e8d110e22186ef0ec60f4c20291a502124facb0d820c8887110cc7f814101fa64c48ef95be88871a3cc7f814105321bbc07e87110e724694ca79771087f1a5c250810d0e52076221dc43d02ed10de3ac85610ead10d6b09875a886705c4c3c803888634abcc96442799da0dac3138d4081fb109c38880fd0853040434b40fd80ee109c14c866101fa10a2215c2ab160910a634097d72cb61a94142442780ee1c44beb88b90cca198c23e82992cb61a943478284884b2074225441fab361a6a20ad667248a2d9a201d3ed0ca90efe4988c83077e249a1ffd1df0cc90046008866f0cda41a2113c22706290ff6ba78d7287f30aac58643f7a48a2faa1f9d1c317d10fae2c682ac87c7628417386a11e72549a1edc3ed06f620a4400877d083e46bcb3343c3a2525a9a1dfcbc720c10ed660e8b7b05560efc6068c1d076a2ffc1e18c211e26225c4428b7b0e121ab43428cc3182d0f0e1da8bff077e30342b38217183e30743428b7b0e1a2c94c3e82ab2e062aec1e183db07c607f4c198c1730b612241d986252652213433082d687671c343af966b254e0ecccaa43e3842e307c60e83b517fe305cc2d897087b730745928b7b0556085c60f987d301a0ed45ff83bf181a159c35280530afe33ac14a43c3b00e15fc83843bf983a0efc55d8b7b2e062c921dfc3bf230e30746108b7b031e2f121dfc07314ba085c60f8c1d076a2ffc5bd875f0e1a02cc029987d00ee555c2fb82ab18320f54acb8c17178a627424481b51f2d085e5bd8b2506f60ed460e8711042d0ee61eb8442876f1bc4a1a43b5876a307c34a8d1718420edc1da8c1f182e1a5468b8c2107721d941df43b9876a307c34a8d1718422dec60b870b07720f0cc038c1d0dde238434392fb07c230a460686a507b6232c39e85ff0c1e30642f886530ac606321edc6870ef65c642d38aba87870ee41da8c1f0d2a345c6108c17077f014cb3e88cb0ef61a5460e92fb0d0e5afa1dcc3b5183e1a5468b8c21076f1ab460e43b582020a645bd868f29862c921d9c1192bc1085e60f86972baa229c3fc9873071902ce31c8d170d022974386875f12ba2c945bd972517fe15ac60e987d05565c0c55d83b108821aac35d818d0d4a3034b069419042e2f1460c989d036a3e6c82e8587016637b21d8d3ff2a4a35e21d6cb2916010e9e00081bb8376325a1cfca4b14be28a451c825314f90e568ac98c10cd50e160b4928487030f5417398ed102e0d9cb3998c886ef0a8cb068140850b0a1436e86e524590d662dc805286a746b4b78838a801b003499f4087801a021a1a0c00d2e1107b600681ec8673003430e4329801a0d4a18ac00d0f35036e00680da862700343cc4305801a210a17ec00d243d0bde85e8661204d0bc61ae836315890b665be85550f26528216ac6250e2d0ab691791bb036a) (ReplayFast.packedGroup 6 0x1c0437a801f0d1e1c4c45388a5115e22a4406912502e206141ed8ace830b31140c08b89003e061434787010e2622bc414841b0b662d94924418588360a643479863298622bc581896c830331145c4868f30c603fc1da88a5224a229c40688a9188a1bd400e817129860a640a086691592311400e88a5224a229c40694cd07b216cc97f8073188e1d1476b82d330ca5e0a0b8ca89166e051458982af06610516a66804706ce508c59640ff8d4e011ca7740f78dee08ba04ac6f70d4a564c04a40d38d4a1e8c3bd98f680831c2492491cd237d007e07b801d003e042414c96ed2a521c4c45388ad0fde1fe43bd821701a601045a58b0712f62c5a020d4c30289007e02082ef0d3a1af400e94cd00360e1c1c0871106be1f640a0829923c60e8c00f868f1a02076200fc681003d010638880f7003653340b8869d0d421aec02081692c5e302482482471171010634081710d3a0ac4a66804101ee00748108101003e0ddc70980ff07aa17f439b87490312038493494b2803f007438883a300020a6400f818082e30b9c099804105ce0b4c158871101ee533437a801b0e721284080829902e205a433192fb11aa11a41c49049021a1ca4ba38015045a37820b8c01d01ee05c20c0d6d316960eb4128817785562a1a0b8d6ed02020a64388868107461c4c00088a70fde007c02983ad22364ea2099c71102121a5c1c240fd8bf602c4b6e820e816f0e1cc8940638bf606fc04d83d700c65654b6e99491d21019e2fd81c301360f5c1d782ef078e10c401c404181ee010401583d7003a006c1b794cd32320d3407e954700ce06fc05b83af05de0f14942968a816f17ec19184812eea02dcb02959509e60b74b134067803a019c1eb8133005a5dd2099c711265e10a207ec041005653341eb814123be4fac07e85f5038e46ac904803881fb0074020802b0e22050414c801b00ce1a0439c843e80cf0f5c331866502d20a3cbb892850d3a0f3cb3986bb075e553a020c041003603dc03397472a3e15c4beb4067a99a17d41ee8b6100e60ddc0a082a1054e41243a3838b0d3a1a6c6948c752ff1010607b80fd00e6050414c80672a525bb4020871280cf03dc37a873906b254a4b76810d00ce1c4a07ec01d01ee1ce41ac810d0e5203f434096ed0e26495c099829902021a9cb744133914e22b43f7877b026503f607b80fd0036198c3329537290e5bb434e95bf0d564bec1b8413381a6085a07ec01b0d7a549434e82eb323d03de07b80fd0ec20cba07ec01d00ee04cc0b897450e261d8407e417180ee1ce4346810c82675bb400e81330e52085c92a86a7153e2abc1bf8823301104ce4fc80f681fb006c10b950f15bd03de0b880fd0dea03dc09996ed29d905c600e80fd0ec205c489583df00ee006c080847d1bde0d7c90140f782121a34b76801d01fa0a6407b821682e3050414c801d01fa01dc0b88a8b0d1e077c39486dd164e0944548417182820a6407e868f003d03f600d84410d1e05dc0b896d314621c4c07e88a682ef1a3c00e99190e220e8c00081090532006c22087010e26229ca6180fd055628fa07ec01d0ec21c441d181090542533403b817701fa17dc18b836726761a5cc4e8e7f1e0a07847dc417780ee1bd40cd8b4682e3042414c8145100222bcb7694e4828b5334922838d16d20de403040fd85620e8c352800108562cfa033c8a92bd1006e386801b01fa325c0338b4c81fb03f40a08299003a006c10b86f90d1e03da07ec01b003a085c37c80fd0e26229c45687ef0ef606140694133808e54c456440f78e26229c45687ef0ef6034e00f824f1519007ea6182850d4e2a7a00dc01b00ee1c3437c801f003a085c063810907460a6434780d32aae0c5c18886971f61034e38988a70ff2034c39482432729034e38992570083229c3fc86a5082a2ce200fc01b0ec20cbc03b870d192e5e2c64689a1169a2e8c53b801f07b24bfc07b80d300820e945f4827702e20ab43fb96670532199433482130d2e00d426b96130cb503f634086830d1a4bec62140f1801606c2068c2993199031e37785a70e9e4ffa030c36700c102ee3528294808307dc20280f080371c3449d801b192e0104033cba32e062b92020c0410e1a24ec00d8ba306f622e437c83d900ce583c334847f0376031ca3980d105a602ec1f08405073203f45f440c780361c3445c8d150082019c0dd866908f2583c332876312762e8c1bd898f0df22fd4b0b81f105a649340b88be90426031c1f0839901fb534c9a640c78ec62fd43868ec727260da418497b90d3606f438a406780ce0c1c386829900820f643b1801b1746325c49d8d150df2599c3fb8803237e0f8421281f880cf1c3400d8c970d0e06ec14c804107b2465c3b18ba312761be437798e917d249143fe87f70fc6200c16591bf069e0f84033831c8083006c00fc70d074664641d3401b8e1a24ec45c901502020a64a9494c2802b596c63440118d4a26ba005c005003e002c2bf801d192e30ec34b86650cc6572c8f08011103a27f2008c0110029002e00d8115024209b413980e1003e1d8c02083d9064a0c7416980c70016481a063c01d07c210b40998181003a60ec1f94041803609cc00f8041085a04cc68a404180821a54b24870d051e6424bb84041803609cc00f8d148037007c00e801b32aa207469a96e48037007ca6680c70082))) (q (ReplayFast.packedGroup 6 0x12dc83240a780da0ccc05383971c3212dc70f40cb830e3b3c52382ab14d9029e02280a7279e1e2c0658304815b02b40988117024a048408e80e101ba067468b88ed0d2a06220cbc17d00c90626c2d8185808e609c3b2927d1ba246b4c27986902fa12bc0d48d31138904c6056819d000a0dd2056d587015a5c14386831b02623db409cc0770c4e0b52098c0ad2e0a1d94bf981390afa04c4056970500ee1c343b294090cd20d4c8d6895e8273458400280ad1f0a0e82098c0ad0af63e140f340ada2c200140988735063217e42fb9587030a095c05681890c4a59ac9b98182815b00148b095870262061412b870d015a0456bc0817c815b561c09885f70bf24f540029161030a0454056806522c2345c9ea870d318604e434a8047275a62ca0c4c0f913765cca0c2c5f90bee4f54386864f0232455432295af2cd64c2c03241318eca0cbcac380770e1a442c3138625030a1d940c48131031f5c94023418987aa5b020c2c99901f20464c13413189424f44ac3910b0c4a0014386931721d204c4b71818a8263561c38684a1221618948748005262e4f4416b884d1b5640bc2528130830705d4b3540b9acd61894898823d00ee1c3434d869d13764d241dd80ef01726322034d245248e0a64034415f80ee025a0a7cdc103263fba086c231052d03662f9809681a7533411a823d23ce549407c409783e200141da809716ba03640698c8e81b3025ca0a8b0a81a7025c5a880d3008e1ce406c85ad00a5034e04b8b0b094204341f6958916b9025e5ce80d307da1c9c37b809701ee3df4352814f00e60104639414f88362bcc0af8c2681a72e7406c810d03e2323c20d8097029e0f74bb98c7129aa060c02981f1191e025cbb983630dee061406982191915061604b802b0309053e08680d906c6128464786f7083607c404b836f029e062413880d315d22b54c8c85fb2b2e59e457941898ad61a442508cfd19f2617413598da829f043457882531955052e342804682230f9c1a840d981b207c205fc78d062502ce35080bf08be13ec011814f0cd102862b38046812f02cc64680a101b206240a586f7012e1c9c08887a5112a510c5d9411186c604420c4c1110312052c04b80f683130364050414b822202cc0508b5f16160d8c0a58b5c8223065c1da40978142025c088819702be1a9c5518abf15e6052e61380d8822302cc3538af4812f02cc05080970eca323204bc0a1022206440a583d5032e53543528b9118e62cec04b975907c201020a5c1970d4a303a088c0b30142065c0888c2d17922dfc615818f01b104460f883630296044458d8b0b0ce62d720c2c1df1721044605080d9191606146138b6c8167065c10b801f191e5d14b2994e50e4e1bd445388a5115e1e9489288292a7a5902050c053032e04440508c8f003e02cc61640a180a604440cb80a1179229840098c228223014c050811114762c6c5a880130b5a0432088c0a100a604441b180a1029729645408673149904460888c8f021a16e4646856b1a2e1a04125892d06c62094413877b11061b5cb90864282232f8c0c28c8a8143014c0f881970142323c0598189173a028408681f11916044412581f70ff2599c14c86850ad6065c33285b302be4b2c35398da82231a14125856b032e24741b18d1b1d921a9c59d94191521028639c872703122e740cb81f9014201440cd8abe81430dec37b87070e4e065c12583ed2c4a5a2402495912d3203dc70292b9282e1fec0a58823104a207c3048299100e4494a0e96370d6a1b14361822701f60ae408880a115e60f5418f832105be0dd20fcc739032e2c9c4eb8bce83ef2084440842107c20fb4647810d2c9215aca8841f1973a32340cb81f1076906260cb8a61149a062454181f18e0253b441183632eb6007c6474189832e29845268a3b14fe0624393937703e20a642d98a2a831328ec0cb8a61191e1d7c54097030082062451541f194761bdc0cb8a61050e29ac97e8271008d065e0028c8d168e007464786fb0e4e065c34781f6832f07c400e8c8f25fe1a3c37d94cd06ce065c0808c9e83ef050414c92570d4a2ceca618b9083e3007464787270d1e2b7c35393e51739077e5ed867318e5076633f867d0e7650fa0e2d66710023ea20e1c6830825003e220800e83830dbcca183a31cd106f600f987f0d5a16f20ddc1a502b90606bf193e3040103fe25b8047988606040dd80ff008e04dc5eb8c0b06c619cc5c641bb808e060407f81bb026f53341ea8136837703fc5b288e11711066ea6683d5012d011e023819b083606ec1b081c10e061ab41b78249037a08e4a47889319ee449495b873c8383066c0dd836101fe011c343804f166d06f6343975f06de33fa0ddc19b01fe2b3c1d49588833706045918ab701fe302c0a2c6f7049103fe0c080ff008e5cf40a2819b16ee2a6c3538f7d0f4a0f8444a91310d5608e20cdc145033506e63539682833706040cd868705562cbcbb68ac88337011c5918051156d05160cd802b01fe1d7c0cd832f00e65cf45c4804703720d8c339814500a602ec5e841b98302011c5918bfd017630120cdc18117120ed4b9e80ff06c619cc0cd814586c619cc3438b13028a16cc3f09118833701041f096492f522f4a0c4c3e12f0906164f8903d119d060600280fe82e35c6429382fe81ff05c462280ff171105c662281811712) (q (ReplayFast.packedGroup 6 0xe8c0008171019205dc549401d803e006400e810100ba0f5c2fc802b299a05cc8ef93eb02de06fc08280b305de0bb494299691802253c02a826f004e4a2c79f41058bf200ac0b788e907ae11f42bb8def2c0a4a1c1d7405d803a1c4400c802b299a54a4082954704f611f404785790ed631441dc90eb037a0172082c105003a040438880190056533405982ef05da477c9f592851802235402a928b0d365284a64855f040d041600e8101003200ac0b940d5856a0ac41a3986c803b00641eb87110056063c099869731621a740b4834b1479006600f96d90032066c06a801d003e050414c86f529ca0d5445387f9248a0fdc393942317b10356a66801d0032035408092fb08fa0a643408367003e1f1c04b8105195a229c3fc924500a62fac301962b17cd041606a81010032533400f847d0f8e0d9c97d8681053200746f7830d195a1a7445386ab0ff249141fb91d72c1503563888697008e1a4c00e80190cca0a6400f8c9f25fe066c8bf8cad114e22bc3fc8829076a4914b11813123ae58aa00ec0d5020a0504ae596d303060074395801f0b862d0a0c1c019003e066a00ec71116422cf400e81e481ab04140a095cb05325b4c00c87110e72060c04b81c303362cf458a8b1d15fe000434495d5034a0e9445388ad114a05fc43587e311161dec892880301aa0b34b15836506ae3c4c0ec41c3820a1c9cb6981c283071c9c08296d30306070e0e185c3167d070e39394f70b862c120c1c019043e04140a095cb0e222cf458a8b1d00021a24aea83a3115a0f643bd995f2f1a014a082c105003e16dc00c4105803e006438894cd3232041497f868f06ce0e8c6568001115e085c59e882924920f9c587410580a6007c73a80190306036e5838b1729ee2d2a064d667248a2a5a00cc01f0032035c082868f195a229489288ad0ef6229c43587ef021245fc14c809702e20354547401981ae041400c841b0d1e32b4456877b11161f8c45387f90fde04248bf8299012e2e1c0b894c3071a0e4c37389cf02fe2a9c34781c32c561ab433c82290c22183c064806f05520fec40c80db06ca0b44aac86d681af041437d87270d1e32b4456877b114e1fbc0a0829901ae05c4a6185c31539035e082868f01ad04163478cad115a1dec45387ef02120a640b88ae680331a3c65688ad0ef6229c3f78109053205c4573960115a25804352868f195a229c3f788ad0ef6042414c817122fe025c0f984a1157622bc41488ad0fc61a3c924959d06c60fbc00c82d1020a07e43568ae283f3229489288ad0ef6582cad686d70c220ce498a41f38e2204249f5868f195a2294892869702660a3cbb8869d3162625c07988e515c62aec4f88aae83d30d741b18ac083b318440ec86130f2d074e1b18a98834b1a2415592752ba9065e37998ed102e119c1ea881705ce59ca0c7d1df32cd062e1d28564830f36bc02341858e1e338a0c1c0970c064ffcc7688170d56582c34085b9048e011a0b9c5f5038e05be1eb9209265d04c65f39795193104562f3809681732de45ef40b58d22011a040c0b52f4d01de03183ae80b73a3485182fb206100c63868765000a45840d280b9006a118402d9147006201dc2fc86452f4605bc03240778062069402d81e7228e02e43869537006a348c0be81a902165e8a018c05b017200c4325864f2215016e0c781a503ce02e4018916100ee09d40d3825702621c34a9b805b0eca12840c18625048203e420591313026062a03bc0b9006a00dc098802322c200140d281e704ae05f403b87c503a61c3495783791a2e1a04040876524fa5e8ca8d806500f2136cc6084b9008e04541cf8a4902e6289412f8a2c82e707a41ae9679147d045676184ab1a4102e609881a503ce02043b29725022a1f1412b80b924fa120ca8d8057030902e605c9725022a020400281e722c2011cc09836f0262016c0d3818a822b02e40f38555022a34d413a864b030d045638681730c4e045405c81730ea6069404081e7228e5c940239813000a0dbc098817f00b61c340d497dd2aae15ec22081f30272076c4268959157a12cc7a98d931b46358494b8da882e706948a3972522c2001438687652b5e05cc32b840d0bee46b4bee81968173001405c40a786c6029a0fbc6f7195d069602d866883130694a96405b9a2e4584040870d27d6477c330805b0262032c97298533216609a02dc05b0102345cb928047000a0dbc33091df27d601dc3869211268e0ef40c4914b2aae194488e95af3066074c96691e509520b5c0f8c35d32b6288a0c4cd1724220204002836f2e4a011c33091df268e0ef49f594dd00ee1c3439a910b0c4e45d40be80ad22f23da2056c1a91a62273202dc08100ee1c3402d8c532d51029eb9b92488103029c040966b0c8a02b43b2873706161a72040c0a7015a01dc38687650aaa062432287530e6e502418586a1299a65942bd808083bf358c2e68dd2831306243b286570bee029c8b0870d2b5e4ebc002972530660eca0c4c0a70aaa34d43258123030f57e438a40a7814e04c6b92985a814f029c06580ad0cc2345a065cdd109c2011a053c0ad22c2345c179870d0eca18e4ae592e5242249f4c13865b0bf24f54b9286612bae011c70491590f3a10d4220817f033e578407d80e3000a3f4c6bc93490d323e345fb8f2101962924053813120ce129483441318956) (ReplayFast.packedGroup 6 0x5334676416788961d4c11e416580365dfc2204147af764bfc1ec977f00d61da48ca866525d604dc1f482af29120b840a3949f29921a6407a856103aa05640e7815c82b33c5c78e85cd1d89051e3b49195055e198c97f977f00d61a6c12a852108be250407281cf02ba23146c6413d80361d5a052c0db014a0852041c05d130a040203acd5306a63d72035c8e9000a094c0358005045a05243b482772a0a051c09e81652a66020c0d881dd07a6096c098872702b264e4200816700e90566474814900d600140cd822d04ee051c0b29533010606c40ee83d304b604c438385ff0ed254149ea8027042e0a042258159069e1dd4703836c850358241f08b5483bb06c42ff806b02920594a99808304ee23a4002819b028e009c11680df03ba497c39a82af036a096c14282413009096e3b4801b0c4a336c8e980f883bb01ac00281b10bfe23a40cd8027037a58243b482772a0a085c32286a503ba0ddc8cb818e836301ac0a481652a66020c47480050336051cb04876904ee541410b8027045a196c32b857504b60aba0b2c8e900d600140cd81472c121da413b9505042e009c1168165055e06c46fd865b0aea096e35282cf06ca037c86781308363059409e819f0c8a0aa412d8521102e0aa4474827700d6051ca278149000a009c1b581b105022d4a154c8e900d600140de876904ee541410b8027055207740c742a980d60014c1881650bfe1cd40cd96090ed209dca828217045a1a94154837782620a14b9c42a984ee1da400d8625084e1bccbfb844a82cb01ac00281bd0ed209dca82821711d2009c0ee9195031d04f60a3806b0ed209dca82800511d2009c11681492a0e3dfc9ea8e2b027a61a450782a8828f01ac002814701be1cac3b482772a0a066c03a806b000a08b40b28131028e037c47480272c121da413b9505042e1a948678371855e54ba0b2c0f501c2189c1b2414791d201ac0028027029206f4b04876904ee541410b822d028e066c1a7837b06da024409886a528ca0594138436d837a063c1b596a706cf4c0c75942cf81f20f4c3b484012dea056212dc23b24be032c157855d289e05f4185813f234906c63b482772a0a23a4ade80c320c645ac32d80e101ca06c418582ae8467057c1ec87690bfe18942e7842709d2657422541658d0e201c3f082ab0e120b3c1ce807902ca54ca0eec0a50d46066a035c8e9000a01ac013409ba2b2096a035c8e906da09dc0a4806b2a0e3dfc9e88e2b013604f49e9823307a661a4154406b800a1a5c002819b2c1261cc03592ff2a5e06f4157966720f6085a035c36d30e607744748005033602d413b818f27d60d741b3806b0d4606f21b3c7690bee082c93e865713620f4c3bb982d1ce507761b680b504ee05247e881dd03c63e4c72593d106cd0db6474800504a50dae0de8369853a063a1b3d44f2a6508f678c8efb0d963c7a0a0d76317e6161a099c23d026618040a04075837a066c0c78075042d0d9666d801b2b5d0d7e06c82fb06050d66671894080ff128403f4047890e011a1abc46b008d0d56255804686a712cc023434d896a011a1a2c4bf008d0ce62618046866312c4023432f8982011a191c56b008d0c862528046863b12f4023431b898a011a18bc489008d0c4e2d68046861b172c2fe430b8b9618da184c5cb0b3507562e581d483af172c0eb40978bd2025a181c5eb012d0bfe2f6809685f713e404b42f989fa025a175c4ff012d072e0e5809685bf187c04b42dd8c56025a16bc5d9012d0b562eb8096838f071c04b42d18b2e025a166c599012d0b2e2fa8096855f17c404b4061a99a0182139c709237d00ee22f803a839b03940e6406b85e609ca006c06b00190aa63b482f8854f53349b1426da99a0d9a008c24b002102ce059826d0d4a01cc10142a38ad2080a14ac6f7009a3312142c13103360fd406f4017802e011a13dd49126a90706a6683e2803300640e0427580320fe2026c0190099024e00c809283df00640f7427380326562138c019192d09be00c948084db0064bb5426b803230ea134c0193265097e00c8bfa84af0064ca14253803260ea128c01931b1093e00c8df4848f006460f424380325102120c0192d2108f600c8ca2846b006449e422f803226e2116c0191341089e00c8c84843f00645f8421980322d5a10bc01918d1085600c8b96841b006456c420380322d02100c01918d907fe00c8c1283f3006463c41f3803229ba0f2c019145d076600c8b2a8387006458f41bf80322c320dec0191699069600c8b84833700645d1418f80322b920c1c01915f105de00c8ac282e700645dc416f803231f20a0c019195104ce00c8cb88263006464d410980322f72082c0191565040600c8b7281bf00645f440db80322aa206bc01915d9032600c8a9481670064520405d80322942013c01914ed007e4ee9248803b3bd404b40198032007c5a7801d01b500660598019004e01cc0a08299003a1a3c5c38be70192014c4748cb500ba0ed2064c0b3003e1a3c65688ad0ef6007400c802700e6050414c8b8717b25e345f340b3804e006403981410532007c00e868f195a229c3fc962280bb0d8c06f40278032007c01388e900ba1a3c65688a5224a229c3fc8109003a300c04b829900a6588cc7e815a80bb007c06b40278d1e007c3888cad115a1dec45387f90fde042414c9919003a)))) (q (q (ReplayFast.packedGroup 6 0x6c39880710eb20f847be818e80e30abc39485ff00e213a4350869b05a61aac126818e812b06f400f8027055e01ee3949609011e22d412082ac80ef0d4c6b4401f803e17ec0ed80b3001601dc03d408f8d4a085a03dc6a5021101de16587290bf217ec033c053012a085a00fc01f2c1201dc00582cb01be0ed409883e700cd007e2fc82cb0e52582439788290f461dec398801b00f60ed400f805280f701ec2fc808e813f0a8c029408f8ad2014a03dc2cb0e5258243978829116a48bc00585fb0e6a1cc4101810903fe01ec0b7801b011e0d441f087570d5607dc04ec68704e1023e2fd82030016042413792c880f74b241be87352bca49c408882f50419019e39488b5224a467c36f806680ef01dc2fc82cb0bf601ec0fc8601040101ee35287310bfe006c3ac83e10bf20b2c03d808f05961ca400587350432087c1a883b480f71ca403d808f8c02014a03dc219076a035c1b08e0080ef17e409982ca80cf01c44ec874280c702d405086d8804b0b7c329401da3be5bba005c00b026200ac0c7801d04e21ab411c8893224a56343078226803b071c00582cb003a027c06e80e701d203ac012814711d218ca00ec3d705961cdc005801d11d2018c05b802d00ce1bc416683cb079e00e41a1984680cf0f5c165802d016e00ac04b82ff0c9a0bec107921d01825d8c62e406391d20f5c165800b01ea0b7c1db8096803b0f5c16587370016018c00e82f9019a051a031c3d705da62641e6401d859600b41eb80b700c6487462e8c0900720f3c00e94052ff9018e3b5825d32d9002e1eb800b038e0b2c05b8737005a018c04f816702b9018e16581c707ae051c17f874b221900b616882eb05fd002e00d802b001653341349547005a1d243a5869d0d360bbca24813a805b63fc1eb802d2ea60f2c1e482ed05de01dc047866901f2018c0588066805b0e1c016807788f6120462e402d870e0e24c7f83d70cd204b401683c700ed00b61eb95390cd2023c2fd83cd01fa4824069858680171ca4b04802d0176002c3978801005613a435082b5013a006c3788ef1070e0de413883a3051e000434b827504c65aaa005c4e90d421d8caa380f100560f5c005801b201a0f1c1c4807a817704a405d87632a8e03c205dc02b07ae54e40a582d3005a13a439482712c121e8c3bd815907961a6c35587492a8e055c0b18239017603220acc14b00560f5ca9c801b05de512412087292c12227c43881b30ba217fc3ae86ab05a605640b1c183049a30920acd6090e52227c43881b324f6089a0abc0db02b205ca0a5d93d005904a6015836f2ea60f5c00d95390ec610140a596ba80f70a3c1d2807b0d2e08240ab80d2805b00b401582410e520f5ca9c9609003601c4397889f0bfe200443896bb0baa06cc1e683cf06f21a8434e86bb0e92551c4a081290192014c0ec8287040504a622f96aa805b00ac120872907ae54e4b048071113e17fc43885d5036604ec016803500461a6c35580d323be5bbc332826b11d5034e177809d18024cbc334402dac1209041eb80710bfe1ca444f88710baa06cc00d809d01a60f046048759005a1cc40b240d3ac1209041eb80710bfe1ca444f88710baa06cc09d801b2d765d4c1e580d302c6551a069c3d72a7200ac12087292c12227c43885d503660f2cba980710bfe04ec111801b2d760bbc04e82d303b60eac0c287310eaa1aac0698039025206dc3e183b5044e1804306822f03060ca4abb40d38e5258243d1877b02d21a040d881a501a506c612794d6834b5824b8a41858e6e058e954869a8277006c01583d705de0bb404e86990eba1d5420683c10e621bccb32813b1282058c0b3d20902cb5c2c334413b89e603e407e80b1041e0844133813a82c7462463a96f282bb0ee401c874b003902ee05d820c82b306941438214829710dc9de4147838e0b2c18140d3984a29540ff409187b2051c0a5837101a653348a58167012204da069c3710296051c97f83d92efe034c0ac815d0cd21a6c23c894082b3034c1ec81850632058c0a3837125fe5dfc00d815902ca04e20c2c3d901a6536c0a58ced0ed2034c8ca816306e2052c0a3866902ce189c29094a082cb051c069866908f24bfc0a58941039a03840718163028e4bfcbbf841904b205620b1c5b301a7058c09b81b102c6052c97f977f0ed20594069818482cb051cbbf814b07b209e4132914902c906160a582710ed219641578687030906c60b1814b25fe5dfc3b48277039e04dc069c3d907d2034ca44844a82c7006c8cb815f037a0a640a3977f25fe01ac3b497d902b2191c1c982410fee46eca6682328297051c2ba80e525fe0f64bbf806b0ed24654c7681b102b2073c0a583e90cd2144c15a847f27ce196cb82843d02c6000469e82b91db906c631285592a15052e0a581470aea03940d8414b81ea039407596da828f09c434b814b028d06c613881cf2642081c3438146831738541094185828e1a5c0b3d77f07b24bfc0ac815d0d3606144a04165aefe0f6497f815902ba1da4a66952519da253c07c81cf04f2062a0aed49f07d10566035876902be006ca6687550eb20d2c204894f03aa073c1d2815d1d763c0c2e68eff0ab60d620a3d2ff2efe01ac3b4814702be006c0b281670eb25aec3aa840903aa05642ad962f1281059e0a38165232e01ac3b486470c8a189c31283d902ce) (q (ReplayFast.packedGroup 6 0xd8c5cd8b450152321c01897252e5a014c191824b125a0f0c4128add0ef65eac1d840a986c6309c6414005800a002a052d5cd0001027e37b97030492294a04ecddf1bb617346b24095ad8615fa049c0bb1ad1024687c85cd1f79023e15589e72b12276a043cc8317522384652408399062edc3028bbc8103021c7f5407b8e764242038cd531b7a0214035c5a5190501a60348321068a3722034cdc706a6438a033cdb906a60d1485891e1215d0186005810b2a8e15fa02ecda7068a422202cc4952d3d012695380f926324ef201fc0a12bfd00ae37b832304c1009e0059161000a3fdc1898b6a803f062400b4019a2060d4c6f24015801e37c2009c0170cc2032a007c0f323a9002e0de800f01be007c009800b031d004e19281368017003c005801f05e6009c06f836b07a60d7400987270e5200fc09882170ec6036439b401380a2066a007c6f700321cac1be800f0e5e20041c7801f00d60162007c00f001604c40138013044d003e00586f7003200542ff801f001e012407e863904823b946f04015803e002c39586f700321e9440288b5245e006c00a872f10020eac1b58070802b1d8c3ac83e1001e0eac07e80832afe09c2005c01f002a007c005977f0056097c02e807300cd0176005802b01bd002e005825f009204140288100809315c40c7401f876a017400f82990092003c4d4836a8093007c02e813706d5007e1b1805d037a007c01386f70032018409881370e4e063c39786551c0201249e188290fea05341f884030845018600c819b0dee509cb3387290ff2057c410967700a501760de80df06c61bdc00c98750335013617d8532803f002c0de8019003e04c41da80f7033500b617d950b06bd007e0de800f01be1cac37b8019116a1cbc9178801003e00b40348176805b037c2b881bc803f037c0de86f700321cac39788010f461fc445a922f0f4a22540078503003e076c0168235009a0b4c9fe934d036608841f2805d00c2036c1b0829f2ba63694abb81030152150405f406180321bdc395872f100222d49178069001d01761c8911b02924e3406d404d801e4b2414c872d018100b637b83008033533400c8639009a023c136807300c206f401680df117209046f0960f055a0a643fb8070805b583406c82fb005a1a6c350805d00720b340a181cb022a1bcc82f801b280901c692280de80c301cc13680332ffe0b9403098f308fa1a841ec8251061e0c8c17d825503ae033200cc6a7003201c4134818311d205dc1b180d1001623a40de86a702ee041461a80da80e301cc0474019803201341ec8071009a0064048811080e3082c029401980320136353818e803306f400c804d011d0186bff82a105ca039a02ec47b2d9e5bba016c02d05fe0b3401c404d826e04c41da802701be090c1be83632492020441081b5101a0beca3f95e48033003c136805302be17dc986824104a2037c15687f701a2491200ad8ff001f06f40078639002a003c0578018801f014c0de800f009a0174128801900f6057a02ec76100e21cda026c00f0122014a007c05d001e018400c806b248e1fdc3ff87cd04e223a40af8019012607bc02682ad0b1a035a049c1f307d60802026c06b02be1abc0f7400f80a601ac474804d001d017600c808f00ba03240ec836106de0e8c0df8cf130e9017602e806183060a7400c808f2591017600c857100321cac0478177041a02cc96482990cca1a040fb400f80360314007403f8dca0d9c1c6401980c2025400c826f041a080c01f86e52d5a1ff43f8877b013a05c201fc019040608340288214803300640058093011e027c02e86e3007e09c435586870da6225c44297310335017602e83690149017637b829d27865bdc02e40a58dee071406d409f803203c495a8093011e029400594b5013e418c0268cc7052a0274a1740a5803201ac08440198016024c1b783a319e6023c678872f100220a40618019009a04a4b3380a48253030414e91c102ee07940f1842281874884061966901c60accab1410981e2002c831804d0036003a049c34f01e2095a01fc093007d02560308109038604141ae829d04e21a1c04a868706ba013a04ac7290dca057c1c6805305221ff2030c0610e52037c0de86f7011e1cbc400809480c3037ca668061102e62841c382eb0315044635281f881fb03648cb40f9a77a10dccb940ef8b9a3eca075c3531ffd03a66bb83551ae9039e18f85230d410376115983e814b029402e40d39a8a3c641a68f0e819b0e8c73d8fb503c23c02063c033070e46ac1468e0d307d030614e80da8177378c2e68de4816f0c6c6de407780ee3efc18d8d6480ef0d5403b40b3816e02cc13840b78d560eac34e8761027a006c9a481390ea902ce355869d05a6140c134815f11d238940f74071848e06f4038801f017605cc02e80bb0166023c125801b0182036c398836124e602dc41385ff29b103062b482168177023c0598731003602ec3aa87590d560f840608361031d03066fe94e1268902ee00f801b00e20c3416e82d505ae1bcc350990f071203bc15a817d06de095c1d19512816f1d543ac86ab07c2238a059c07101661cac03340b380e2533400f830d01be62842d9881705d6385204ac0c7016501c61578247048206f404a801b055e023c03887292c121cbc40080df0167065cb8385b280e3023cb0482af0e52) (ReplayFast.packedGroup 6 0x21341a9899c810f03ac6bb40038006033a03cd3550ca5000e04180d3000606240d18079029649f40cd865b22de613c9aa80ca80f3007c029405b828206d44988086803f000c04180d30312007c02d80cb00f20d140d18d770c7a3794068824b0332023c1898083002e051c0bf935504f645bc1d583d70121016e06880030626020c0698189003e005c0a38661088247840fa805b2d42318437b803e80b7020c0c48073226a636c08a81c7040a016c1a98db080f3007c06980830006062406581a31ff618f487d855d01a2092c0cc8f6f0626005c0a3817f14e201e487441f5997e0d4c68340918e6e4a540fa8d68811f0d146ac40798756076c1eb92950e6e07d47de401f8006034c0418155003e020a024c09121f5000e069807900050016002808e80630014024400b8062002a0cec19d0015074e00281d2815b001405641e9800a07a205cc005017105ae002816a837306e4005410b8216002a0fcc005048907ce0028abc817b001405e41ef800a0bc20f3c29b00150796145800a83c300140fe41dd800a2732032c00500c90766002975c83af002c002931683ab00146bc800a83a30014b8d41cf800a52520e6c0052555072e0028c38838f00146a841c5800a27ca0e1c00524d106fec25800a837b0014afe41bb800a28da0dbc00517e506d60028b6e836700145b541b1800a2de20d2c0051cf100a6002802883371f140054197a5fa002a0c7c0051485062e0028bcc830b00142474183800a2ab20bbc005185105d6002981882e7298c0054171b04e002a0b7c0052ec505a6002911682cf0014a1a416583ce002a0b1d6490015057e002926682bb0014a254159a342002a0abc7250015055638d800a829b1d7c005414b8eca002a0a3c7190015050e0028c1082830014208413d800a09fa09dc00506e904e60028372826700142074131800a105a096c005170504a60028a98822b00141b741118e46002a082c721001503f60028ac481ef001456040c5800a2ae2061c0051861000e00586950006572c00280c31bce362c1628db106760dbc97797bb3129030e04180052bdd000e00586950106000c0619013206a362c15f80c48007002c0028695010603dc1b793eb0006041207bc005001603dc041869501fa57bc082cde71b3a0afc6d840fd81064e4408840f78016020c34a81bb22de379c6ce82bf09ca04146d84079800a01e406680f701f90446002808329820a8408481551802139a084c0050741041600292ab093d040e002901881fb040c06680fd21560b048224103819a01e415a84e531961a7207ec2bd01fa002c16482c30d2a40d207ec2c901fa572c330907081fb01e406684e681a7002c011869501a503c6c3e800a81cf345c00540d39e32039c0698ef881cf0afc1628eed2b963b82011c0e71e3203f478783531a8a008c9e68ef902023bb433080f082031adc8ab40fda3c2008a07cd15701ca4c8a011c00b0106039c78c8f0d06423c3c38c802301f252442328463102e5aa433440f99e1a0d146a2808901ca0c8424b8f0e8047008c77c80e71e323c341a28d4506423c3c45e8eed00aa03c615b8ee08047001478680e71e320d146a283211e1e22dc01192ab092d039e07c80fd01e23be400280e681fb0cc478740f181e203e618e8f0c81e34fe43648f1a81a7001407880d301ef4aac8ae40f1801600140698f19299a55bcc12811d06de4aac0ce833f067a3bb4bdd8f1b1e0e19bc3318c0103922f32069c395000a3c646a280d3065e3c34073d2ab2645036e06d80df8022292206dcb8f00e62a7a067c005019d035e00298870769034600283b4819f0e8404140cd8d2a002a064c0053235030e04180c320e20b1c1628d9d018b4e440e840c381060aec15c82b71bce4e4485540b5800a60dc58840a5800a0ed41f68b068107002c05a869521b200140419027058a0b1c15d908f1b7e609400040838016458400580b501061a5486c40838016001434091a1014a513cae58001057e423cc0c92692556436cbae86350cde3c2c04190d6814b030c86c80a52b96000406282bf211d0316005800501860294ae580010e461bbc86c916106de6064183926921b6467493c866f179a42ca052c0c321b2409c16282bb014a423a061c00b0d2a02d2060d161001502fe1ee82cb278102d605f80c1016a36fa060c0bf019e000406180c1204d030e05f849d01ca1e72060c0c1023a0adc84740c1817e63ac04440bfa18e002c19883531b7e0c848b090bd317e436485e93cd211e038c17b82b7066a000205ac34523c242f2054c00502825d8c04480168147002c34d926d2a1653240ba4011800a0ed405480a300a602d4ac88b0700a60c4c002800b076a014cac886f70c0a1c9c00892fd171d02d600580b52e4a02a405180bb8626014a05ac0a300a602a41898005169e2e941da80a300a6092c00283b52b3e002c3fc9667053209f2051c00b0062028c059cb4f0016001401880b318522e943b28c992e062b9c0c883d505ce0fa2059c00b00622e940598273193102ce00283b5100e208c92440a381462c1c00283b507da028c4708b4a814702a4059800500160ed4051860f055e17fc1bd83ed0eca195c11f951d117e207a059c00b000a1bdc1da80311742562461480b304922a7a059c00b006204da01fc0b50d4a00fa057c355109902a60058005076a))) (q (ReplayFast.packedGroup 6 0x400f98bf01ca4c8c9e8811b01c2030416d982b07ba0f54013801b036a293c907944f1c85008e0718013004203040548665054a456c01380528027196c00994ab0033046c0ac90a70705004e0a586530bf2004c01581bd093600d48b789ac8027005c0a380132002005c009814b0ca60abc2fb80cb235a051c37992af0611004e0a586530cb617dc01186ef020a52ac065801305260abc00c939d039a023a00cc0230296194c2fc865b055e17dc0658019235a0374012809300ee0d4c2e69100804b0d5418d809c8047052c32985f90dde196c08282af2306126c8f0849d037a00d401181a701d60092010c03709360082012c049068a024a010c025005a075c00180210112032c01780e70cc2023a017c19d027500b601280e70006008404480cb0cc203c401b802f18120a5c17482e30272023a012c037004200bc0188c0900060224019802d036e0d1c012814b002e004c91d815502190096012803300625bc4aa380d1002229e4ac48a74806700c401296f107c200ccaa380d1002229e41f680de8067008401b8733029628f4b16815501d100c60018021011205040bb802d805a0c6c1aa8dc8805b372c1a990e6805700ec04140258006008404480ca8047052c07a986901ba009200fc01f06aa422a00fc0bb03e500361aa8fea800700b4001811d023e034c01580af001a3ffc7f183211ff619840808fcf056e3f62006c0470006047c006801f0056008c0f180af008a0084016808b02fe03840699223006600dc0178c090062047405d804d00ca04acbf193590f6501360f1808302aa00dc010802f18125bc433081010a06551c14b818105c63d1c0f88f54808f00dc07284970006047c015811301a6392400683ab003e008c01980e1006e00840178c09006202ec9118e1f2fc61ecc3df93051c6a00b474683211d1219840808297009a0574742402b81c2034c001811f001a00cc01b8021005e302401880af008d007e01980030042058400f816f0055011e02e802d0006047406980ff06aa3fe408080468063002c0b8873530d2059a015c037005e00841dc400d805a000c08e80d301c2038c01b8021026600ac00580c1003e0754aaa98130116067c018800d008e01763208052808f03fc1aa8ff91fc23f5c33082b71f9900360018021011605fc089811f01a603ec1418023009a3ccc7ec8e491ffe02ec7fa812b0666011418a8047001901360018113023a047c02e804d1cdd0176001811f00460084045817f017601140f1821b0006047408f828300ba140cb788065310a04ac00687b506ae1f4c0ca90a080cb3dc41908f6e80bb06047aa804d883a0342018c003005600dc07181d52aaa03840998113023e0174b7880310099017603490e706424392015c0030042022c02e819f0056047c06980e5006e125c032927d02e20abc4a080a280d303fc1aa90e280cb038c07280e1026618d402d81771fed017600180210116047c06980e501c200dc019849702fa06ac0b0819b0c6a006a015c003005a055408e80e101c604cc07286bf056600ac330817715a500ae0158668805b039c07280e30d7e1994015c28d0d39007e0c480c0803703048f3802700b5000e0018669003e000c0728037092e032c01597ff004200cc0308161003601a401b8021005e007c604828d00660384b3f8e4500ca00b406983d1267246140a3961902a602b402e4069801605ba00dc01f0006039401b8497019600ac030803300420a34bff80e30afe01a404a98b105f6006c18496a880d31cd406380d88057008401980e501c6052c0a6857f0d7e0a9a001c0e52de2000c28d802b029a5282015c0e300ca00b433080cf0066008400f96f12a8e058406980e13269000e01696f100ca039401b849701a6038401981271de602c4c61852d02e264d4340806903ea000c0438053139e00ac05e40e9810601a6191805280cb00b400f80e5006e125c09281170196198408a83d52d3500ee18d83551b7900b601b81872de2039c07280e30d7e008401982a7003f007c07380e501c61afc00b812523ce00dc24b80e1006605f415980690c6a0efc0b58dac803f00dc07280e101c604cc24b80d300660084159801f00360534005816503aa058c35585ff005a04942bf9223035205240b09135227200ec14c91852352162c27482fb0b9e21b443791b50ef60e4c546823902b500ee005857f029a44e4334803b0d420b4c4ac80650e562f82032c0d1109a071cc6d8353197655da016c01f01c2030401980d300ca039401b8497003e034c0198021005a02c40b0402d8196006cb1c401f81c2038c09980e5006e125c069803300d200b40be8635030a06a402d80190292007c31f80e8816301cc0588115024d00b6034857f004200cc07080e30266034c0be8185035e06a40a3815502c244d4a1c802d0066038c01b8309297a62c2034c14b01ca00dc24b80d303320384071813301ca00dc24b857b2de205dc03440b9817206c45cc4199a4fa5bc406541858212019c4f7818480cb05f403240e9863603a2069c03701ca125c06940eb81fe0c6c0ef8dd681a7034c091811b002d034e091811b0196048407186610566023a067c2b30212558a00cc01906360d546ef40af81ca6412047c0af011d02460088a74809b036402640318016053400d8037006600c418496b880f3052c9a38078811f) (q (ReplayFast.packedGroup 6 0x6e00c80e700a22b9a00cc0e71749005e0528b4e802b004452b4001950a0002009c19f0001003e0aa8000801b051c00040098022289a003c727007d00160848001801a00140008006800b001408a4001800261740028159022a0024322800f037e5f1403a8015004a1694009401580020024325864502b2003c0df97c513de001408a985d03ba422a004c005022a00240128013062e07a2009c00503e500260028001022a617400481f321150026000985d2192052c08286ed00121684013860f1eba193ca278096801f0004325864503cd000600680050002045400340018106003400280170002000e3ce94dd23be4fac02a800300710006041800d001e0d5407f800121724d74009400182b2003404180170096571c0808000801f0d5407f902523c2408a006c03d001a001408a80cd032e00542749770801b01f40028115019a198cac091f6800b00bc00c801f000a0734019400580420014a27801f005e0304006817902f600d409f80f30386127cab086bf003500360108005003e00bc060800d006e070c0ba817d006a127c00780012f6a02340c5400f800a006401b81c302fa00d424f801f2c32057ca9d80c102ea0034010944f005e0c4400780cd0061006e00081350036062a006c021000a513c00c83d5001a0f2a010c005289e007c06081b702de5fdc970814104624672002c01f003200bc0608005020600ca002c01f005e0004060800502ea00840118029039627bcb7083fd026a18f40e24029818200140108023005605d4355801f005e000400481ad035e0524014805b2ac604d414c80b5036656cc463967c8053456caf081fb0349008601e8018800b006401e8021303e007c0178001006e070c002961900521a7a002c0090182073c4f780d1142627841f68004806f007c00c802f006703348fb4021803e00bc0008033004200dc01d8070806f00dc00c801f0aa603342724037803200dc01ec0cd02b100de010802f003200dc0008033003e0304038803b280a65cc31a92f3039208dc0d783fd017e006c0fc403b8012026415e807a804300bc00c803707aa5b340008033003e070c0e6802113d200ea010c1cd038603040718121024a58644f780830042052c61799388043030431a8021038900eec80800d8dde003201bc001018200cc0c580cd025d00ce7ad90b700d642c2018c0090182055c09787311906062cb0e8096803f007c06081750386073408e81a0801f0304007830b02960abc39b40218c8218ec7f7401f803e00848a386628043007c00c866308fa007c331958102b200542748083005e000406081c10282014c31d950b01da062c85a401f819a0066060801f27a2026c003814b02b202ac00c81e5055e5c143ce921101c203941858012803f005c0418009018200840a5801f038607840ec819102d2019a00fc0170106617400f80310cc200bcab1403182b2008200bc563002d00be15898131e4900961aa832106a6020c84491471b4d0026004802506924c42012c2b30013030400480008037000404c80850cee55b200ac01b00de001c0608025005e0054a5d842f246243440218e412862581c07d811f024639f40a78dc1006200f403f8781068204c485a40158182006c012802f0106043c29e8033006e0004193803b0086501401190d5002a156401886350f7208ec7b24043a1be434434c816c80770304017803700020c9c037800f21be434434c989720fe42d414487e71f6e513c7b0822506ba3cea01bc0c10566003c1a490de8067020c060801b004a1b2c017403181823fbc7f6800f0ab24d9440d86351f063fa411d8f2d056616944608000805f42348488559280a52ec00a8023103618d40418fdf212a421c11d83370f723d3a012c01b0182167c641802d211a017c041842f0a9e5324c2a90951fbe18f43568ca48037001c060908b0036020ca5d842f24624324a6490cd2c0e0cac01290c52862390473b80fb023e048cc0e8dbd1fd600f410e819300fe1e1417e4025818210bca6490cd00660304a5d90c9005e10bca6490cd0656581c26e84d7006260746de90b9020e0094305860718dd00be017842f01825324866832b006200ce36490ca8063151491884dd09ae60746de90b9020e142473b8119004a08741118feb1f6607ac09e402580860c14040878103a205fc03f401ba116001c060810f0d9e1b2c86590cd30262df40118001219201b4193853f0c7600bc1ae8025218a141c282801b1cee42e47f593e722ae08740f681db1b7a1f3c98340258d32625c83e90b104520cb200dc4e90a0e141473b90b927ce07ac07782cb218a141c73b81eb05fe1bb4006c0cd0221001e010801b0afe020c19c8355000e009485380f9001a422c32080a1005f0d8c0a14025803615fc041835501fe42e4844948f0d96009200dc02127a2030400d8033005e0d540188f87010500ce8c195b880634f441aa83210662020c86090bf2112047c908859f0b0e07cc2a797050a6900be845802d86c6034200dc0c1228e62fca02801a804300b404180178042005a016c0c130ba15fc00f851b05b21a6a015c059291d009e2ff860f055e052c32b402581fe430a011c00f286500860108355009602da010c0ff063636ea00fc01f1b7a0d1485c401f86420d4c6dd401b80ae62fcc60811b0046198407293230042038c8ff80130106) (ReplayFast.packedGroup 5 0x26034400680070002002400580032ad200141f6800f15f5001e00080170012002c37b8003177a001c5ca400f802e0a7400083630012002c00193772d4e31ec3fe877b00c500160028003000255a400b86812492029c41080a10ff22e54b538ad680030d8c004800b000617dc0068115003a01e4007810b03160504000400f80060242000c00921320c841a99097000236a2006c0030012002c64c87270122005c37b8073007e319a004c0030176320a000c00f0001000e068801901be005c001800900320044002800d001e0d8c020867307c21d64bd48014802300440204019801e005c001800900320f74039801b0e6e0b2c39480130dee0d8c020803f0ce60f84635800f2f0a2f6200dc01700061bdc00783dd00260bcc39b82cb0e5200fc06d40198dee006403987390e4e004cac4803f026e02e200cc7392b12004609b818e8013076c00840038012006c00c80170006027a00dc0190021002600480198032006c001c017000a045414e86f70006034200dc019000a002cc6d4019801e045400c80170dee07bc009801b155603f41558673156a551c06a8adb19ca00fa00dc00f0032005c00981ef000a1a0408a829d2e061a9c9648b752a8e013c5cc8061014233e200cc01b0032007c1ad81d2803f003c356801700360544002868100321ce4393814513ee07dcaa38a34803700643568727002e1bdc00286812ebe04a200cc0172e06003c00286810026005c47086ad06f60aac49b87390306551c06281bb01420632007c00f0009005e009801700165a840294017969e005c06b4013819a0012001c68103720d84670866119ea03341a280031979001600d8013000a199414c872701ce008400c805126ee238400f40198042004c37b80050e4e008c0968f7d00322a9a011c0210036001407386870d5a5264ac488cb0ef65c6409b81288043004c37b80050042008c0128019049204a2012c0230042001435686870e4e004c37b971503ee1a9406d402380422e8200cc0190035008600283ed01a1007e09b80f6803700140b480130cca0a6463b87f7224a0014a4c80e70282004c332829900361cfc3838b71203a04b200dc0050e4e004c37b88010e5e199435586c10d8a4274064869c8033039c09b40138026035c002401381ce005a002c0e7169e034400c801b0e5600140738013022a5eec92c839b17f205d49ff401386c633f43329919053233949a282c1072e32f40098cd08037039c00d801f02e602ca00fc0e7003e1a1c64c401f8036008437b80e7003e01cc0168cb318d5008600c80e7018632dc02081370369007e073801114f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42063 : (runProg 6 (evenMask 217) (s42063,get4 s42063 0) p42063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h42 h44 h46 h56 h64 h84 h90 h91 h106 h107 h114 h115 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,Z7472,(R u1 Z3 1)⟩,⟨Z692,Z4842,Z692,Z692⟩,⟨Z1581,(R Z5589 u107 107),Z1581,Z1581⟩,⟨Z2402,Z6894,Z2402,Z2402⟩⟩,⟨⟨Z178,Z3759,(R Z7650 u28 28),Z178⟩,⟨Z809,(R Z5031 u115 115),Z809,Z809⟩,⟨(R u114 Z1757 114),(R (R (R Z5754 u42 42) u106 106) u107 107),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2666,Z7002,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z337 7),(R Z4218 u107 107),Z7818,(R u7 Z337 7)⟩,⟨(R Z1100 u30 30),(R (R Z5314 u90 90) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1919,(R Z6563 u28 28),Z1919,Z1919⟩,⟨(R u57 Z3022 57),(R Z7132 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,(R Z4519 u107 107),Z547,Z547⟩,⟨(R u57 Z1248 57),(R Z5436 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z6795,Z2078,Z2078⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7522 u28 28),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z4888,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5616 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2430,Z6916,Z2430,Z2430⟩⟩,⟨⟨Z247,Z3835,Z7707,Z247⟩,⟨(R u114 Z897 114),(R (R Z5213 u91 91) u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1818,(R (R Z5797 u107 107) u115 115),Z1818,Z1818⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7035,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4307 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u118 118),(R Z5339 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1955,Z6719,Z1955,Z1955⟩,⟨(R (R Z3120 u108 108) u122 122),Z7173,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z583,(R (R Z4584 u42 42) u106 106),Z583,Z583⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R (R Z5468 u42 42) u91 91) u106 106) u115 115),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2196 44),Z6816,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3390,Z7335,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7581,(R u1 Z38 1)⟩,⟨Z762,(R Z4950 u90 90),Z762,Z762⟩,⟨Z1651,(R (R Z5665 u42 42) u106 106),Z1651,Z1651⟩,⟨(R u44 Z2472 44),(R Z6936 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z296,Z3879,(R Z7746 u28 28),Z296⟩,⟨(R u20 Z980 20),(R Z5242 u115 115),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1834,Z6017,Z1834,Z1834⟩,⟨(R u56 Z2879 56),Z7061,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4366 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5371 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6740,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3234 u64 64),(R Z7217 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z629,(R Z4735 u90 90),Z629,Z629⟩,⟨Z1484,Z5509,Z1484,Z1484⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z6845 u28 28),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3445,Z7380,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,Z7603,(R u65 Z70 65)⟩,⟨Z790,Z4983,Z790,Z790⟩,⟨(R u65 Z1694 65),(R (R (R Z5708 u42 42) u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2602 114),Z6976,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4010 u42 42) u106 106),(R Z7768 u28 28),(R u71 Z320 71)⟩,⟨(R u117 Z1053 117),(R (R Z5270 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1866 u108 108),Z6359,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2941 57),Z7090,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4435 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u56 Z1197 56),(R Z5396 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2023 71),Z6768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3293 126),(R Z7254 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z657,(R (R (R Z4803 u42 42) u91 91) u106 106),Z657,Z657⟩,⟨Z1553,(R (R (R Z5542 u42 42) u106 106) u107 107),Z1553,Z1553⟩,⟨Z2334,Z6867,Z2334,Z2334⟩,⟨Z3510,Z7437,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7486,(R u1 Z9 1)⟩,⟨Z699,(R Z4854 u115 115),Z699,Z699⟩,⟨Z1589,Z5596,Z1589,Z1589⟩,⟨Z2409,Z6899,Z2409,Z2409⟩⟩,⟨⟨(R Z190 u84 84),Z3787,(R Z7689 u28 28),(R Z190 u84 84)⟩,⟨(R u1 Z823 1),(R Z5196 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R (R Z5761 u42 42) u106 106),Z1773,Z1773⟩,⟨(R u20 Z2675 20),Z7011,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z341 7),Z4227,Z7830,(R u7 Z341 7)⟩,⟨Z1105,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1105,Z1105⟩,⟨Z1931,Z6641,Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z7145,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4551,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u121 Z1280 121),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u120 120),Z6800,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3359,Z7300,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R Z7528 u28 28),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),(R Z4928 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,(R Z5624 u107 107),Z1635,Z1635⟩,⟨Z2441,Z6920,Z2441,Z2441⟩⟩,⟨⟨Z269,Z3860,Z7717,Z269⟩,⟨(R u20 Z924 20),(R Z5220 u91 91),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1822,(R Z5816 u107 107),Z1822,Z1822⟩,⟨(R u62 Z2792 62),Z7042,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,(R Z4319 u91 91),Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R Z5347 u90 90) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,Z6724,Z1963,Z1963⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7183,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4594 u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5474 u91 91) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2207,Z6830,Z2207,Z2207⟩,⟨Z3413,(R Z7343 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7586,(R u1 Z42 1)⟩,⟨Z773,(R (R (R Z4956 u42 42) u91 91) u106 106),Z773,Z773⟩,⟨Z1655,(R Z5672 u107 107),Z1655,Z1655⟩,⟨Z2488,Z6941,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z303 7),Z3883,(R Z7751 u28 28),(R u7 Z303 7)⟩,⟨(R u20 Z989 20),(R (R Z5248 u42 42) u106 106),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u44 Z1838 44),Z6089,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2885 56),Z7069,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z440,(R (R Z4383 u42 42) u106 106),Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6746,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3246,Z7224,Z3246,Z3246⟩⟩,⟨⟨Z637,(R Z4746 u115 115),Z637,Z637⟩,⟨(R Z1495 u125 125),Z5513,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 (R Z2268 u42 42) 44),Z6849,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨Z3451,Z7391,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,Z7613,(R u7 (R u1 Z89 1) 7)⟩,⟨Z796,(R (R Z5002 u42 42) u106 106),Z796,Z796⟩,⟨Z1712,(R (R Z5715 u42 42) u106 106),Z1712,Z1712⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z6982 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4042,Z7779,(R u71 Z325 71)⟩,⟨Z1060,(R Z5277 u107 107),Z1060,Z1060⟩,⟨Z1871,(R Z6411 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7099,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z509,Z4463,Z509,Z509⟩,⟨Z1210,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1210,Z1210⟩,⟨(R u56 Z2044 56),Z6774,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3306 126),Z7262,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,Z4813,Z679,Z679⟩,⟨Z1558,(R (R Z5549 u42 42) u106 106),Z1558,Z1558⟩,⟨(R Z2344 u125 125),Z6881,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3521,(R Z7444 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,Z7494,(R u1 Z14 1)⟩,⟨Z703,(R (R Z4861 u42 42) u106 106),Z703,Z703⟩,⟨(R Z1601 u91 91),Z5601,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2415,Z6905,Z2415,Z2415⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R Z7694 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),(R Z5200 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R (R (R Z5769 u42 42) u106 106) u115 115),Z1790,Z1790⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7020,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z360,(R Z4259 u90 90),Z7846,Z360⟩,⟨Z1113,(R Z5327 u90 90),Z1113,Z1113⟩,⟨Z1943,Z6685,Z1943,Z1943⟩,⟨Z3071,Z7155,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4557 u42 42) u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1312 u28 28),(R Z5456 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2099 57),Z6806,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,Z7314,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7547,(R u65 Z30 65)⟩,⟨(R u71 Z740 71),(R (R Z4937 u90 90) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z5637,Z1640,Z1640⟩,⟨(R Z2450 u107 107),Z6925,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z288,Z3866,(R Z7734 u28 28),Z288⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z5226 u107 107),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R u44 Z1826 44),(R Z5831 u115 115),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2832 56),Z7050,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4334 u91 91) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1145 7),(R Z5355 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1973 u118 118),Z6731,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3202 126),Z7195,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4618 u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1469 u30 30),(R Z5481 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2249 44),Z6834,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3422,Z7351,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R Z7590 u28 28),(R u65 Z62 65)⟩,⟨Z780,(R Z4964 u91 91),Z780,Z780⟩,⟨Z1659,(R Z5682 u115 115),Z1659,Z1659⟩,⟨Z2500,(R Z6961 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z308 7),Z3898,(R Z7756 u28 28),(R u7 Z308 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5258 u42 42) u106 106),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1850,Z6191,Z1850,Z1850⟩,⟨(R (R u56 Z2899 56) u64 64),Z7075,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4415,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u20 Z1183 20),(R (R Z5382 u90 90) u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2010 71),Z6753,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3256,Z7239,Z3256,Z3256⟩⟩,⟨⟨Z646,(R Z4775 u107 107),Z646,Z646⟩,⟨(R Z1499 u125 125),Z5521,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2318 u46 46),Z6856,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3470,Z7409,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,Z7625,(R u71 (R u65 Z115 65) 71)⟩,⟨Z800,(R (R (R Z5012 u42 42) u106 106) u107 107),Z800,Z800⟩,⟨(R (R Z1736 u42 42) u50 50),Z5725,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2623,Z6989,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),(R Z4191 u90 90),Z7796,(R u71 Z329 71)⟩,⟨Z1070,Z5285,Z1070,Z1070⟩,⟨(R Z1897 u53 53),(R Z6493 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2963 121),Z7105,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z518,(R (R Z4474 u42 42) u106 106),Z518,Z518⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5426 u91 91) u115 115),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,Z6782,Z2057,Z2057⟩,⟨Z3321,Z7273,Z3321,Z3321⟩⟩,⟨⟨Z683,(R (R Z4828 u42 42) u106 106),Z683,Z683⟩,⟨Z1563,(R Z5557 u107 107),Z1563,Z1563⟩,⟨(R u126 Z2377 126),Z6886,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3531,(R Z7451 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,Z7515,(R u1 Z18 1)⟩,⟨(R u7 Z710 7),(R Z4869 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u91 91),(R (R Z5609 u42 42) u106 106),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2425,Z6909,Z2425,Z2425⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,Z7698,(R u71 (R u65 Z221 65) 71)⟩,⟨Z864,(R Z5209 u91 91),Z864,Z864⟩,⟨(R Z1814 u115 115),(R (R (R Z5782 u42 42) u106 106) u115 115),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2761 117),Z7026,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1124 u118 118),(R (R Z5331 u90 90) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1950 u46 46),Z6715,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3106,Z7165,Z3106,Z3106⟩⟩,⟨⟨Z575,(R (R (R Z4570 u42 42) u106 106) u115 115),Z575,Z575⟩,⟨(R Z1363 u28 28),(R Z5463 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),Z6810,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7326,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7568 u28 28),(R u65 Z34 65)⟩,⟨(R u71 Z748 71),(R (R Z4943 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R Z5658 u115 115),Z1644,Z1644⟩,⟨Z2454,Z6930,Z2454,Z2454⟩⟩,⟨⟨Z292,Z3875,(R Z7741 u28 28),Z292⟩,⟨(R u20 Z973 20),Z5236,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1830,Z5852,Z1830,Z1830⟩,⟨(R Z2851 u53 53),Z7056,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4343 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨Z3211,Z7202,Z3211,Z3211⟩⟩,⟨⟨Z621,Z4665,Z621,Z621⟩,⟨Z1473,(R Z5492 u91 91),Z1473,Z1473⟩,⟨(R u44 Z2259 44),(R Z6839 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3428,(R Z7360 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,(R Z7595 u28 28),(R u65 Z66 65)⟩,⟨Z784,Z4971,Z784,Z784⟩,⟨(R u1 Z1674 1),Z5691,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2504,Z6969,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z316 7),Z3983,(R Z7761 u28 28),(R u7 Z316 7)⟩,⟨(R Z1046 u53 53),Z5266,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1857,Z6273,Z1857,Z1857⟩,⟨(R (R u56 Z2904 56) u64 64),Z7083,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4430 u42 42) u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u56 Z1191 56),(R (R Z5389 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2018 71),Z6759,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3260 u125 125),Z7247,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z651,(R Z4799 u91 91),Z651,Z651⟩,⟨(R u126 Z1541 126),(R (R Z5532 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2323,Z6861,Z2323,Z2323⟩,⟨Z3501,Z7418,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3753,Z7632,Z141⟩,⟨Z804,(R (R Z5020 u42 42) u106 106),Z804,Z804⟩,⟨(R u114 Z1741 114),Z5736,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2634,(R Z6995 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z333 71),Z4203,Z7803,(R u71 Z333 71)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨(R u117 Z1905 117),Z6515,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3018,Z7123,Z3018,Z3018⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4484,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1235,(R Z5432 u91 91),Z1235,Z1235⟩,⟨Z2069,Z6790,Z2069,Z2069⟩,⟨Z3333,Z7285,Z3333,Z3333⟩⟩,⟨⟨Z687,Z4838,Z687,Z687⟩,⟨Z1571,(R Z5580 u115 115),Z1571,Z1571⟩,⟨(R u126 Z2390 126),Z6890,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z7461,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7474,(R u1 Z4 1)⟩,⟨Z693,Z4848,Z693,Z693⟩,⟨Z1582,Z5590,Z1582,Z1582⟩,⟨Z2404,Z6895,Z2404,Z2404⟩⟩,⟨⟨Z185,Z3762,Z7654,Z185⟩,⟨Z811,Z5034,Z811,Z811⟩,⟨(R Z1760 u106 106),(R (R (R (R Z5756 u42 42) u106 106) u107 107) u115 115),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2671 56),Z7003,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4219 u107 107),Z7824,(R u7 Z338 7)⟩,⟨(R Z1101 u30 30),(R (R Z5315 u90 90) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1924,Z6581,Z1924,Z1924⟩,⟨(R u57 Z3029 57),(R Z7134 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z548,Z4523,Z548,Z548⟩,⟨(R u57 Z1253 57),(R (R Z5438 u91 91) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2079 u120 120),(R Z6796 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3352,(R Z7297 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7523 u28 28),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),(R Z4922 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6917,Z2431,Z2431⟩⟩,⟨⟨Z265,Z3854,Z7713,Z265⟩,⟨(R u114 Z909 114),(R Z5214 u91 91),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1819,(R Z5800 u107 107),Z1819,Z1819⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7036,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4311 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R Z5340 u90 90),Z1129,Z1129⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7178 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z584,(R (R Z4586 u42 42) u106 106),Z584,Z584⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5471 u42 42) u91 91) u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2197 44),Z6818,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3395,Z7337,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7582,(R u1 Z39 1)⟩,⟨Z765,(R Z4952 u91 91),Z765,Z765⟩,⟨Z1652,(R (R (R Z5667 u42 42) u106 106) u115 115),Z1652,Z1652⟩,⟨(R (R Z2478 u46 46) u64 64),Z6937,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z297,Z3880,(R Z7747 u28 28),Z297⟩,⟨(R u20 Z982 20),Z5245,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u44 Z1835 44),Z6031,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2881 56),Z7063,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4367 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R Z5372 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3235 u64 64),Z7219,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z631,(R Z4736 u91 91),Z631,Z631⟩,⟨Z1485,Z5510,Z1485,Z1485⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z6846 u28 28),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,Z7604,(R u65 Z71 65)⟩,⟨Z791,(R Z4986 u115 115),Z791,Z791⟩,⟨(R u65 Z1698 65),(R (R Z5709 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6979,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4014 u107 107),Z7769,(R u71 Z321 71)⟩,⟨Z1054,(R (R (R Z5272 u42 42) u106 106) u115 115),Z1054,Z1054⟩,⟨(R Z1868 u108 108),Z6383,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2942 57),Z7092,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4439,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5402 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2030,Z6771,Z2030,Z2030⟩,⟨(R u126 Z3294 126),(R Z7255 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z663,(R (R Z4804 u91 91) u107 107),Z663,Z663⟩,⟨Z1554,(R (R Z5543 u42 42) u106 106),Z1554,Z1554⟩,⟨Z2336,Z6869,Z2336,Z2336⟩,⟨Z3512,Z7439,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,Z7488,(R u1 Z11 1)⟩,⟨Z700,Z4858,Z700,Z700⟩,⟨Z1594,Z5597,Z1594,Z1594⟩,⟨Z2411,Z6900,Z2411,Z2411⟩⟩,⟨⟨(R Z191 u84 84),Z3789,(R Z7690 u28 28),(R Z191 u84 84)⟩,⟨(R u65 Z840 65),(R Z5197 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R (R Z5763 u42 42) u106 106) u115 115),Z1787,Z1787⟩,⟨(R u20 Z2676 20),Z7016,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z342 7),Z4247,Z7831,(R u7 Z342 7)⟩,⟨Z1107,(R (R Z5319 u90 90) u91 91),Z1107,Z1107⟩,⟨Z1934,Z6653,Z1934,Z1934⟩,⟨(R u57 Z3034 57),Z7146,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4554 u42 42) u106 106) u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5446 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2083,Z6801,Z2083,Z2083⟩,⟨Z3372,Z7301,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7529 u28 28),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),Z4929,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R Z5627 u115 115),Z1637,Z1637⟩,⟨Z2443,(R Z6922 u28 28),Z2443,Z2443⟩⟩,⟨⟨Z270,Z3861,Z7725,Z270⟩,⟨(R u20 Z926 20),(R Z5221 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u44 Z1823 44),(R Z5818 u115 115),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2825,(R Z7043 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4322 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5350 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,Z6725,Z1965,Z1965⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7189,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4595 u107 107),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1447,(R (R (R Z5476 u91 91) u107 107) u115 115),Z1447,Z1447⟩,⟨Z2215,Z6831,Z2215,Z2215⟩,⟨Z3415,Z7347,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,Z7587,(R u1 Z43 1)⟩,⟨Z774,(R (R Z4957 u91 91) u107 107),Z774,Z774⟩,⟨Z1656,(R Z5673 u107 107),Z1656,Z1656⟩,⟨Z2489,Z6957,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z304 7),Z3884,(R Z7752 u28 28),(R u7 Z304 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z5250,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1845,Z6097,Z1845,Z1845⟩,⟨(R u56 Z2888 56),(R Z7072 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z446,(R Z4387 u107 107),Z446,Z446⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5377 u42 42) u90 90) u106 106) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6749,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3247,Z7225,Z3247,Z3247⟩⟩,⟨⟨Z638,Z4750,Z638,Z638⟩,⟨(R Z1496 u125 125),Z5514,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2295,Z6851,Z2295,Z2295⟩,⟨Z3454,Z7396,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,Z7615,(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,Z5004,Z797,Z797⟩,⟨Z1713,(R (R Z5716 u42 42) u106 106),Z1713,Z1713⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6985,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z4046,Z7780,(R u71 Z326 71)⟩,⟨(R u117 Z1062 117),(R (R Z5280 u107 107) u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1873,Z6431,Z1873,Z1873⟩,⟨(R u57 Z2948 57),Z7100,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z512,Z4467,Z512,Z512⟩,⟨Z1222,(R (R Z5422 u91 91) u107 107),Z1222,Z1222⟩,⟨(R u56 Z2047 56),Z6776,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3315 u120 120),Z7265,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z680,(R (R Z4816 u42 42) u106 106),Z680,Z680⟩,⟨Z1559,(R (R Z5550 u42 42) u106 106),Z1559,Z1559⟩,⟨(R Z2345 u125 125),Z6883,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,(R Z7446 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,Z7496,(R u1 Z15 1)⟩,⟨Z704,(R (R (R Z4863 u42 42) u106 106) u115 115),Z704,Z704⟩,⟨(R Z1602 u91 91),Z5606,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2417,Z6906,Z2417,Z2417⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,(R Z7695 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5203 u90 90) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R (R Z5772 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u20 Z2686 20),Z7021,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4263 u90 90),Z7848,(R u71 Z361 71)⟩,⟨Z1114,(R Z5328 u90 90),Z1114,Z1114⟩,⟨(R Z1945 u46 46),Z6705,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7156,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4559 u42 42) u106 106),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5457 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),Z6807,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,Z7318,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7550,(R u65 Z31 65)⟩,⟨(R u71 Z742 71),(R Z4939 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R Z5646 u115 115),Z1641,Z1641⟩,⟨Z2451,Z6926,Z2451,Z2451⟩⟩,⟨⟨Z289,Z3868,(R Z7736 u28 28),Z289⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),Z5233,(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R u44 Z1827 44),Z5837,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2833 56),Z7051,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z410,(R (R Z4335 u91 91) u107 107),Z410,Z410⟩,⟨(R u7 Z1146 7),(R (R Z5358 u90 90) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1974 u118 118),Z6732,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3203 126),Z7197,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R Z4619 u107 107),Z599,Z599⟩,⟨(R Z1470 u30 30),(R (R Z5483 u91 91) u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2250 44),Z6836,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3424,(R Z7355 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R Z7591 u28 28),(R u65 Z63 65)⟩,⟨Z781,(R Z4965 u91 91),Z781,Z781⟩,⟨(R u1 Z1663 1),Z5685,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u108 108),Z6964,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z309 7),Z3907,(R Z7757 u28 28),(R u7 Z309 7)⟩,⟨Z1023,(R Z5259 u107 107),Z1023,Z1023⟩,⟨Z1851,Z6203,Z1851,Z1851⟩,⟨(R (R u56 Z2900 56) u64 64),Z7077,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4419,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1184,(R (R Z5383 u90 90) u107 107),Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R Z6754 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3257,Z7241,Z3257,Z3257⟩⟩,⟨⟨Z647,(R (R (R Z4789 u42 42) u90 90) u106 106),Z647,Z647⟩,⟨(R u126 Z1530 126),(R (R Z5522 u42 42) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2319 u46 46),Z6857,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3471,Z7412,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,Z7626,(R u71 (R u65 Z125 65) 71)⟩,⟨Z801,(R (R Z5014 u42 42) u106 106),Z801,Z801⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z5727 u115 115),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨Z2625,Z6990,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z330 71),(R Z4195 u91 91),Z7798,(R u71 Z330 71)⟩,⟨Z1076,(R Z5287 u115 115),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R Z6495 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7107,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z519,(R Z4478 u107 107),Z519,Z519⟩,⟨(R Z1232 u120 120),(R Z5429 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2058,(R Z6783 u28 28),Z2058,Z2058⟩,⟨Z3323,Z7275,Z3323,Z3323⟩⟩,⟨⟨Z684,Z4831,Z684,Z684⟩,⟨Z1564,(R Z5558 u107 107),Z1564,Z1564⟩,⟨(R u126 Z2382 126),Z6887,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3533,Z7454,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3611,Z7517,(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R (R Z4871 u107 107) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R (R Z5610 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2426,Z6910,Z2426,Z2426⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7699,(R u71 (R u65 Z231 65) 71)⟩,⟨Z869,(R Z5210 u91 91),Z869,Z869⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z5788 u42 42) u106 106),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7028,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4283 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1125 u118 118),(R Z5332 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1951,Z6716,Z1951,Z1951⟩,⟨Z3115,Z7166,Z3115,Z3115⟩⟩,⟨⟨Z577,(R (R (R Z4571 u42 42) u106 106) u115 115),Z577,Z577⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5464 u42 42) u91 91) u106 106) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6811,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3385,Z7327,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7578 u28 28),Z35⟩,⟨(R u71 Z749 71),(R Z4944 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,Z5661,Z1646,Z1646⟩,⟨(R u44 Z2459 44),Z6931,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z293,Z3876,(R Z7742 u28 28),Z293⟩,⟨(R u20 Z974 20),(R (R Z5237 u42 42) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1831,Z5985,Z1831,Z1831⟩,⟨(R u117 Z2865 117),(R Z7058 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4350 u91 91) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R Z5365 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6737,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,Z7203,Z3231,Z3231⟩⟩,⟨⟨Z625,Z4666,Z625,Z625⟩,⟨Z1475,(R Z5493 u91 91),Z1475,Z1475⟩,⟨(R u44 Z2260 44),(R Z6840 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3430,Z7365,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R Z7596 u28 28),(R u65 Z67 65)⟩,⟨Z785,Z4978,Z785,Z785⟩,⟨(R u1 Z1675 1),Z5692,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2505 u108 108),Z6970,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3990 u91 91),(R Z7762 u28 28),(R u7 Z317 7)⟩,⟨(R Z1047 u53 53),Z5267,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1860,Z6275,Z1860,Z1860⟩,⟨(R u57 Z2935 57),Z7084,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4431 u42 42) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u20 Z1193 20),(R Z5390 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2019 71),Z6761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3261 u125 125),(R Z7248 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z652,(R Z4800 u91 91),Z652,Z652⟩,⟨(R u126 Z1542 126),Z5534,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2325,Z6863,Z2325,Z2325⟩,⟨Z3503,Z7421,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3754,(R Z7633 u28 28),(R u20 Z158 20)⟩,⟨Z805,(R Z5022 u107 107),Z805,Z805⟩,⟨(R u114 Z1744 114),(R Z5746 u115 115),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2635,(R Z6996 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z334,Z4211,Z7809,Z334⟩,⟨Z1088,(R Z5306 u115 115),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z6521,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3019 57),Z7126,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4486,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u57 Z1239 57),(R (R (R Z5433 u42 42) u91 91) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z6791,Z2071,Z2071⟩,⟨Z3335,Z7292,Z3335,Z3335⟩⟩,⟨⟨Z689,(R (R Z4839 u42 42) u106 106),Z689,Z689⟩,⟨Z1574,Z5586,Z1574,Z1574⟩,⟨(R u126 Z2394 126),(R Z6891 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z7463,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7481,(R u1 Z5 1)⟩,⟨Z695,(R (R Z4849 u42 42) u106 106),Z695,Z695⟩,⟨Z1583,Z5591,Z1583,Z1583⟩,⟨Z2407,Z6896,Z2407,Z2407⟩⟩,⟨⟨(R Z188 u84 84),Z3763,Z7657,(R Z188 u84 84)⟩,⟨(R u1 Z814 1),(R Z5037 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R (R Z5759 u42 42) u106 106) u107 107),Z1765,Z1765⟩,⟨(R u56 Z2672 56),Z7004,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4223,Z7825,(R u7 Z339 7)⟩,⟨(R Z1102 u30 30),(R (R Z5316 u90 90) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1925,Z6633,Z1925,Z1925⟩,⟨(R u57 Z3030 57),(R Z7135 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u44 Z550 44),Z4526,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u57 Z1254 57),(R Z5441 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2080 u120 120),Z6798,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3353,Z7298,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7524 u28 28),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),Z4924,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,(R Z5618 u107 107),Z1633,Z1633⟩,⟨Z2435,Z6918,Z2435,Z2435⟩⟩,⟨⟨Z267,Z3858,Z7715,Z267⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5215 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1820 44),(R Z5801 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7038,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4315 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,(R Z6721 u28 28),Z1959,Z1959⟩,⟨(R (R Z3123 u108 108) u122 122),Z7179,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z586,(R (R Z4587 u42 42) u106 106),Z586,Z586⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5472 u42 42) u91 91) u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2198 44),Z6822,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3405,Z7338,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7583,(R u1 Z40 1)⟩,⟨Z770,(R Z4953 u91 91),Z770,Z770⟩,⟨Z1653,(R (R Z5670 u42 42) u106 106),Z1653,Z1653⟩,⟨Z2482,Z6938,Z2482,Z2482⟩⟩,⟨⟨Z298,Z3881,(R Z7748 u28 28),Z298⟩,⟨(R u20 Z983 20),Z5246,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u44 Z1836 44),Z6081,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2882 56),Z7066,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6743,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3242,Z7220,Z3242,Z3242⟩⟩,⟨⟨Z632,(R (R Z4741 u42 42) u106 106),Z632,Z632⟩,⟨Z1487,(R (R Z5511 u42 42) u106 106),Z1487,Z1487⟩,⟨(R u44 (R Z2266 u42 42) 44),(R Z6847 u28 28),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3447,Z7389,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z87,Z3729,Z7605,Z87⟩,⟨Z794,Z4990,Z794,Z794⟩,⟨(R u65 Z1700 65),(R (R Z5710 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6980,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4022,Z7771,(R u71 Z322 71)⟩,⟨(R u117 Z1056 117),(R (R Z5275 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1869 u108 108),Z6407,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2944 57),Z7096,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z493,Z4442,Z493,Z493⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5419 u91 91),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u56 Z2038 56),Z6772,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3302 126),(R Z7256 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4806 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1555,(R (R Z5544 u42 42) u106 106),Z1555,Z1555⟩,⟨Z2339,Z6875,Z2339,Z2339⟩,⟨Z3517,Z7442,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7490,(R u1 Z12 1)⟩,⟨Z701,(R (R (R Z4859 u42 42) u106 106) u107 107),Z701,Z701⟩,⟨Z1595,(R (R Z5598 u42 42) u106 106),Z1595,Z1595⟩,⟨Z2412,Z6903,Z2412,Z2412⟩⟩,⟨⟨(R Z192 u84 84),Z3823,(R Z7691 u28 28),(R Z192 u84 84)⟩,⟨(R u65 Z843 65),(R (R (R Z5198 u42 42) u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5766 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u56 Z2683 56),Z7017,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4251,Z7832,(R u7 Z343 7)⟩,⟨Z1108,(R (R Z5325 u90 90) u91 91),Z1108,Z1108⟩,⟨Z1937,Z6661,Z1937,Z1937⟩,⟨(R u121 Z3045 121),Z7147,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z557,(R (R (R Z4555 u42 42) u106 106) u107 107),Z557,Z557⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5453 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2095 57),Z6804,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z7302,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7530 u28 28),(R u65 Z28 65)⟩,⟨(R u71 Z736 71),(R Z4932 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨(R Z2448 u107 107),Z6923,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z285,Z3862,Z7732,Z285⟩,⟨Z943,Z5222,Z943,Z943⟩,⟨Z1824,Z5821,Z1824,Z1824⟩,⟨(R u56 Z2830 56),Z7046,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5352 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,Z6726,Z1968,Z1968⟩,⟨(R u62 Z3181 62),(R Z7192 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4602 u107 107) u115 115),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1459,(R (R Z5479 u91 91) u107 107),Z1459,Z1459⟩,⟨(R u44 Z2247 44),Z6832,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3417,Z7348,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R Z7588 u28 28),(R u1 Z44 1)⟩,⟨Z777,(R Z4958 u91 91),Z777,Z777⟩,⟨Z1657,(R Z5679 u107 107),Z1657,Z1657⟩,⟨Z2490,Z6959,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z305 7),Z3885,(R Z7753 u28 28),(R u7 Z305 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5253 u115 115),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1847,Z6099,Z1847,Z1847⟩,⟨(R u56 Z2890 56),Z7073,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z452,Z4391,Z452,Z452⟩,⟨Z1177,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1177,Z1177⟩,⟨(R u7 Z1997 7),Z6750,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3254,Z7227,Z3254,Z3254⟩⟩,⟨⟨Z641,Z4771,Z641,Z641⟩,⟨(R Z1497 u125 125),(R Z5516 u115 115),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2310,Z6853,Z2310,Z2310⟩,⟨Z3456,Z7404,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,Z7616,(R u7 (R u1 Z100 1) 7)⟩,⟨Z798,(R Z5007 u115 115),Z798,Z798⟩,⟨(R Z1734 u42 42),(R Z5723 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2619,Z6986,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4082 u42 42) u106 106),Z7781,(R u71 Z327 71)⟩,⟨(R u117 Z1064 117),(R Z5283 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1893,Z6443,Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z7102,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,Z4469,Z514,Z514⟩,⟨(R Z1229 u84 84),(R Z5423 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2050 56),Z6779,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩,⟨⟨Z681,(R Z4821 u115 115),Z681,Z681⟩,⟨Z1560,(R Z5551 u107 107),Z1560,Z1560⟩,⟨(R Z2346 u125 125),Z6884,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3525,(R Z7447 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3606,Z7499,(R u1 Z16 1)⟩,⟨Z705,(R (R Z4866 u42 42) u106 106),Z705,Z705⟩,⟨Z1603,Z5607,Z1603,Z1603⟩,⟨Z2422,(R Z6907 u28 28),Z2422,Z2422⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R Z7696 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z854 65),(R Z5206 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1792,(R (R Z5773 u42 42) u106 106),Z1792,Z1792⟩,⟨(R u114 Z2706 114),Z7024,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4271 u90 90),Z7852,(R u71 Z362 71)⟩,⟨Z1116,(R Z5329 u90 90),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z6713,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3102,Z7158,Z3102,Z3102⟩⟩,⟨⟨Z573,(R (R Z4562 u42 42) u106 106),Z573,Z573⟩,⟨Z1353,(R (R Z5459 u91 91) u115 115),Z1353,Z1353⟩,⟨(R u57 Z2102 57),(R Z6808 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3380,(R Z7322 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7559,(R u65 Z32 65)⟩,⟨(R u71 Z745 71),(R Z4941 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,Z5652,Z1642,Z1642⟩,⟨(R Z2452 u107 107),Z6927,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z290,Z3873,(R Z7738 u28 28),Z290⟩,⟨(R (R Z969 u91 91) u115 115),Z5234,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1828,(R Z5845 u115 115),Z1828,Z1828⟩,⟨(R u56 Z2834 56),Z7054,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4339 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R Z5361 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u118 118),Z6733,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3209 126),Z7199,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,Z4647,Z609,Z609⟩,⟨(R Z1471 u30 30),(R Z5486 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2251 44),Z6837,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3425,(R Z7357 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R Z7592 u28 28),(R u65 Z64 65)⟩,⟨Z782,Z4966,Z782,Z782⟩,⟨(R u1 Z1666 1),Z5686,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u108 108),Z6965,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3939 u107 107),(R Z7758 u28 28),(R u7 Z312 7)⟩,⟨Z1024,Z5260,Z1024,Z1024⟩,⟨Z1854,Z6213,Z1854,Z1854⟩,⟨(R (R u56 Z2902 56) u64 64),Z7080,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z467,Z4422,Z467,Z467⟩,⟨(R u20 Z1187 20),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2013 71),Z6756,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3258 u125 125),Z7243,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z649,(R (R Z4790 u90 90) u107 107),Z649,Z649⟩,⟨(R u126 Z1535 126),Z5524,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2320 u46 46),Z6858,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3472,(R Z7413 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,Z7630,(R u71 (R u65 Z126 65) 71)⟩,⟨Z802,(R (R (R Z5016 u42 42) u106 106) u115 115),Z802,Z802⟩,⟨(R (R Z1738 u42 42) u50 50),Z5730,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2630,(R Z6993 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z331 71),Z4199,Z7800,(R u71 Z331 71)⟩,⟨Z1077,Z5290,Z1077,Z1077⟩,⟨Z1902,Z6503,Z1902,Z1902⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z540 u91 91),Z4481,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5430 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2061,Z6786,Z2061,Z2061⟩,⟨Z3326,Z7278,Z3326,Z3326⟩⟩,⟨⟨Z685,(R Z4833 u115 115),Z685,Z685⟩,⟨Z1566,Z5565,Z1566,Z1566⟩,⟨(R u126 Z2384 126),Z6888,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,Z7456,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7520,(R u65 Z20 65)⟩,⟨(R u7 Z714 7),(R Z4875 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R (R Z5612 u42 42) u106 106) u115 115),Z1614,Z1614⟩,⟨Z2427,Z6911,Z2427,Z2427⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3832,Z7703,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z875 20),(R Z5211 u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z5791 u107 107) u115 115),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7030,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4284 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u118 118),(R (R Z5335 u90 90) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1952,Z6717,Z1952,Z1952⟩,⟨(R (R Z3118 u108 108) u122 122),Z7170,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z578,(R (R Z4582 u42 42) u106 106),Z578,Z578⟩,⟨(R Z1365 u28 28),(R (R (R Z5465 u42 42) u91 91) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2191 44),Z6813,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3386,Z7332,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7579,(R u1 Z36 1)⟩,⟨(R u71 Z751 71),(R Z4945 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R (R (R Z5663 u42 42) u106 106) u107 107),Z1649,Z1649⟩,⟨(R u44 Z2461 44),Z6932,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z294,Z3877,(R Z7743 u28 28),Z294⟩,⟨(R u20 Z976 20),(R Z5238 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u44 Z1832 44),Z5987,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u117 Z2866 117),Z7059,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4361 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5366 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z6738 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3232 u64 64),Z7204,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z626,Z4670,Z626,Z626⟩,⟨Z1476,(R (R Z5502 u91 91) u115 115),Z1476,Z1476⟩,⟨(R u44 Z2261 44),(R Z6841 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3441,Z7372,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7598,(R u65 Z68 65)⟩,⟨Z787,(R (R Z4981 u42 42) u106 106),Z787,Z787⟩,⟨(R u65 Z1689 65),(R Z5700 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u108 108),Z6973,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3999,(R Z7766 u28 28),(R u71 Z318 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5268 u42 42) u106 106) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1863,Z6329,Z1863,Z1863⟩,⟨(R u57 Z2938 57),(R Z7085 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4432 u42 42) u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5392 u90 90) u115 115),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2021 71),Z6762,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3263 u125 125),(R Z7250 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z653,(R Z4801 u91 91),Z653,Z653⟩,⟨(R u126 Z1546 126),Z5540,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2330,Z6864,Z2330,Z2330⟩,⟨Z3505,Z7427,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3756,(R Z7645 u28 28),(R u20 Z161 20)⟩,⟨Z806,(R (R Z5024 u107 107) u115 115),Z806,Z806⟩,⟨(R u114 Z1750 114),Z5752,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2637,(R Z6998 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4214 u42 42) u106 106),Z7810,(R u7 Z335 7)⟩,⟨(R Z1097 u30 30),Z5312,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1911 117),Z6527,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3020 57),(R Z7130 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4494 u115 115),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u57 Z1242 57),(R (R Z5434 u91 91) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2074,Z6793,Z2074,Z2074⟩,⟨Z3339,Z7293,Z3339,Z3339⟩⟩,⟨⟨Z690,(R Z4840 u107 107),Z690,Z690⟩,⟨Z1577,Z5587,Z1577,Z1577⟩,⟨(R Z2396 u106 106),Z6892,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3568,Z7468,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7482,(R u1 Z7 1)⟩,⟨Z696,(R Z4850 u107 107),Z696,Z696⟩,⟨Z1588,(R Z5593 u115 115),Z1588,Z1588⟩,⟨Z2408,Z6898,Z2408,Z2408⟩⟩,⟨⟨Z189,Z3784,(R Z7688 u28 28),Z189⟩,⟨(R u1 Z817 1),(R (R Z5193 u90 90) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1766,(R (R (R Z5760 u42 42) u106 106) u107 107),Z1766,Z1766⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7006,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4226,Z7826,(R u7 Z340 7)⟩,⟨Z1103,(R (R (R (R Z5317 u42 42) u90 90) u91 91) u106 106),Z1103,Z1103⟩,⟨Z1928,Z6635,Z1928,Z1928⟩,⟨(R u57 Z3031 57),Z7140,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z551,Z4547,Z551,Z551⟩,⟨(R u121 Z1279 121),(R Z5443 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u120 120),Z6799,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3355,Z7299,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7526 u28 28),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),(R (R Z4927 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,(R Z5623 u107 107),Z1634,Z1634⟩,⟨Z2437,Z6919,Z2437,Z2437⟩⟩,⟨⟨Z268,Z3859,Z7716,Z268⟩,⟨(R u20 Z919 20),(R (R Z5217 u91 91) u115 115),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1821,(R (R Z5810 u107 107) u115 115),Z1821,Z1821⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7040,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z386,(R Z4318 u91 91),Z386,Z386⟩,⟨(R u7 Z1135 7),(R Z5344 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,Z6723,Z1961,Z1961⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7181,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z589,(R Z4591 u107 107),Z589,Z589⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5473 u91 91) u107 107),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2204,(R Z6829 u28 28),Z2204,Z2204⟩,⟨Z3412,Z7340,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7585,(R u1 Z41 1)⟩,⟨Z771,(R Z4955 u91 91),Z771,Z771⟩,⟨Z1654,(R (R Z5671 u42 42) u106 106),Z1654,Z1654⟩,⟨Z2484,Z6939,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z302 7),Z3882,(R Z7749 u28 28),(R u7 Z302 7)⟩,⟨(R u20 Z986 20),Z5247,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1837,Z6083,Z1837,Z1837⟩,⟨(R u56 Z2884 56),Z7068,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z436,Z4379,Z436,Z436⟩,⟨(R u71 Z1172 71),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3245,Z7222,Z3245,Z3245⟩⟩,⟨⟨Z635,(R Z4742 u107 107),Z635,Z635⟩,⟨Z1490,(R Z5512 u107 107),Z1490,Z1490⟩,⟨(R u44 Z2267 44),Z6848,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3449,Z7390,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z7607,Z88⟩,⟨Z795,(R (R Z4992 u42 42) u106 106),Z795,Z795⟩,⟨(R u65 Z1703 65),(R (R (R Z5712 u42 42) u106 106) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6981,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4030 u115 115),Z7777,(R u71 Z324 71)⟩,⟨(R u117 Z1058 117),(R (R Z5276 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1870 u108 108),(R Z6409 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,Z4443,Z503,Z503⟩,⟨(R u56 Z1202 56),(R Z5420 u91 91),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2042 56),Z6773,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3303 126),Z7258,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4812 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R (R (R Z5546 u42 42) u106 106) u115 115),Z1557,Z1557⟩,⟨(R Z2342 u125 125),Z6876,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,Z7443,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R Z7491 u28 28),(R u1 Z13 1)⟩,⟨Z702,(R (R Z4860 u42 42) u106 106),Z702,Z702⟩,⟨(R Z1600 u91 91),Z5600,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2413,Z6904,Z2413,Z2413⟩⟩,⟨⟨Z194,Z3824,(R Z7692 u28 28),Z194⟩,⟨(R u65 Z845 65),(R (R Z5199 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R (R Z5767 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7019,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4255 u90 90) u91 91),Z7842,(R u7 Z344 7)⟩,⟨Z1110,(R (R Z5326 u90 90) u91 91),Z1110,Z1110⟩,⟨Z1940,Z6677,Z1940,Z1940⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),Z7153,(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4556 u42 42) u106 106) u107 107),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5454 u42 42) u91 91) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2097 57),Z6805,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,Z7313,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7539,(R u65 Z29 65)⟩,⟨(R u71 Z739 71),Z4935,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1639,(R Z5633 u115 115),Z1639,Z1639⟩,⟨(R Z2449 u107 107),Z6924,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z287,Z3864,(R Z7733 u28 28),Z287⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5225 u42 42) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1825,(R Z5830 u115 115),Z1825,Z1825⟩,⟨(R u56 Z2831 56),Z7048,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4331 u42 42) u91 91) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1971 u118 118),Z6729,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7193,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4614 u107 107),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1461,(R (R Z5480 u91 91) u107 107),Z1461,Z1461⟩,⟨(R u44 Z2248 44),Z6833,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3420,Z7350,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R Z7589 u28 28),(R u1 Z45 1)⟩,⟨Z779,(R Z4959 u91 91),Z779,Z779⟩,⟨Z1658,Z5680,Z1658,Z1658⟩,⟨Z2495,Z6960,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z306 7),Z3886,(R Z7754 u28 28),(R u7 Z306 7)⟩,⟨(R (R u20 Z995 20) u28 28),Z5257,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1848,Z6149,Z1848,Z1848⟩,⟨(R u56 Z2897 56),Z7074,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z461,Z4394,Z461,Z461⟩,⟨Z1182,(R (R (R Z5381 u42 42) u90 90) u106 106),Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z6751,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3255,(R Z7238 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z644,(R (R Z4774 u42 42) u106 106),Z644,Z644⟩,⟨(R Z1498 u125 125),Z5519,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2316 u46 46),Z6854,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3469,Z7406,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,Z7624,(R u7 (R u1 Z101 1) 7)⟩,⟨Z799,Z5010,Z799,Z799⟩,⟨(R Z1735 u50 50),(R Z5724 u107 107),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2620,Z6987,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4083 u42 42) u106 106),Z7788,(R u71 Z328 71)⟩,⟨(R u117 Z1067 117),(R Z5284 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1894 u53 53),Z6475,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2957 121),Z7104,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,(R (R Z4473 u42 42) u106 106),Z515,Z515⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5424 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2052,Z6780,Z2052,Z2052⟩,⟨Z3319,Z7267,Z3319,Z3319⟩⟩,⟨⟨Z682,Z4825,Z682,Z682⟩,⟨Z1562,(R (R Z5554 u107 107) u115 115),Z1562,Z1562⟩,⟨(R Z2347 u125 125),Z6885,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3528,(R Z7450 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,(R Z7512 u28 28),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R (R Z4867 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u91 91),(R (R (R Z5608 u42 42) u106 106) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2423,Z6908,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,Z7697,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z859 u113 113),(R Z5208 u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1813 u107 107),(R (R (R Z5781 u42 42) u106 106) u115 115),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2717 u84 84) u115 115) u120 120),Z7025,(R (R (R Z2717 u84 84) u115 115) u120 120),(R (R (R Z2717 u84 84) u115 115) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1119,(R (R (R Z5330 u42 42) u90 90) u106 106),Z1119,Z1119⟩,⟨(R Z1949 u46 46),Z6714,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3104,Z7161,Z3104,Z3104⟩⟩,⟨⟨Z574,(R (R Z4564 u42 42) u106 106),Z574,Z574⟩,⟨Z1358,(R Z5462 u91 91),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z6809,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7325,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7566,(R u65 Z33 65)⟩,⟨(R u71 Z746 71),(R (R (R Z4942 u42 42) u90 90) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R (R Z5653 u42 42) u106 106),Z1643,Z1643⟩,⟨(R Z2453 u107 107),Z6929,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z291,Z3874,(R Z7740 u28 28),Z291⟩,⟨(R u20 Z971 20),Z5235,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u44 Z1829 44),(R Z5846 u115 115),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2842,Z7055,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R Z4342 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R Z5362 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1976 u118 118),Z6734,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7200,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z620,(R Z4654 u115 115),Z620,Z620⟩,⟨(R Z1472 u30 30),(R (R Z5489 u91 91) u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2252 44),Z6838,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3427,(R Z7359 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R Z7594 u28 28),(R u65 Z65 65)⟩,⟨Z783,(R (R Z4969 u42 42) u106 106),Z783,Z783⟩,⟨(R u1 Z1672 1),(R Z5688 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u108 108),Z6968,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3974,(R Z7760 u28 28),(R u7 Z315 7)⟩,⟨Z1044,(R Z5263 u115 115),Z1044,Z1044⟩,⟨Z1856,Z6215,Z1856,Z1856⟩,⟨(R (R u56 Z2903 56) u64 64),Z7082,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z477,Z4427,Z477,Z477⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5388 u90 90) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u71 Z2016 71),Z6757,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3259 u125 125),Z7245,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z650,(R Z4792 u90 90),Z650,Z650⟩,⟨(R u126 Z1536 126),Z5531,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2322,Z6860,Z2322,Z2322⟩,⟨Z3475,Z7416,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,Z7631,(R u71 (R u65 Z127 65) 71)⟩,⟨Z803,(R (R Z5019 u42 42) u106 106),Z803,Z803⟩,⟨Z1739,(R Z5733 u115 115),Z1739,Z1739⟩,⟨Z2632,(R Z6994 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),Z4202,Z7801,(R u71 Z332 71)⟩,⟨Z1079,(R Z5293 u115 115),Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z6505,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7121,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z541 u107 107),Z4483,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5431 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2067,Z6788,Z2067,Z2067⟩,⟨Z3328,Z7284,Z3328,Z3328⟩⟩,⟨⟨Z686,Z4837,Z686,Z686⟩,⟨Z1569,Z5571,Z1569,Z1569⟩,⟨(R u126 Z2388 126),Z6889,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,Z7458,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7521,(R u65 Z21 65)⟩,⟨(R u7 Z716 7),(R Z4884 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5615 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6912,Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,Z7705,(R u71 (R u65 Z233 65) 71)⟩,⟨Z881,(R (R (R Z5212 u42 42) u91 91) u106 106),Z881,Z881⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5794 u107 107),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7034,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4286 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1127 u118 118),(R Z5338 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1954,Z6718,Z1954,Z1954⟩,⟨(R Z3119 u122 122),Z7172,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z580,(R (R Z4583 u42 42) u106 106),Z580,Z580⟩,⟨Z1439,(R (R (R Z5466 u42 42) u91 91) u106 106),Z1439,Z1439⟩,⟨(R u44 Z2194 44),Z6815,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3388,Z7334,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7580,(R u1 Z37 1)⟩,⟨Z758,(R (R Z4947 u90 90) u115 115),Z758,Z758⟩,⟨Z1650,(R (R Z5664 u42 42) u106 106),Z1650,Z1650⟩,⟨Z2463,Z6933,Z2463,Z2463⟩⟩,⟨⟨Z295,Z3878,(R Z7745 u28 28),Z295⟩,⟨(R u20 Z977 20),Z5239,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u44 Z1833 44),Z6011,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2876 u115 115) u120 120),Z7060,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4363 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R (R Z5368 u90 90) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z6739,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3233 u64 64),Z7216,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z628,Z4671,Z628,Z628⟩,⟨Z1479,(R Z5508 u91 91),Z1479,Z1479⟩,⟨(R u44 Z2262 44),(R Z6843 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3443,Z7378,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,Z7602,(R u65 Z69 65)⟩,⟨Z788,(R Z4982 u107 107),Z788,Z788⟩,⟨(R u65 Z1692 65),(R Z5701 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6975,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4002,(R Z7767 u28 28),(R u71 Z319 71)⟩,⟨Z1051,(R (R Z5269 u42 42) u106 106),Z1051,Z1051⟩,⟨(R Z1865 u108 108),Z6337,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2940 57),Z7088,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4434 u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1196,(R Z5395 u90 90),Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z6764,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3291 126),(R Z7252 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z654,(R Z4802 u91 91),Z654,Z654⟩,⟨(R Z1547 u90 90),Z5541,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2332,Z6866,Z2332,Z2332⟩,⟨Z3509,(R Z7434 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z163,Z3757,(R Z7649 u28 28),Z163⟩,⟨Z808,Z5029,Z808,Z808⟩,⟨(R u114 Z1754 114),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2638,(R Z6999 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4215 u42 42) u106 106),Z7817,(R u7 Z336 7)⟩,⟨(R Z1098 u30 30),(R (R Z5313 u90 90) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1914 117),Z6529,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3021 57),(R Z7131 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,(R (R Z4515 u42 42) u106 106),Z546,Z546⟩,⟨(R u57 Z1244 57),(R Z5435 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u120 120),Z6794,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3341,Z7294,Z3341,Z3341⟩⟩,⟨⟨Z691,Z4841,Z691,Z691⟩,⟨Z1578,(R (R Z5588 u42 42) u106 106),Z1578,Z1578⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,⟨Z3569,Z7469,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42063 ok42063)
