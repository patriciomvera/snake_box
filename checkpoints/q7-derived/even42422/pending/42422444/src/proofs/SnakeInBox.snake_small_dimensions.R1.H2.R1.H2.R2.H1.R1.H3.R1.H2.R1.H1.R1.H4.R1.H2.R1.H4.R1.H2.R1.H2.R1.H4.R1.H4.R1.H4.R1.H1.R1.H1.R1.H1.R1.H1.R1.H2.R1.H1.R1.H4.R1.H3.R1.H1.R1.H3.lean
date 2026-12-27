import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s20567 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5771788299) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 1144037459110920276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854107422429315212) (lf 114361557975072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303956185273)) (node (node (lf 221195) (lf 9371720692151699734552) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1103512766159634536) (lf 11745452199) (lf 11745452199)) (node (lf 8120967193) (lf 8560289153779092930622) (lf 8120967193) (lf 8120967193)) (lf 3162391)) (node (node (lf 14026940553) (lf 139650460008506) (lf 14026940553) (lf 14026940553)) (node (lf 855787295844221082) (lf 765688905285763084) (lf 855787295844221082) (lf 855787295844221082)) (lf 1859779) (lf 3293511)) (node (node (lf 120409073901723) (lf 112155958018100) (lf 120409073901723) (lf 120409073901723)) (node (lf 13691822274) (lf 7305604289999667413014) (lf 13691822274) (lf 13691822274)) (lf 7315497005) (lf 10201686040))) (node (node (node (lf 1138823) (lf 105558753935371) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 1103489669972656136) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 828759099599880230) (lf 16040730831) (lf 16040730831)) (lf 1941725)) (node (node (lf 95118293049477) (lf 7527046286976412385308) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 936823494652723208) (lf 105564995960976) (lf 105564995960976)) (lf 999920078253867210) (lf 3211553)) (node (node (lf 1220629) (lf 17046683732) (lf 1220629) (lf 1220629)) (node (lf 12953575611) (lf 7674611223571009454092) (lf 12953575611) (lf 12953575611)) (lf 131407277777063) (lf 3490139)) (node (node (lf 103914386186381) (lf 1117015860944044084) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094343) (lf 7453376400973216923670) (lf 7047094343) (lf 7047094343)) (lf 7449747505) (lf 864776894657298443))) (node (node (node (lf 1409392645) (lf 5772050443) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 909809595953266710) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 909828291207708714) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1153061708313116862)) (node (node (lf 647199) (lf 1008892084881113116) (lf 647199) (lf 647199)) (node (lf 12416606359) (lf 8560226073697495678984) (lf 12416606359) (lf 12416606359)) (lf 105784551419033653416149022) (lf 3391789)) (node (node (lf 10256777031044682629126) (lf 136354877866086) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 7674701295563557027852) (lf 35738356162593) (lf 35738356162593)) (lf 7047274597) (lf 3342703)) (node (node (lf 4228112407) (lf 9150593969139103825978) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 7010528444612839030810) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 679987) (lf 1106004))) (node (node (node (lf 188423) (lf 1144034160575987723) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 1103509463463952426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120885333) (lf 909831590682116158) (lf 8120885333) (lf 8120885333)) (lf 3227913)) (node (node (lf 1695919) (lf 136350985551916) (lf 1695919) (lf 1695919)) (node (lf 1107989973884518550) (lf 8781316788803793485836) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 6510338081) (lf 3473723)) (node (node (lf 828746454143238280) (lf 1116987273641639980) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5033730115) (lf 675621310113693716) (lf 5033730115) (lf 5033730115)) (lf 15906463915) (lf 3416479)) (node (node (lf 2617548835) (lf 1117004865827684428) (lf 2617548835) (lf 2617548835)) (node (lf 12249124496039062568972) (lf 7305793443383040573466) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2040053) (lf 17046683659)))) (node (node (node (node (lf 155655) (lf 136347495333899) (lf 155655) (lf 155655)) (node (lf 94569074278532) (lf 123152013983830) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 1044949469739221024) (lf 5436465223) (lf 5436465223)) (lf 1153058410180968632)) (node (node (lf 1269899) (lf 1116976278525345816) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 666607513789169672) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002698) (lf 8560226106682844512324) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293463)) (node (node (lf 1543675923) (lf 12885721152) (lf 1543675923) (lf 1543675923)) (node (lf 12953559227) (lf 6272631652368769122316) (lf 12953559227) (lf 12953559227)) (lf 107598678058756990325784612) (lf 3244363)) (node (node (lf 8043618172539944263818) (lf 1117004865827602484) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13691822212) (lf 936831191234117654) (lf 13691822212) (lf 13691822212)) (lf 1957999) (lf 83571944095768))) (node (node (node (lf 1204363) (lf 105559827677195) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 1103463281961631756) (lf 12550791339) (lf 12550791339)) (node (lf 14966972615) (lf 909828290939273254) (lf 14966972615) (lf 14966972615)) (lf 2089087)) (node (node (lf 6346382602072256233604) (lf 918820090991247388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187603) (lf 882806691161735176) (lf 3557187603) (lf 3557187603)) (lf 15101305051) (lf 3227941)) (node (node (lf 46732801155093) (lf 15435874390) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575599) (lf 7305703363693911605260) (lf 12953575599) (lf 12953575599)) (lf 127008828350631) (lf 3318163)) (node (node (lf 990895282651873428) (lf 8265060181606887161914) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047012361) (lf 101165404782618) (lf 7047012361) (lf 7047012361)) (lf 1657385143260282928) (lf 981870486713761803))) (node (node (node (lf 9463472261) (lf 123154631229524) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 909811795379175450) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 7674737340853250474026) (lf 6107619411) (lf 6107619411)) (lf 17249067201)) (node (node (lf 1187975) (lf 981870487385358364) (lf 1187975) (lf 1187975)) (node (lf 12416508055) (lf 6051198665889813790732) (lf 12416508055) (lf 12416508055)) (lf 140202833862863) (lf 3522861)) (node (node (lf 13745439023113) (lf 837764094328520748) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421881) (lf 7674737324360576057356) (lf 106115691421881) (lf 106115691421881)) (lf 8121032805) (lf 3359091)) (node (node (lf 12819095707) (lf 1116998268757901376) (lf 12819095707) (lf 12819095707)) (node (lf 13893214411) (lf 8191120065332397817882) (lf 13893214411) (lf 13893214411)) (lf 2007251) (lf 704523))) (node (node (node (lf 1237127) (lf 136347495727115) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 1044931878828441648) (lf 4228259887) (lf 4228259887)) (node (lf 6510272537) (lf 1044942878038360132) (lf 6510272537) (lf 6510272537)) (lf 3195149)) (node (node (lf 2214731789) (lf 688180) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184537) (lf 7305586270103599759372) (lf 136902151184537) (lf 136902151184537)) (lf 123710025212113) (lf 3277119)) (node (node (lf 101165338624136) (lf 9371954890327439704108) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161584323) (lf 7453178241490100633620) (lf 14161584323) (lf 14161584323)) (lf 15235375275) (lf 3539325)) (node (node (lf 11208532131) (lf 1117004865827799116) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323595) (lf 8191264180520473935898) (lf 130306155323595) (lf 130306155323595)) (lf 8121147479) (lf 918828887084204043)))) (node (node (node (node (lf 286739) (lf 102260219002891) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 1117019159478976598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 8560054952304818077732) (lf 6375989323) (lf 6375989323)) (lf 1007725)) (node (node (lf 42334217805837) (lf 8265123213309972791320) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 675614713043927048) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825607806998102042) (lf 8560289158177139441734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326235)) (node (node (lf 10403094675) (lf 123158993305676) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 7305658327697637818380) (lf 12953559197) (lf 12953559197)) (lf 61029942616135) (lf 3440973)) (node (node (lf 18143888236565) (lf 139646433132596) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457193447558) (lf 828753600967917590) (lf 126457193447558) (lf 126457193447558)) (lf 16040911055) (lf 1008889885857349643))) (node (node (node (lf 1597587) (lf 112155958018059) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1103509461450686476) (lf 26941055131685) (lf 26941055131685)) (node (lf 663629) (lf 1071957877524906022) (lf 663629) (lf 663629)) (lf 14093884496544902398014)) (node (node (lf 139275) (lf 8043618171436002656284) (lf 139275) (lf 139275)) (node (lf 12550824099) (lf 1044936277747367944) (lf 12550824099) (lf 12550824099)) (lf 15101304989) (lf 3260711)) (node (node (lf 86321931657349) (lf 14630551642) (lf 86321931657349) (lf 86321931657349)) (node (lf 140200686117023) (lf 8560081960708442816524) (lf 140200686117023) (lf 140200686117023)) (lf 135805189808295) (lf 3424613)) (node (node (lf 1302559) (lf 1008908577555513402) (lf 1302559) (lf 1302559)) (node (lf 860229) (lf 7305649328194964455450) (lf 860229) (lf 860229)) (lf 974947) (lf 1144000075715018763))) (node (node (node (lf 10000375941) (lf 119852807929867) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 1103490771363348516) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704818709) (lf 909828291610361904) (lf 5704818709) (lf 5704818709)) (lf 1157564758855778496)) (node (node (lf 1302667) (lf 9372062967922403770396) (lf 1302667) (lf 1302667)) (node (lf 12819161239) (lf 828743704692031500) (lf 12819161239) (lf 12819161239)) (lf 1144037465621479630) (lf 3391797)) (node (node (lf 1677910025) (lf 9150449846254446313516) (lf 1677910025) (lf 1677910025)) (node (lf 106115557171377) (lf 8191264172823892541452) (lf 106115557171377) (lf 106115557171377)) (lf 16644907238) (lf 3424633)) (node (node (lf 14966841503) (lf 1144019866924793920) (lf 14966841503) (lf 14966841503)) (node (lf 14698504387) (lf 7674638252865355120666) (lf 14698504387) (lf 14698504387)) (lf 1859795) (lf 819211))) (node (node (node (lf 9739988966106397196292) (lf 94568200896536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468971) (lf 134705745166440) (lf 7449468971) (lf 7449468971)) (node (lf 794709) (lf 1044943977549987910) (lf 794709) (lf 794709)) (lf 3162383)) (node (node (lf 3288473609) (lf 819252) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909018) (lf 693631310576697356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 140752589668572) (lf 3440961)) (node (node (lf 85232590831888008332066826) (lf 9372062976718496792620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 8560027921910960783380) (lf 15235342531) (lf 15235342531)) (lf 129757540335786) (lf 3441023)) (node (node (lf 11476983971) (lf 123151745466452) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 8781650062872800903194) (lf 121510062301381) (lf 121510062301381)) (lf 17114800375) (lf 1008900880973791243)))) (node (node (node (node (lf 1138821) (lf 102261292744715) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1117019159478976612) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 7674737337554715590692) (lf 7449862223) (lf 7449862223)) (lf 2105533)) (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446912544912) (lf 6272586614173472079880) (lf 864788446912544912) (lf 864788446912544912)) (lf 122610245066955) (lf 3473693)) (node (node (lf 14161207443) (lf 704596) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 828755799320117260) (lf 69823350956091) (lf 69823350956091)) (lf 108203214782563847118798918) (lf 3490133)) (node (node (lf 1279039888305635340) (lf 126450683002932) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 581701) (lf 936849887629803542) (lf 581701) (lf 581701)) (lf 1144045712428351662) (lf 10469212171))) (node (node (node (lf 872488965) (lf 112159514984524) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 1103478675661520916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085556881) (lf 8560289140584953397286) (lf 123709085556881) (lf 123709085556881)) (lf 140203773386943)) (node (node (lf 90119) (lf 918820091528314908) (lf 90119) (lf 90119)) (node (lf 11363716796102272647188) (lf 8560172030501967134728) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 69825498701915) (lf 3244331)) (node (node (lf 85772108734596) (lf 126458870415456) (lf 85772108734596) (lf 85772108734596)) (node (lf 17114325167) (lf 999900281742016524) (lf 17114325167) (lf 17114325167)) (lf 9076843046387410583718) (lf 3424615)) (node (node (lf 6375612447) (lf 1008908577555529786) (lf 6375612447) (lf 6375612447)) (node (lf 663561) (lf 7305658335394219212826) (lf 663561) (lf 663561)) (lf 1007699) (lf 12482723851))) (node (node (node (lf 13221666949) (lf 139646433148939) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 134702523793446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839052823) (lf 7305793455477668479024) (lf 5839052823) (lf 5839052823)) (lf 3482023)) (node (node (lf 1433735) (lf 11543429164) (lf 1433735) (lf 1433735)) (node (lf 855785096216887446) (lf 7453151215494289850380) (lf 855785096216887446) (lf 855785096216887446)) (lf 1144037465621381278) (lf 3522869)) (node (node (lf 2214797321) (lf 981879282807242796) (lf 2214797321) (lf 2214797321)) (node (lf 1153027620231151792) (lf 8781587004781436207116) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2031849) (lf 3187075)) (node (node (lf 87045020344130017658339344) (lf 1117004865827668044) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 42336231399437) (lf 1044936278955327514) (lf 42336231399437) (lf 42336231399437)) (lf 991349) (lf 16644104312))) (node (node (node (lf 83572078723204) (lf 10201366552) (lf 83572078723204) (lf 83572078723204)) (node (lf 11879702699) (lf 1103496271203270726) (lf 11879702699) (lf 11879702699)) (node (lf 696345) (lf 1044949475108126800) (lf 696345) (lf 696345)) (lf 3293455)) (node (node (lf 9731940489) (lf 12482953274) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 7305604284502109274124) (lf 105015911276699) (lf 105015911276699)) (lf 6913040483) (lf 3547567)) (node (node (lf 120407194837147) (lf 981886979388424244) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505150531) (lf 1044936278552674324) (lf 55530505150531) (lf 55530505150531)) (lf 893005) (lf 702645113813434392)) (node (node (lf 15235113123) (lf 139646433149012) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132676) (lf 999892582073188384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2089207) (lf 102258474123275))))) (node (node (node (node (node (lf 155653) (lf 9328836660) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 139646433263700) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898083468) (lf 122058139484192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9445854497302812360888)) (node (node (lf 352267) (lf 1116976278525083672) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 5460866824533992112136) (lf 12819226795) (lf 12819226795)) (node (lf 991257) (lf 7674737355146901635140) (lf 991257) (lf 991257)) (lf 3211543)) (node (node (lf 14027202705) (lf 12885590080) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844155546) (lf 101164465258508) (lf 855787295844155546) (lf 855787295844155546)) (lf 1859747) (lf 3342663)) (node (node (lf 120409073868947) (lf 981896874993221684) (lf 120409073868947) (lf 120409073868947)) (node (lf 112163408068740) (lf 7453178242589612261398) (lf 112163408068740) (lf 112163408068740)) (lf 1941709) (lf 774702701744422923))) (node (node (node (lf 1204359) (lf 105558888153099) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 1103490769484300296) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 855785095410728998) (lf 13893198023) (lf 13893198023)) (lf 1941693)) (node (node (lf 112710479093893) (lf 8043555121041219354652) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 828753600028393480) (lf 105564995944592) (lf 105564995944592)) (lf 999920078253867162) (lf 3244321)) (node (node (lf 29139004465171) (lf 14630469718) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691405487) (lf 8191120057635816423436) (lf 106115691405487) (lf 106115691405487)) (lf 128108608413863) (lf 3539291)) (node (node (lf 121506572230797) (lf 139646433263668) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436399625) (lf 7674737329858134196246) (lf 5436399625) (lf 5436399625)) (lf 7047094321) (lf 918820090991050763))) (node (node (node (lf 2483134469) (lf 9328836692) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511147) (lf 765696606900404250) (lf 103915728511147) (lf 103915728511147)) (node (lf 123159329751184) (lf 936849888971980842) (lf 123159329751184) (lf 123159329751184)) (lf 1148553160883421374)) (node (node (lf 647215) (lf 85768618557468) (lf 647215) (lf 647215)) (node (lf 12819308711) (lf 5534689831825006821388) (lf 12819308711) (lf 12819308711)) (lf 105785658223678075989245982) (lf 3440941)) (node (node (lf 711652314142883974) (lf 139654620758136) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926223028272) (lf 8191210129628363997196) (lf 175926223028272) (lf 175926223028272)) (lf 66527500755045) (lf 3408241)) (node (node (lf 6375596055) (lf 1144016568390025274) (lf 6375596055) (lf 6375596055)) (node (lf 12175202411205714526218) (lf 7305676349792728727578) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 111830139851395718072385586) (lf 688139))) (node (node (node (lf 319495) (lf 123152013983755) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1103490772168654896) (lf 1433647) (lf 1433647)) (node (lf 5839167513) (lf 891820490707484740) (lf 5839167513) (lf 5839167513)) (lf 3260681)) (node (node (lf 7600842271574581133446) (lf 139649520484396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953526425) (lf 6272568601973985820684) (lf 12953526425) (lf 12953526425)) (lf 53332689952801) (lf 3506491)) (node (node (lf 84122707067016) (lf 981879283478380588) (lf 84122707067016) (lf 84122707067016)) (node (lf 5033746499) (lf 828744804740546580) (lf 5033746499) (lf 5033746499)) (lf 16040878283) (lf 3441021)) (node (node (lf 2885984291) (lf 1144026463994560588) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531337228) (lf 7453376403172240179226) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023543) (lf 94561490010123)))) (node (node (node (node (lf 155659) (lf 139646432870411) (lf 155659) (lf 155659)) (node (lf 11544076420) (lf 1117015860944044118) (lf 11544076420) (lf 11544076420)) (node (lf 6376005711) (lf 1071971067906097184) (lf 6376005711) (lf 6376005711)) (lf 1040507)) (node (node (lf 1400971) (lf 981868287690981400) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 828743704423596040) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844703002650) (lf 8560289157077627813956) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326231)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 8560027917512914272268) (lf 12685107373) (lf 12685107373)) (lf 107598678076771388835266596) (lf 3342667)) (node (node (lf 8043618171440365453450) (lf 5772050484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 999881586956828694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523735143) (lf 83568521052171))) (node (node (node (lf 1335435) (lf 1116998268757737483) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1103472078054785036) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 936849888703545382) (lf 16040714439) (lf 16040714439)) (lf 69826438225983)) (node (node (lf 7526974222789667537028) (lf 85767678754844) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1532083) (lf 891813890416492552) (lf 1532083) (lf 1532083)) (lf 14832853197) (lf 3162407)) (node (node (lf 46732801187861) (lf 16643981398) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575583) (lf 7453277316283856453644) (lf 12953575583) (lf 12953575583)) (lf 135805726941383) (lf 3408225)) (node (node (lf 990895282651873420) (lf 9371864826031473524794) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 663621) (lf 891797393312579610) (lf 663621) (lf 663621)) (lf 1657384043480219696) (lf 1008892084880637963))) (node (node (node (lf 10000343173) (lf 6711574539) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 134701180551200) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 7674755355251759988778) (lf 14698569923) (lf 14698569923)) (lf 17249018081)) (node (node (lf 1302673) (lf 1008892085149630492) (lf 1302673) (lf 1302673)) (node (lf 16577405095) (lf 6124985642184786214924) (lf 16577405095) (lf 16577405095)) (lf 140202833862815) (lf 3178801)) (node (node (lf 1677910037) (lf 8043618180232095678508) (lf 1677910037) (lf 1677910037)) (node (lf 106115691421873) (lf 8191246158425383026700) (lf 106115691421873) (lf 106115691421873)) (lf 860261) (lf 3252619)) (node (node (lf 14966579355) (lf 1144019866924777536) (lf 14966579355) (lf 14966579355)) (node (lf 13758980291) (lf 8781415875692177211418) (lf 13758980291) (lf 13758980291)) (lf 2023651) (lf 1138774))) (node (node (node (lf 1368199) (lf 139646433263627) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 107764488560708) (lf 7449485359) (lf 7449485359)) (node (lf 991319) (lf 1071964475802632260) (lf 991319) (lf 991319)) (lf 3244301)) (node (node (lf 3288473613) (lf 704564) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 7453160222693544607756) (lf 1531963) (lf 1531963)) (lf 141302345490641) (lf 3309887)) (node (node (lf 1269787) (lf 1116987273641754668) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 101165002129428) (lf 15235326147) (lf 15235326147)) (lf 130857723248842) (lf 3359103)) (node (node (lf 11476967587) (lf 1144026463994675276) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 8191291202118238208026) (lf 114912724082829) (lf 114912724082829)) (lf 8523800679) (lf 94563637493771)))) (node (node (node (node (lf 548899) (lf 102263910203450) (lf 548899) (lf 548899)) (node (lf 1324114368627269638) (lf 1144050653250650198) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7449731147) (lf 8560081973902582349860) (lf 7449731147) (lf 7449731147)) (lf 208915397509228)) (node (node (lf 80999653353768227677749252) (lf 9371927857734559154200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 828744803935240200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610379350171) (lf 8781650087062056714310) (lf 122610379350171) (lf 122610379350171)) (lf 3375389)) (node (node (lf 14161191059) (lf 13691027532) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 7453232280287582666764) (lf 12684992669) (lf 12684992669)) (lf 61029942616103) (lf 3457357)) (node (node (lf 18143888236557) (lf 119852807929908) (lf 18143888236557) (lf 18143888236557)) (node (lf 126457663250566) (lf 7305658333195195957270) (lf 126457663250566) (lf 126457663250566)) (lf 16040911023) (lf 1035911486239457304))) (node (node (node (lf 1597603) (lf 981896874993221643) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1071933684980760588) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 7305793449980110340134) (lf 6510223437) (lf 6510223437)) (lf 141304358887647)) (node (node (lf 253969) (lf 837755299309240348) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 1071957875511640072) (lf 12550824083) (lf 12550824083)) (lf 14832738461) (lf 3309863)) (node (node (lf 85772108734610) (lf 136354072559706) (lf 85772108734610) (lf 85772108734610)) (node (lf 12819325103) (lf 891813890684928012) (lf 12819325103) (lf 12819325103)) (lf 9076870068535266394310) (lf 3457381)) (node (node (lf 2214846491) (lf 102261292957754) (lf 2214846491) (lf 2214846491)) (node (lf 565257) (lf 7453223280784909303834) (lf 565257) (lf 565257)) (lf 974931) (lf 11543085067))) (node (node (node (lf 11074117765) (lf 123154362794070) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 1103496268921569316) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308434414017740820) (lf 936849889374634032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195139)) (node (node (lf 1433739) (lf 102266124582956) (lf 1433739) (lf 1433739)) (node (lf 16577454247) (lf 7010429357724455305228) (lf 16577454247) (lf 16577454247)) (lf 1008928926708908190) (lf 3424565)) (node (node (lf 18143619751945) (lf 918828887621337132) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197695665) (lf 8560199054298754662412) (lf 141300197695665) (lf 141300197695665)) (lf 1908966) (lf 3449251)) (node (node (lf 35736342732825) (lf 112155958083660) (lf 35736342732825) (lf 35736342732825)) (node (lf 8043708269824413548682) (lf 8191147086930162090010) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859763) (lf 15435874315))) (node (node (node (lf 84122371432581) (lf 10200973336) (lf 84122371432581) (lf 84122371432581)) (node (lf 4228243495) (lf 127555697860712) (lf 4228243495) (lf 4228243495)) (node (lf 8120967253) (lf 1071965575314260038) (lf 8120967253) (lf 8120967253)) (lf 3211535)) (node (node (lf 3288604689) (lf 16643981364) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957843482) (lf 6272586616372495335436) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 140752589668560) (lf 3473729)) (node (node (lf 85232590957989897410068490) (lf 918836583665713204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 828753600833699860) (lf 14161633475) (lf 14161633475)) (lf 130857051963562) (lf 3506559)) (node (node (lf 12013854883) (lf 6711590996) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323589) (lf 1044925280483049504) (lf 130306155323589) (lf 130306155323589)) (lf 16712130791) (lf 94564711235595)))) (node (node (node (node (lf 1204357) (lf 1116994970222805003) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 9372063008604333998182) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 8560199067492894195748) (lf 14027448523) (lf 14027448523)) (lf 2007277)) (node (node (lf 95118293082253) (lf 10469802012) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995961004) (lf 7453178234893030866952) (lf 105564995961004) (lf 105564995961004)) (lf 122610245066907) (lf 3490077)) (node (node (lf 12013756563) (lf 15033172052) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893935505438) (lf 7010528436916257636364) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 108203214782563847118798886) (lf 3359067)) (node (node (lf 1279038238836817932) (lf 136347495612468) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7047012421) (lf 1044936278686892054) (lf 7047012421) (lf 7047012421)) (lf 7449976881) (lf 774704900767711243))) (node (node (node (lf 1409359877) (lf 1117004865827602443) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 909808496441638932) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123159329751244) (lf 8781650069469870669862) (lf 123159329751244) (lf 123159329751244)) (lf 1153061708850118878)) (node (node (lf 253963) (lf 85767679016988) (lf 253963) (lf 253963)) (node (lf 1387172460461588500) (lf 7674737322161552801800) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 69825498701911) (lf 3309867)) (node (node (lf 10256524826167014998022) (lf 139653010145376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325151) (lf 1044936278015803404) (lf 17114325151) (lf 17114325151)) (lf 9076870068535266164902) (lf 3457383)) (node (node (lf 2080595991) (lf 102261292974138) (lf 2080595991) (lf 2080595991)) (node (lf 7047094281) (lf 7453232287984164061210) (lf 7047094281) (lf 7047094281)) (lf 1007667) (lf 12483387450))) (node (node (node (lf 13221798021) (lf 1008926169741606923) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1103496269055787046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 7674737344151785357360) (lf 52232641372183) (lf 52232641372183)) (lf 3383707)) (node (node (lf 1695879) (lf 123156845821996) (lf 1695879) (lf 1695879)) (node (lf 1107989974287270038) (lf 7674512144379207122956) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1144036915530023070) (lf 3359035)) (node (node (lf 84122774184073) (lf 94564711563308) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231119024) (lf 8560289126291302236172) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040960227) (lf 3219847)) (node (node (lf 87046200935750735069642768) (lf 1144026463994544204) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388872717) (lf 1071957876719599642) (lf 44535388872717) (lf 44535388872717)) (lf 958565) (lf 16643981323))) (node (node (node (lf 83572548509830) (lf 774702704563159064) (lf 83572548509830) (lf 83572548509830)) (node (lf 11879702695) (lf 1103509465343000646) (lf 11879702695) (lf 11879702695)) (node (lf 8120868889) (lf 1071971072872398928) (lf 8120868889) (lf 8120868889)) (lf 3326223)) (node (node (lf 11879456909) (lf 123157785346106) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 7453178237092054122508) (lf 105015911211163) (lf 105015911211163)) (lf 6778806339) (lf 3211591)) (node (node (lf 102814874558611) (lf 1116994970222805044) (lf 102814874558611) (lf 102814874558611)) (node (lf 6778626117) (lf 7305793440084505690132) (lf 6778626117) (lf 6778626117)) (lf 892973) (lf 702645106632753163)) (node (node (lf 1351717) (lf 119853479051348) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 936845484885409824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023655) (lf 105557411659787))))) (node (node (node (node (node (lf 286725) (lf 119852807651339) (lf 286725) (lf 286725)) (node (lf 11544076450) (lf 1117019159478976596) (lf 11544076450) (lf 11544076450)) (node (lf 1695823) (lf 127555697704992) (lf 1695823) (lf 1695823)) (lf 1153058410315284664)) (node (node (lf 614411) (lf 83568655761432) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 828739306377019400) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 8191246189211708604484) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 936845489248239752) (lf 12885606464) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 846779546229620890) (lf 891789696731185164) (lf 846779546229620890) (lf 846779546229620890)) (lf 107598678076773038304280644) (lf 3162443)) (node (node (lf 6862900449933387776138) (lf 1008918473160097844) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13222035588) (lf 101165136347158) (lf 13222035588) (lf 13222035588)) (lf 1941677) (lf 837753097467133963))) (node (node (node (lf 1335431) (lf 981890277923356683) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 1103496267042521096) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 882806693175001126) (lf 14966972619) (lf 14966972619)) (lf 1810621)) (node (node (lf 112711552835717) (lf 9150359765465805717532) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 7305658325498614562824) (lf 1466419) (lf 1466419)) (lf 999920078253801626) (lf 3277089)) (node (node (lf 29139004497941) (lf 15033172054) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691405471) (lf 8560054939110678544396) (lf 106115691405471) (lf 106115691405471)) (lf 131407143526599) (lf 3211615)) (node (node (lf 846763051944411276) (lf 1117019159478976564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 860231) (lf 8191246163922941165590) (lf 860231) (lf 860231)) (lf 1657385143260479568) (lf 85767544340491))) (node (node (node (lf 4630618117) (lf 119852807913483) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 765696607303057434) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329734800) (lf 999900283755282474) (lf 123159329734800) (lf 123159329734800)) (lf 17249067257)) (node (node (lf 81605370723245044590002182) (lf 1035913683047989276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819308695) (lf 5682263784414951669772) (lf 12819308695) (lf 12819308695)) (lf 123710025195727) (lf 3457325)) (node (node (lf 1253401) (lf 1008900880973856812) (lf 1253401) (lf 1253401)) (node (lf 175926223028256) (lf 7305793435686459179020) (lf 175926223028256) (lf 175926223028256)) (lf 8121032807) (lf 3457393)) (node (node (lf 6375858207) (lf 9372062984415078187066) (lf 6375858207) (lf 6375858207)) (node (lf 12175256455500821782538) (lf 7453250302382673575962) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 2023669) (lf 1138772))) (node (node (node (lf 581639) (lf 1117015860944044043) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1103496269726875696) (lf 3288719403) (lf 3288719403)) (node (lf 794711) (lf 936856486981271620) (lf 794711) (lf 794711)) (lf 3293449)) (node (node (lf 1187857) (lf 12482723892) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 828744804203675660) (lf 16711688377) (lf 16711688377)) (lf 6510223393) (lf 3522875)) (node (node (lf 101165338640532) (lf 1008900881242652716) (lf 101165338640532) (lf 101165338640532)) (node (lf 13356277955) (lf 7305586274501646270484) (lf 13356277955) (lf 13356277955)) (lf 16040878251) (lf 3473789)) (node (node (lf 2886000675) (lf 1008918473428697164) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 7674737332057157451802) (lf 114912724082885) (lf 114912724082885)) (lf 8523817079) (lf 837764092583575563)))) (node (node (node (node (lf 286731) (lf 864793387331960843) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1144037459110920278) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 1044957166320730144) (lf 7449747535) (lf 7449747535)) (lf 1007707)) (node (node (lf 1663115) (lf 1008889885857857560) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 7231790284410349322248) (lf 1450033) (lf 1450033)) (node (lf 12765696389844702937114) (lf 8191291226307494019142) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195163)) (node (node (lf 1812127763) (lf 13690896460) (lf 1812127763) (lf 1812127763)) (node (lf 12685107357) (lf 6272640659568023879692) (lf 12685107357) (lf 12685107357)) (lf 107598678076773038304034852) (lf 3375437)) (node (node (lf 8043618172539877081226) (lf 6711574580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 113263053914246) (lf 7305649325995941199894) (lf 113263053914246) (lf 113263053914246)) (lf 13503584176538181550126) (lf 83571944112152))) (node (node (node (lf 1597579) (lf 1144019866924613643) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1103490769752735756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 999900283486847014) (lf 16040845519) (lf 16040845519)) (lf 14093884496544902529118)) (node (node (lf 7527046280383705464964) (lf 1116978477548339228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466531) (lf 936849886690279432) (lf 1466531) (lf 1466531)) (lf 14832853149) (lf 3211559)) (node (node (lf 46732801122309) (lf 17046683734) (lf 46732801122309) (lf 46732801122309)) (node (lf 17114341567) (lf 7674638245168773726220) (lf 17114341567) (lf 17114341567)) (lf 135805726941351) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 102260353433658) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094341) (lf 909811792090497050) (lf 7047094341) (lf 7047094341)) (lf 958547) (lf 85768618082315))) (node (node (node (lf 11074084997) (lf 136347495596043) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511141) (lf 111058526748704) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 882806693846089776) (lf 14698569875) (lf 14698569875)) (lf 17249018049)) (node (node (lf 1433745) (lf 9150593952646429409308) (lf 1433745) (lf 1433745)) (node (lf 16577405079) (lf 6272559594774731063308) (lf 16577405079) (lf 16577405079)) (lf 140202699612367) (lf 3244337)) (node (node (lf 18143619768329) (lf 9150422824656682041388) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 8560181039900245147660) (lf 106115691389105) (lf 106115691389105)) (lf 991337) (lf 3375481)) (node (node (lf 12819095703) (lf 981890277923536960) (lf 12819095703) (lf 12819095703)) (node (lf 14698520779) (lf 828759098794573850) (lf 14698520779) (lf 14698520779)) (lf 2023635) (lf 15033491552))) (node (node (node (lf 1630343) (lf 1144050653250650123) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 114361558278224) (lf 3154468903) (lf 3154468903)) (node (lf 712729) (lf 936857586492899398) (lf 712729) (lf 712729)) (lf 3260685)) (node (node (lf 5435957261) (lf 14630469684) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 8191029985643268849676) (lf 34638576050203) (lf 34638576050203)) (lf 1153045214564942032) (lf 3350935)) (node (node (lf 50031738724379) (lf 1144008871808630828) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 891794094777696276) (lf 13624729795) (lf 13624729795)) (lf 130857723248810) (lf 3383707)) (node (node (lf 12013838499) (lf 9150621000632472748108) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871749) (lf 8560226083593100328986) (lf 130305886871749) (lf 130305886871749)) (lf 8523800663) (lf 94563771711499)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102260353220619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1144037459110953056) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 936849888569327652) (lf 6375989319) (lf 6375989319)) (lf 2105581)) (node (node (lf 81000833945388945089052676) (lf 9371954879332323426328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 7231799291609604079624) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733439131) (lf 8560289163674697580624) (lf 121510733439131) (lf 121510733439131)) (lf 3391773)) (node (node (lf 10403111059) (lf 126457528238156) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 8560036924712169029644) (lf 1564735) (lf 1564735)) (lf 57731273252903) (lf 3490125)) (node (node (lf 15944730714125) (lf 123151745466420) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 7305703369191469744150) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17114718415) (lf 1116976279532273688))) (node (node (node (lf 7158066364012550996100) (lf 1008918473160097803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1071933685383413772) (lf 24741897609229) (lf 24741897609229)) (node (lf 794705) (lf 7674737338654227218470) (lf 794705) (lf 794705)) (lf 140204310388959)) (node (node (lf 385041) (lf 9150422815860589019164) (lf 385041) (lf 385041)) (node (lf 1387172460461703204) (lf 7305793433487435923464) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1826911) (lf 3326247)) (node (node (lf 83572884127876) (lf 139652607492186) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819325087) (lf 909828289194442764) (lf 12819325087) (lf 12819325087)) (lf 9076870068535266394278) (lf 3506533)) (node (node (lf 2214846487) (lf 1116994970223018042) (lf 2214846487) (lf 2214846487)) (node (lf 7046995977) (lf 6272640667264605274138) (lf 7046995977) (lf 7046995977)) (lf 974899) (lf 11543863340))) (node (node (node (lf 13221601413) (lf 123151745466379) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 1103509463061299236) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376054855) (lf 1044936280431722544) (lf 6376054855) (lf 6376054855)) (lf 3318163)) (node (node (lf 1695883) (lf 112161729380396) (lf 1695883) (lf 1695883)) (node (lf 16577454231) (lf 7231790286609372577804) (lf 16577454231) (lf 16577454231)) (lf 1144037465621479582) (lf 3473717)) (node (node (lf 2214797333) (lf 918828888695078956) (lf 2214797333) (lf 2214797333)) (node (lf 869299194305118384) (lf 8781559983183671934988) (lf 869299194305118384) (lf 869299194305118384)) (lf 16644907238) (lf 3473785)) (node (node (lf 53330676293661) (lf 112156897607756) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679437) (lf 909828290133966874) (lf 1679437) (lf 1679437)) (lf 1728691) (lf 15436177510))) (node (node (node (lf 684626317392527492) (lf 10201235480) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 1103490773510832196) (lf 7449468967) (lf 7449468967)) (node (lf 6510256153) (lf 1044946176573243466) (lf 6510256153) (lf 6510256153)) (lf 3244303)) (node (node (lf 5436088337) (lf 17046683700) (lf 5436088337) (lf 5436088337)) (node (lf 11585104749883086422042) (lf 828747003226963980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 140752589652176) (lf 3506497)) (node (node (lf 87421711769747) (lf 102260219002932) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 891813891221798932) (lf 15235375299) (lf 15235375299)) (lf 1941613) (lf 3539327)) (node (node (lf 15235080355) (lf 126450683002964) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 101166210138144) (lf 114912724033677) (lf 114912724033677)) (lf 2040055) (lf 1116987273641295883)))) (node (node (node (node (lf 1335429) (lf 1144016568389681163) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 1103472077786349576) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 8560226089090658467876) (lf 14027448519) (lf 14027448519)) (lf 2007261)) (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318457409680) (lf 101164196823048) (lf 97318457409680) (lf 97318457409680)) (lf 122610245001371) (lf 3522845)) (node (node (lf 14161240211) (lf 819284) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719620923834398) (lf 7305676342096147333132) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 128108608643271) (lf 3391835)) (node (node (lf 1279039888305586188) (lf 139646433148980) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294601) (lf 7305766419586253045782) (lf 4765294601) (lf 4765294601)) (lf 7449944145) (lf 85765396856843))) (node (node (node (lf 2483101701) (lf 1144026463994478603) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 1044916485665652756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322190992) (lf 7305703380186586021930) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1153061708850118846)) (node (node (lf 385035) (lf 1008892084881096732) (lf 385035) (lf 385035)) (node (lf 12819308723) (lf 8560181037701221892104) (lf 12819308723) (lf 12819308723)) (lf 69825364451415) (lf 3326251)) (node (node (lf 84023517438318590189256710) (lf 16643981412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9371810785588751483038) (lf 7305766414088694906892) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 4228112411) (lf 1116994970223034426) (lf 4228112411) (lf 4228112411)) (node (lf 860169) (lf 6494019610548032061466) (lf 860169) (lf 860169)) (lf 811091) (lf 12885426187))) (node (node (node (lf 1105927) (lf 119853479051275) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 1103509463195516966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510272597) (lf 8191246178216592326704) (lf 6510272597) (lf 6510272597)) (lf 3178761)) (node (node (lf 1433759) (lf 11543543852) (lf 1433759) (lf 1433759)) (node (lf 1107986675349635222) (lf 8191020978444014092300) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1843297) (lf 3391803)) (node (node (lf 101715094462601) (lf 1116987273641623596) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620096901296) (lf 8781650055176219508748) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16040960203) (lf 3375485)) (node (node (lf 87046201075363972919787536) (lf 1008918473160179788) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12249124497688531386436) (lf 7453340374375221149722) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 958549) (lf 16644137080))) (node (node (node (lf 1138699) (lf 774702705502683160) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 1103509466014089296) (lf 12819243183) (lf 12819243183)) (node (lf 991329) (lf 1044957171689521246) (lf 991329) (lf 991329)) (lf 3195157)) (node (node (lf 14026940557) (lf 12483067962) (lf 14026940557) (lf 14026940557)) (node (lf 102816351084699) (lf 8191048000041778364428) (lf 102816351084699) (lf 102816351084699)) (lf 1892579) (lf 3227975)) (node (node (lf 120407060603027) (lf 1116998268757737524) (lf 120407060603027) (lf 120407060603027)) (node (lf 6778691653) (lf 8560289130689348747284) (lf 6778691653) (lf 6778691653)) (lf 7315693645) (lf 10201653272)) (node (node (lf 55528894341157) (lf 123152013983828) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707800064226900869260) (lf 108863999754272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2039929) (lf 112155286732811))))) (node (node (node (node (node (lf 548869) (lf 6711312395) (lf 548869) (lf 548869)) (node (lf 11074289796) (lf 1144050653250650196) (lf 11074289796) (lf 11074289796)) (node (lf 5436465227) (lf 891820483057057824) (lf 5436465227) (lf 5436465227)) (lf 1121531563521933496)) (node (node (lf 1155211) (lf 1008889885857841176) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 5534689829625983565832) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 8560181070686570725444) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 909804095509102604) (lf 855786745484361882) (lf 855786745484361882)) (lf 107598678076773038304280612) (lf 3195211)) (node (node (lf 8043492070650799079562) (lf 112156897542196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 112163408068740) (lf 891795194289324054) (lf 112163408068740) (lf 112163408068740)) (lf 15906480301) (lf 864774695634010123))) (node (node (node (lf 1597575) (lf 1008911876090232843) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 1103509461182251016) (lf 12550774955) (lf 12550774955)) (node (lf 16040714443) (lf 891813892429758502) (lf 16040714443) (lf 16040714443)) (lf 1153055660864929980)) (node (node (lf 112711552966797) (lf 9371720694350722990108) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 828759097586614280) (lf 3959857203) (lf 3959857203)) (lf 990912328639266970) (lf 3195173)) (node (node (lf 46731190542357) (lf 819286) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117051) (lf 8781415867995595816972) (lf 140200686117051) (lf 140200686117051)) (lf 131407143526567) (lf 3277151)) (node (node (lf 990878240020267148) (lf 918836584202731578) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581641) (lf 765696601867157530) (lf 581641) (lf 581641)) (lf 1657385143260479536) (lf 85767678558219))) (node (node (node (lf 4630683653) (lf 123151745449995) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 909811794976522266) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1044936280029069354) (lf 6107603027) (lf 6107603027)) (lf 17249067233)) (node (node (lf 1187979) (lf 1116978477548617756) (lf 1187979) (lf 1187979)) (node (lf 16577454265) (lf 666609712812425228) (lf 16577454265) (lf 16577454265)) (lf 140202833862875) (lf 3506477)) (node (node (lf 18143619768341) (lf 1116987273641361452) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 7453376395475658784780) (lf 175926222913568) (lf 175926222913568)) (lf 860263) (lf 3482023)) (node (node (lf 10671579287) (lf 105559827841088) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500754599946) (lf 7674611231267590848538) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007267) (lf 1106006))) (node (node (node (lf 1122439) (lf 1144037459110920203) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 1103509463866605616) (lf 3288719399) (lf 3288719399)) (node (lf 8120967255) (lf 999906881764573252) (lf 8120967255) (lf 8120967255)) (lf 3178765)) (node (node (lf 1140957193) (lf 13690830900) (lf 1140957193) (lf 1140957193)) (node (lf 16711622809) (lf 7010438364923710062604) (lf 16711622809) (lf 16711622809)) (lf 1585320401457250336) (lf 3244351)) (node (node (lf 101165338640520) (lf 9150593961442522431532) (lf 101165338640520) (lf 101165338640520)) (node (lf 13624713411) (lf 828747003763834900) (lf 13624713411) (lf 13624713411)) (lf 16040681643) (lf 3506557)) (node (node (lf 3422904355) (lf 9150593979034708475980) (lf 3422904355) (lf 3422904355)) (node (lf 121510062301387) (lf 7674755346455666966554) (lf 121510062301387) (lf 121510062301387)) (lf 8121147495) (lf 864785690750451723)))) (node (node (node (node (lf 548875) (lf 918836583665713163) (lf 548875) (lf 548875)) (node (lf 1324083581831888902) (lf 139646433263702) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5302214727) (lf 828753601907441700) (lf 5302214727) (lf 5302214727)) (lf 1007675)) (node (node (lf 1155085) (lf 1143997876692238360) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 7305577260705321746440) (lf 4362477615) (lf 4362477615)) (node (lf 12765696388194831515674) (lf 8560226107782356140102) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244315)) (node (node (lf 10134659219) (lf 119860458373196) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 828753600296828940) (lf 12953559213) (lf 12953559213)) (lf 1892455) (lf 3391821)) (node (node (lf 1286173) (lf 136347495596084) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 8560027923010472411158) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17114718439) (lf 1008889888475185176))) (node (node (node (lf 1335443) (lf 112155823800331) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 909804098797781004) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1044936279760633894) (lf 1712209) (lf 1712209)) (lf 14093884496544902529086)) (node (node (lf 7527046286980976582794) (lf 7527109337371195686940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466515) (lf 999900281473581064) (lf 1466515) (lf 1466515)) (lf 15101305037) (lf 3227943)) (node (node (lf 83418980732527781374738436) (lf 123159932829786) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200686117039) (lf 8191147079233580695564) (lf 140200686117039) (lf 140200686117039)) (lf 131407143297191) (lf 3391845)) (node (node (lf 990895282651824268) (lf 981886979388637242) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5436383241) (lf 936833390257373210) (lf 5436383241) (lf 5436383241)) (lf 1007735) (lf 1116978477548142603))) (node (node (node (lf 13221568645) (lf 139646433132555) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 792723702625468452) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860928987282) (lf 891813893100847152) (lf 119860928987282) (lf 119860928987282)) (lf 17248821441)) (node (node (lf 1695889) (lf 1144000075715608604) (lf 1695889) (lf 1695889)) (node (lf 12819259559) (lf 6493920523659648335884) (lf 12819259559) (lf 12819259559)) (lf 140202699612319) (lf 3309873)) (node (node (lf 2214797335) (lf 9371783753541599313964) (lf 2214797335) (lf 2214797335)) (node (lf 141300197744817) (lf 8781541968785162420236) (lf 141300197744817) (lf 141300197744817)) (lf 16644907238) (lf 3408249)) (node (node (lf 14966579351) (lf 105559827857472) (lf 14966579351) (lf 14966579351)) (node (lf 14698537163) (lf 7453277323980437848090) (lf 14698537163) (lf 14698537163)) (lf 2023603) (lf 15033171979))) (node (node (node (lf 1122313) (lf 9150287705672744402968) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 114361558327376) (lf 4228243499) (lf 4228243499)) (node (lf 8120885273) (lf 999907981276201030) (lf 8120885273) (lf 8120885273)) (lf 3293453)) (node (node (lf 2214731785) (lf 15033172020) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909034) (lf 8781325796003048243212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 123709958095056) (lf 3408193)) (node (node (lf 50031738740763) (lf 9150620983040286703660) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 936830091722489876) (lf 14161600707) (lf 14161600707)) (lf 130857723052202) (lf 3408255)) (node (node (lf 15235063971) (lf 9372062994310682837068) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 8781587012478017601562) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679) (lf 981879282806915083)))) (node (node (node (node (lf 1106053) (lf 981886979388424203) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 9372063005305799114848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 1044936279626416164) (lf 7449731143) (lf 7449731143)) (lf 2105565)) (node (node (lf 81000834017446539126980612) (lf 1143997876692353048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 7305586267904576503816) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510733373595) (lf 8781695136252470034526) (lf 121510733373595) (lf 121510733373595)) (lf 3440925)) (node (node (lf 12013723795) (lf 136353133035596) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244527) (lf 8781397853597086302220) (lf 35738356244527) (lf 35738356244527)) (lf 61029808136231) (lf 3539277)) (node (node (lf 18143888187405) (lf 6711590964) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436399685) (lf 891813891356016662) (lf 5436399685) (lf 5436399685)) (lf 17114718383) (lf 1143997877296545816))) (node (node (node (lf 1089541) (lf 112156897542155) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1103472078591655956) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 8191246172719034187814) (lf 123709085573325) (lf 123709085573325)) (lf 140204310388927)) (node (node (lf 647185) (lf 9150449837458353291292) (lf 647185) (lf 647185)) (node (lf 1387172460461703188) (lf 7674728314962298044424) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 53332690034775) (lf 3195179)) (node (node (lf 85771907383428) (lf 15033204832) (lf 85771907383428) (lf 85771907383428)) (node (lf 17114325179) (lf 936849886958714892) (lf 17114325179) (lf 17114325179)) (lf 8781695141208057757862) (lf 3359079)) (node (node (lf 4228128799) (lf 1144016568389894202) (lf 4228128799) (lf 4228128799)) (node (lf 860241) (lf 828753601236353050) (lf 860241) (lf 860241)) (lf 1007715) (lf 425995))) (node (node (node (lf 11074183301) (lf 123154631229526) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1103512761596231716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376054807) (lf 7305766433879904206896) (lf 6376054807) (lf 6376054807)) (lf 3449251)) (node (node (lf 1302663) (lf 11543412780) (lf 1302663) (lf 1302663)) (node (lf 16577257623) (lf 7305577262904345001996) (lf 16577257623) (lf 16577257623)) (lf 9371954918371161129118) (lf 3506485)) (node (node (lf 1677893641) (lf 9371864818334892130348) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231151800) (lf 8191291194421656813580) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16644907238) (lf 3539321)) (node (node (lf 53330676293657) (lf 1035940071327039564) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388921869) (lf 936849887898239002) (lf 44535388921869) (lf 44535388921869)) (lf 1108019663920054450) (lf 16643981319))) (node (node (node (lf 79174032212100) (lf 10201251864) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 1103509465208782916) (lf 7449600047) (lf 7449600047)) (node (lf 991317) (lf 999913478834339920) (lf 991317) (lf 991317)) (lf 3260687)) (node (node (lf 5436219409) (lf 12482936890) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559963) (lf 7010456379322219577356) (lf 105016045559963) (lf 105016045559963)) (lf 1859683) (lf 3522881)) (node (node (lf 102815008792731) (lf 102260353220660) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 936849887495585812) (lf 1613893) (lf 1613893)) (lf 893029) (lf 85771235328007)) (node (node (lf 12013887651) (lf 136347495612500) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 101166478606368) (lf 130306155323533) (lf 130306155323533)) (lf 17114783975) (lf 1144008871808172043)))) (node (node (node (node (lf 1597573) (lf 918839882200645643) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1103478674856214536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 828755801064947750) (lf 14966989007) (lf 14966989007)) (lf 2007229)) (node (node (lf 112711552868493) (lf 139648446742556) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 891787497707929608) (lf 864788446912544912) (lf 864788446912544912)) (lf 120410684874907) (lf 3178785)) (node (node (lf 7748434236364146507923) (lf 16643981396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732696719070832476190) (lf 7453250294686092181516) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 131407277777095) (lf 3473755)) (node (node (lf 86322065875085) (lf 119853479051316) (lf 86322065875085) (lf 86322065875085)) (node (lf 663623) (lf 7305793441184017317910) (lf 663623) (lf 663623)) (lf 7449944113) (lf 837755296490422283))) (node (node (node (lf 4630585349) (lf 9060401236) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 1103490770423824406) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912791199888) (lf 8560081977201117233194) (lf 114912791199888) (lf 114912791199888)) (lf 1153061708849987774)) (node (node (lf 385055) (lf 1116978477548601372) (lf 385055) (lf 385055)) (node (lf 12416606375) (lf 8191291192222633558024) (lf 12416606375) (lf 12416606375)) (lf 69825364451407) (lf 3375405)) (node (node (lf 10256777031044749778950) (lf 17046683748) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1581121) (lf 7453340366678639755276) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 3309935)) (node (node (lf 6375596059) (lf 981886980059775034) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 828755800259641370) (lf 1663051) (lf 1663051)) (lf 811059) (lf 13690830859))) (node (node (node (lf 73735) (lf 1117012562409111563) (lf 73735) (lf 73735)) (node (lf 8707709974640019669132) (lf 909820591472197674) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 712789) (lf 8560289146082511536176) (lf 712789) (lf 712789)) (lf 3211529)) (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (node (lf 1107989974287171734) (lf 8559955859918876213260) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 6510338129) (lf 3440955)) (node (node (lf 101715094446217) (lf 1144008871808499756) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 8781695091172493295628) (lf 4765294659) (lf 4765294659)) (lf 16040960171) (lf 3391869)) (node (node (lf 87046201075363972785569808) (lf 112156897624140) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12249124497688531386380) (lf 7674701303260138422298) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 958517) (lf 17046757502))) (node (node (node (lf 106507) (lf 9150359763266782461976) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1103512764549021776) (lf 16040468655) (lf 16040468655)) (node (lf 794649) (lf 1071984267011932264) (lf 794649) (lf 794649)) (lf 3227925)) (node (node (lf 11879456905) (lf 136351925076026) (lf 11879456905) (lf 11879456905)) (node (lf 855787295844221098) (lf 8781343810401557757964) (lf 855787295844221098) (lf 855787295844221098)) (lf 15504007363) (lf 3260743)) (node (node (lf 120409073885339) (lf 112155823800372) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 6272586621870053474326) (lf 55531042086981) (lf 55531042086981)) (lf 7315693613) (lf 10200743947)) (node (node (lf 10773132750418740527108) (lf 1117015860944044116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8707854109071898132620) (lf 111063023042592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693419988264583272) (lf 5637570571))))))
set_option maxRecDepth 524288 in
private def p20567 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c38947338e8e1cca39bc76d0e6d1bb637687408e531ca439f47278e7a1c9a352c73d0d4900563ad80148d4f1d6c35346138ed2184a3b2c7670c251d7e3af86128ec71d9430946538ec6184a00ac65300290766077805f03b136260318d889a3704340308d1a9b4f03e40248d189b2310746c84d458bbe35126b0c60d1ac118c6305863099d3022c6744ce78bc2339a304c5e10c1133162f08cc4995b01b46564cb5820232d21e9c08d07a502b604380ac842f01ac10b422d811608b2651c08b194501ee033807a8157021c05540a9810e02a2057c087015d050e03481428c07178430146078bc2181a302c5e10c0932660448c98830f02240c34185811206120c5c08903150e460368390872701b41c94ccd86da33326d2c04d1979368e0808d289ae7191c31341d983b201c23a4c50100691b163a386c4834f03c43a441a5834e18940d2429384d203cc1a08292993f193c1878c9e9ac706f40318d62872b01b41ca4d0d9a561bae39486ea86b709cc03181bd1ae60d6c68646af84e606f41768d0d063e0d6e357874b0dcd0d561ad861906a936860e086b28e171bb43854075809601d26cfc07f01d608dc0218092827704240a3813a9b3b097c07d82a09b370b8c15046b78196033c26d46778d6e087a062c67701893666081841d01c5365e0818d95883e038a03ac15b00e91b3e02f80c500be1b3a6c9c0831a7135de0838d769b2301ac29183929b1f0f5421f4d8d9aa607726c5c363078d36261368d0c9b0f040c6c246fb8df61c1e3ad87069b0b022c13c80e2898718ac2614d1f818a347c09e4d8380d609ec0714d81819e038414e4d7f8072025a68ecd1d018935f606782a09af7198435c467b8cf603126bcc0cb01ba0a72374c0c50cee1cf4374831a9aef116c69c4d55829a3552338c6710189082e10582109aeb017c01e80709ae70bb418d4d71829a03bc13386b29a2706c406580dd0c560c7419f82a08d67017c69587290d66083c00880051a2534ae02f86650d1234aa68ecd1d042535be39e86e88d771ca435d4d6d83d60972381c6ed0e0535ae02982471ad307ac10146738ce603126b3c0fb0531076669f81d89acb19843354d63821a04ea6b0c449096e122a6afc1c91abb09f419e4d5181ba354210dc083043535262ec8d489ab704440d74d5986320d0a6abc76f0dbb1d8436e4d5580be03bc0da81d90276354e34286a29aa3032c150438d80da10741b2838c9a9f015c09a466f8d761ca43374d3584f60a82127c08701f6093c69a4d4d8bfe352e309874f0ec21d7a693c0cb01ae349a6a4c5e50bfd1c763b0871c8ea31d4c3a846798cf203126a3c5df054e0ada318c5ed097618c26a2c2a7056934162a18ca08ed71db43b58d049a8710840714d17843a1ade0628d170d6d35063a586ae9a7f1a8c330c74b0cc11d2603187489a7b018409d4d3b829a076269cc061018a347c0a046db8eda1b6a652c5df056a340c2ff4749807601c2334c75b0cd1170e2e18613194a1d2269bc65b0c6134d602980a89a671d6c35b4d1d9a3a1aba697c0631a5d34c60d98193018a025433887590ccd19d633a80c48dfb1d2c37e4d2f83ca0842696c36308b60e2a695c071000604ea694c04d1975349e02580749a4b023420d80e29a47347c0624d218d9e0312342c74b0d09347e3428d1d8e9619d2367c67719aa04ea32ac6550d9d1a063ac86808e8b01c406287450cb9346e0dd813a8d571d643554d1980ce01d2346c75b0d19345e3ad86729a2b1a7c0ed418981120622343c6870e7a1ac2689c13b00e2344634087590cb919f6350875b0cf9343e32a86b284171acc06286550cf10816102801d04150636044818c9a1b0794107418d822a0632365c293018a1b2c3a2c7590ce101e603380788cb319643a24d0b80da0d941c84d09809e32ca683c62f0cb71dac32d875d8eba184a64ec089031907d62f28c9c83e707cc0fa85d699db0c442598cec9a0b17943694d038e9e1b463b086d09a030a341a14cf98c26139c67c875e99ff17d42f0864d05ca181267ec1ed006933ee0eb834499f31d8439546d38c1618c232bc6d3068a195c3784cf7856e07be30981ef0da51c6e38d876d0d2533d62f8863c99e71c8439686e299e31db438d4cef8ea61b4a676c09d035533ae188862699d30a0c116444589560f341fc443b8876033c2224ce78c8a180a65bc36d196d33962a0854913d91826325860899c7336c56083a515753386185830499bf032c06784d299bb0c3c3134cdb876e0e7c55e4cd980da0e3266bc6ff19ab1cf43434cd381aa036c01a4cd18bb61434667c6130e6207be3a9876283db07b40f785d6999b01b4211838c999717c42684cc9885a038a663c4af07fd33162f986069987161c3134cc18bc217c43024cbf883e110a65ec06701fe01da65dc06700ed32e613f8598996f023421183d2995f13ac274862689ab02341b38cae871f01b41b2838e89a3135406f84d0996b10742214cb380ce040403b4cb180ce10741c74caf87ca106c1e94cad883a0e32655c61306861d7c3b086ee995312cc1898626994f12cc3134ca58eda1d72651c1f1045932862ec85ff0a0e1d3c397c7610e5d08e611c86130d8a1d1c3b24c9f8b0e12bc3134113822604740d44c9d8bfe18bc3a68c9b8eda1daa64cc11d030d122630684b7089212221eec57907b9) (ReplayFast.packedGroup 6 0x38ee1848e3a9d4b01ac10b802b01c53a8e38d81989d4317dc31d4cdd8c9e337215cc5bf05713a162fc832d1d093a7e1e684009d3b1d8c38983e287bb1d9c1ee4e9b8626161c053825c9b8f02340458dc69d13177c744464d8c9a180a74cc65319de0ad2623cc47167608cc62a4e97862a18f22e1c4f90bb6170a748c08d010e00b400c85831d213a5625983fe9d2716243174b6796d62d9c0c98ad09d230e142004e8f810e022c73d82569d1b141c36ac7330da93a2e1888e7087130e243094e8983de3512743c087005200640448135034900e601c80709d0b192431f4e838ec619642d24e81861e021c00c808b005639fe103825e9cfb1d8c39985049cf7006401582069cf31d8c32c85a8907315e42bb88389cef183c3874e758af21d92739c2a719ed39c60438089096206aa737c0d3018e0a72736c72f0e1e16dc2834e6b850207c410b4e699a2234f2733c27b1cc539960fb81f90bad398e0f482169cc3032c22046fb881e0d8c1c586fb078d397e20983630a2e0e2a72ec10d1a3d396e04284110ce1396613981c50ce92afe27084e5157d395e0a8813e9cab072417d81849ca717ac31743ed895e0fb43134e5188560e4a727c41d087d393613c824103d608b2725c57702711dae3b5874c9c93111c2454e47852232aa722c5a70cb21d52721c151158536660238d989c83022c14180e29c7f04240868ac49c7b046c64e4d1f80c2347a6bdcd7b043513fe27f85fb0bad078e13281e304620872716c0e1019e085c00e8cba9a47108c71642a3836a348c09f429b8546033414d4e3b86420aac17f4e398966029c0d74e3791e638d62a488f086bb0d746e684f4827313e428341338272006c0994e33844e2bca718c5dd0ec538be07e84409c5b0db41ca43898d3a066a1c0c381003e0e22715c0fd01590fbe02a83ef06ce0e0a714c7190ec9389e1bf83e0892312f42484e2586320bca711c07f0106384a710c5791c011b7e36f8cef1a8d387e1138ce09c1f12ac7074e1d8972123217ac5c105e9386e141833c9c3310cc70bc57907bd385618586269c270a4411d4e118256066a276c42f09d9383e1e684a09c1b1b6c3494e0b844e15b2704c721091d381e3ae82a70db60bd2702c22705fd1c7e389871e9c070a9c17a4e01810a01fc21983de9bff020403f81d5033137f6223848e8e03018c38086fd1a1e19d400682108407006c1014ced896633b418880e3010e06aa6fdc4ab094d37e602a80aa9bef015c103474b80c2116c3a58cd7028137d634086668127065c0494df384d20d0418d4df189fa15aa374c26906821ba26f7c4b1035d37b61d383b318b137ae5aa8517168d37a60e381150309379e2c384009bcb126c64c44f389e6185c2774de3812637040ed4de181fe377e0278cba831306140c4811d09413776081829c8e93140c3a4452b883e1362292c5250a56175a337c1930cdd0dc61b8836f0bad19de041826f05da19da6edc27d069a375a69bc41d0729094e1298d369bb3115c09e4d7183c235c46ba4dd782060a826eac3510c4d374e2c185709b9f0cf41868dce9ba309fc14e4dcf85560c12192c32501c5373613e81d11b2d372e0e88cc88d53078c10e86a9040137262cc8dc789fa15c26e2c58504bd370e0ed80951b8319a43504db7885a36da6dfc429072933261458cc89b7b10a41c9466b8cfe19aa69fcd3f03b536ee1b28db9885233626dbc6391b5119be11a866e99b719fc3428cda9b6b0a9c1774db387b602525a9cb470a2a2d4a6d8c033040d36be27281da9b5b0d9466c4d5389c2115c0ed8d53027936ae22d81409a2b19c468a4da9851616626ccc451025d362e01282029aff10ac1c74d718cba1aac1074d3787ee02b212dc58504b1095e12d862304ad34c62bb870e9a5b160c3134d27867e355268ec0fd07ea02b268dc3650709338e2c2825c8cdf010c0f180930cde087266dc12f08be04f21b5c6130dee0d121b4c36b06d2175a660c0711a22346a35cc64519811aa635486b88cb7196c316476d809634623b4cd2702851d9e38a87648ec3043c0a142df829a346a16cc2d90b9e0b7a105c06304151d7e0318d1c8eb7182c69b475981d234c2357c0630d5d1d4e0428d8a89871064261474b882234b20fac60b03e91d1e29f8ce2827706d409d407780da01da3a0c06d1b311cfe0da8d708e7b01fc6bf47398772336a038c05f00e112463068490891b183424645098bb61422285c5db0a15083e031820e812f01fc04b421d810608720b8c08102e105ce0408172812701fc04943c3810a0f0a1c5c0650715084603182108427018c109414180c2050209ec061027904fe030813e878302141e043c5810a0f1204ac07f01290f7621983dc8573177c15c42b78bbe0ada15dc5df0575114e2ee8452856b177c15a421f8106087a1e3c085078d17fe2ec85fe8c5b182c31642ef8c1e0bba247c60d091d122e306848a85eb183c17a42f38c1e0bca178c60f05e118be305862e8a1b176c28645058bb61412283c5db0a0d01d603480748e631d4c39c472d8ea61cc2387c7610ebd1c163b0870e8d831d8436046958ec21a52354c74b0d5119fe3a5867e8ce31d6433846f98eb21c1237bc6f90ded1b9637c86e48db31be436c46c98df21b2234ec6f90d391c8639687208e331cb438c47158e5a1c5234dc72d0d351cee3a3873a8e27)) (q (ReplayFast.packedGroup 6 0x2f940da80a9030a08bc1758095049e091460c8c491aea07841368d7a812b01a40368ba300d630d404a86b281b70ee43c4409580da008c133827304da315c72a8c3c80bb036c06c80d7019201b4034805d036a06cc0db81b9172e2e045ce8ba5012a059c1a482f7067a131c221409580ba06d4034806d03722e9451f8789004e054c03381211d8632bc274824902c61f1c0d7877880bb036c06484430f12009c14c86a3012a01743308153007601b4035806904aa2e4c0848cda84ab01740a980670242036c0648069034e058c3bc843f01b203240368e3907ea0a746f640958f12009c0a9812100d2019c04a8def0492058c3bc40958f12009c0a980ef00761a8c33086a10cd2036c064825507ee363c04a4519802e362a1fbc6250c3e188c03680d900d62ccc58881a70a322ca212ac15301b2035c064806d00d6008c0c7819715f22c440c281a706120c2c12a429989ba1e24013815301de036406b80c900da008c0ed81dd031e065c19f805d15f20614124830b05ee2cf41a0825585322ca2124c06d004e1e2402e819702a60484124876b07662d12124c06900da2ba45168067195e1e345a5405d831e054c036806702420324034801701560fd41f583f700ba0ecc53a8b9f195e1e34642405d8192063c00b80a90322054c077803b01ae01b4035806900ba008c1248255061606145f18bb117862f845dc8b8106c235d40848a8d0cbd1e260138789107d214e0cb8852951b020c0f2801490a703a404a483f907e01b40338451160a2ad233fc67f0d1d1f660cb8dc28f13009c033806d00d22a5c54f81470242058c3c4466b808203a433547c781b603241fb843e8f1f0e84769451986a6375a277c14d1a7e01c21f8c237012d0e0e764835386a63752174c58b0a31059e06b8023193a0c340c341378db20aea013c167004e005c17484af09620e0c0118017026e01b403383f1151e0ecc5bd43f1874e0e6454642e980d2019c17481630f1d0ba60b382e901b603245d5843c85d30fc425a84f305d21f640368069192e0ee45d18457107d0ba625a84f3192e115441f416787e2059c3e38abf096a019c1cf845509de0ba44294abf80da019c25a806915762a5c26f845709de214a3e3c06d00d20e9c1dc87c71745059e76a83a71daa01b4035816707662a965828c3282cf0fc40b38ed501b60324036806900ba00945528b65172a0ecc0788267173e37dc21f8b8d170e0f9401e815903722e840388e5b0cb92a960b38ed500da2a945828dec954b3b540a882671daa03c41f881c30d652a862ff8d03056d2a4e07882670ce2347c32e800300e11f7e1d283b115691f1e22b87c68f1b115c0b1878c85d31384550416787e201b4034806705d22a4c036806900ce0e9c5cb845702a2059c3c642e987e20ba41a98ec88f9b0ecc1de8c8685d312d42788ec91d86019c3ef878f073e0ba42ac87cc8fbf3b0c03687d91dae1564174878e8fb312d4036806900ce2a7c55f8a9708ae214a3e6c3a5074e2b021f8ced5074e0fc23cbc2bb0f2b1b5428644eb83c2083a1f8c7cd1daa13ac03683f107660ee47718c828f2709b469743f18f9a3b5427580db01b201b4034806707e2059c762878d08d61e5430285f30be216643c987970b1631ca3b5c0db01923b721f8ced507661f341f884e909d6036c06c80c900da10fc5828c0714ea1dac6f68dd706a2330c14e476b80da01a45cf806b0e7e30ca1f8c4eb00da0ecc1dc8c85191a0fc427844eb81b201b4327876b074e1f642758c5c8fb301b476483b918b51dae1d3806d00d61dac61b84eb15491dae1338ee701e20ef40a88da10c96191c3ef876b0fb13b9e0368069174a0ee42758ba28ed71dac6a44ee389ea009c00b84af07053b56036806900ce3b8c549caab15262a740b38ed49dcb2af41cc8ab89dc72c14036806900ce3b8c54b8a9f156a053c1d88abd0ab20b9c3be4ee380d2019c1cc8a951dc311643e34edf829e06d40ee43f1804e005c1f883829dbb0fcc21f4edb82fe0aac1804ed98b6a0ada552c06d00d62a9461a4ed787720ef4647478988be1e2276ac14f08b21e3237ec6ff0dfa335433a800b02793b4e1cd8ab69757008c00b84b3026d1d6604087588a7709cc35945378a76172c29b4b05804e005c1c2466b832e19aa57ccaf9175606545824af9832e064457c4ed18d0234f25b6c06d00d22e1c0a48b6c9d9f0f342b54ecd84e60a8a765c587014e100a72ec1bb1cb9339e36882b48cd70254335812e8caf195c6a3464d8be2339a172c5f505ca1932552c06d00d6019c1cf83b91549325e238845f10a51f363e687c18f8211743e34c938daa0ad23c7c78f08da11fc429478f8f1e11943c64c5d9bae3172648c14f15252dae0a38a9296c72dac0a6815316c52dae5b58149170930ee1088687028130e66488c39186e144461d4c91992e32442898c92992f145428b8c968c5b162c3164e39862638e2764c0d901920a82763c4ad0c4d3b16036806900ce2e5c555814d17f93b0e06d80c9088539fe30f8e7e9be706dc6f94ec1895a06ba75fc1e11d7b09d41084ebb99a60e5275cc42b07293ade2918e629d6b17e431e449b89363272759c0a9015a329e1868ca69d63121c0b94eaf837604340a04ead80c2070c33c437586ea175a755c0c9018e0d9c02c80349d5303e465d4ea7862606ac6f781111939) (q (ReplayFast.packedGroup 6 0x119c4c54c37893e175a61ac5f10c75150e2f3854286eb0dcc1ba4137826e184a504c46108e62822619c5c90c4d306618482ab06420c02603c053015522ee23388ba932b11844ca49e188ba27822a1c5430bfd16e636b86d90e32184c2dc845297cb0cdc2fc863e951f2a3c2294be3855613fa574cae90c7d230623088c097c30aac19a82fe97730bfc0e481869763333c2834bab8836110a5d2c645153d2e8e1418ba183920cf25cfc16b1c052e76018801f02692e5e0178c9c972b178432586269727119c4f94b8d8c8e3a82582c60f0bbe39ca39ac4530e321cd23b8c5450c5a2c143b84b8785b62e060e38115030d19061938640954b182c5524b7b8e1e194c3a78cef1db217fa0cec1d503392db671484528c5b17ac3164b658be614ca3a3ccef05751ce63a387389693007c10346418c9219025a2ccd90a792c163a88d4895f317642ee898e957f162c7294aa58e1e1d3c6a442a380c20a8a320c5670c812a7e2f8863e952b355c3174a8f8b820ada52fc60f1c0d0e262ee812b0711266e239845d133529262588ea6948b016c1c34a3f81d2378a517c1b91aa519de0de8676849f03a41274a198c3639fa174c5eb05d121ae0318e588e97070c3a5477d885e1df23b5c0870ed511a62c2846887e3010c1f8478f87521e3a3e6c3a70f9906fe0df8eb090a712ac74f40ed81da36ca049c1031c9d01060208092892311242484847881e1d4a261c1c5098507d62ec81f4891b12b424644e9839613a241fc04110a51d9e2598eca8e7b12bc74847178a82392a129c0fd04a504ee030813a80ef03fc03b471181ce1cf235fc649107d126e0e5849a8bc7072c6f245758c8a33d22aec281194513b62de848e891b05fc25243df8102020c701423b885a0a1407140af8f6e28642ba808500fe020c2c2855d0c1a02bc3f7885d108a07f41bf823d0e220f82057c7b7047615742f1860f0c1616142468a1907aa188c30a808500fe020c24e86bf14be28bc1ef80af09da03ec17d83588e231b2438b46bf943215d40bf871109da3804423455d8f6e177c2ba876707bf15d430a86210f6e286403f80851c02211c1ef842f09e9123650c85df0aea021403f855d0b0a123430987630d921c4c71183e114922a52246c5751432157424685850d7e211c042807f0c16183454783e1147e21ac1bf884e947f131c5228a3e951f1c5c38986c9157e388c54746bf9c021c5c34e86c91bfe388c3cd448d8b0a157450c85df0aea021403f848d1c462a5435f87630e260f84524c37f0fd51afe2ba860d0c1e178c3f7817f1549123625a8a190bbe15d4040808500fe1afc36386c90d8a33c438a86131652123470083e10c16211c2f1871110ba29161bf88448e23131c0bf881c8bc70204042808314921584522455d896a28642ef8575010202142c28af90d7e1b1c3628cf10e2a12347008825108e131c416860b0ec508ee3db8a9f047513b638b87130d922c1211dca190c4218542ba808500fe08ec2ae84ed07bd15762c285df0c2a15d404280830e221c5c38987510d922be43b18abf1c46178c31d855d0abe297a57cc07f01061f9c414ca97105108ee2c28a1907aa18542ba807f0106211c2198e010e221c5c38987510d922afc57c823b0c752cce305860d10c12be62af808500fe020c2ae8595189638bc58f423b8bc608ec11e829103fa20a254fc7b7143215d454f88471c021c5c38986c915f12afe2ef87630c162afa582c58516092ca62ef860f0ec52c162ef85750ec6183c5524af98bbe188c30a85750ec6182c3078585154a2afc19386410c7e157c574c5cf05fd2afe03f80830fee2a5c4354aa580fe020c40c8a970fc92a7e310861509e12a5e0fe823c952b16143f94847943215d4042807f010616143f8886303fa08f4363871507c20dfc4234a8f898e1fba2f1c5e30bee17c43e987f50a8a17fa546c7510bfd28fe51f8862943328642c18836947f131c42e4a19947e161450c4a3f8aea020c03f81fd047a286e3618cef0d92177c15a85bb0c2528662c187e8907f0cb475a47d9805e006c10347c7829a14ea149c23105251f0621681d10c72135a3c6c6470c7d1de62f785e90bda286a2a5c54b0ef115362a585470a9a28623bec3a301511d1e3be87468f1303fc15047398efa1ce4560477d874e3b5a3bcc54d1279126e08e849a8ed7019c07c8cc88d470124754451983c209cc107450d8a3e3ae2277c11d093e3272274c425093a135a237c5830a020f2c2b54469844e09621fbc311076b19241ab434984f6085a17bc46308d211bc4ff429980f601e4067801f19b1069e2be850480d3145c75e4017802e069c1d3806900ce0e645828a9484ab12cc0d7424f80821f62126c5770a19092666b838a834f3b8400b416787ca10fa06dc1c308b604f206bc291068d02a605483af076a323a054cc830776321a04ac24d0a31009e1da8a74802f009c3c4801702422db4033806902c61df202ec5770c25005e3c4806d00d2017400b8095015206d45d183af160a2e7a054c789004e03bc01d806d00d202a45d187c109dd02a63c4802702a603bc036806b075e10d40ed86a30cc202a40d38aa4815301b45828c58812b1e241dc801700ba1e24013806d00d22e8c0848d271d91005e02e8789004e054c07780d7019201b403580690046005c0c781970322036c61a8ba31692) (ReplayFast.packedGroup 6 0x369412e4c938aee324a29ec57f0a793cde53b8f3580b6346a799c1e104ce084241fc669107d3cc632e80709bf30fd46fc4f2f8aee13e473e4f2d919a04ac4ff4f2b809e346a456c8bf025222b2794c54114093c9e2be8e9c912b03ec0d7488f88a2246223fc47f111e225233ec2fd0bc619f274bc3430b123a5a29ec1fd19250b3e2eb82cf0a793c961118ce09e47163c35f4ee38c1a194a61bc58f15d112361e6848c9753072c7714025806600ac012801d061a378a097c109036a04ba27dc4a90962061a056c04901590de661b8304832b3c8c0ca8ba8840308dc00980070d5a19a435380eb040215dc27d83791cf93c8e0cb8ba89e4310741c94f1f8c920cbc31f4f1d995a3c6e00f8cba9e332b5478bc39915ad2ea6581819115e906560ca8ba89b8324f466d88f283bf03a40cb883f1b82077a648c15919213c5610b82cb03e5399618881aa845b3994116418983920bec0c44f1383e2148410b4f11890a061a787ce6519d13c362fe85589e17032c06f843e9e13020c0408af29b1b06d47848d8d1a793c260a38ad09e0f01341034f05862616147614daf81ea36ba69ac0ff1a693b5e08a8ed6826b012c09a4f03801e004c1054dfb84fe35f465c458d88321632673c3cd1bf5324e67385b11925339e67385fe9e030f44250435585c60d52552c5d915491b2e07b840b0d953bfe02d8ed29c5f0fac7174ca78b06329a6fac19f030d1ed6045808704ae1ed2304c60908853656080806703a236520b8c10b036605c20fcc22d03f215aa6d5c1c31b5504ee41f8df502750c5e18b83429dfb13f47054efb88121bf21eec57907b93be618683009def05b46b046418c821282178c2a705e13bd61ce8c889c0b0c2c7024ecd9c16089c6674e0b8b0a382a75ec52f15252be60a38af89d33029c75e476b895a3a62234c1d10ed50fc6185846881d703ac1f848538b06214a020c0e900812a7e3228a9e9d5312b47544e598bea192c72c4d1384ee344a690c0631d991bf60308d208dd306dc37443fd80c21bf21fdc3fd0c420fea57cc1b515f10016358866300e200141084c5d8bb63172736c5db1cd90a5614b829501c52a7e2f8863b05162a7a6e7c44902da122a198c12b1a8d0cbe198832f01c51a36027807881a317342e7811e80430c34044808b01a2034c6e78020815b03e4056465f8d1a197a3bcc5e50ef114b629685d69de70c446f74ef183a20cf26c5ce1b039206aa5b5c03502f6362a5b1ccbb02c52a2e5b18a9d16d62a2a777c2a71dc13bb610c8db49dd7022404583049dd318640d74b97972e08b2769c08d1da53b9e26b84e91dc707441804ee186320bc276ec52b09493aa60be8ea89db309e413f856c9daf071c0a140ed808a03b276ac1c91939080e01782029da70d9c01a4c0b89be302a57cc10902790dce1b983d29423177c57c47798ef22842765c287042d3b260cf81689cbb116c72e4d5786320d12156c5fb055a175a68ec2dd0232175a640c0cd01960cf254ac3a107762aaa156c2ad1529317e02a8d1c952b0abc01a4a938512085a52fc0631525224e18c86d31aae0bca448cc5f19020d04606488d814e3a52361c319152a0bca25ec5df14bd0bbe18c82ee88ff1b0c44884bd111911c6238847e911f224c25b888e9d8b016409a4ec389622e5275ec4b31bcd3ac625684a08cef079433b4abf86322afa524c0e30136292270bc4311c2d3aa622684a2864b089c71d432386460c92753c5850962337274fc31301360a5c12e4cc984fe18f2442c1fd1991120e23b8483110921ee235848310f51e563ca82b498ff31fc62a85a118f13a660bf84a6942317ac508496f92de07f44d24149829235c2703ce070eb931ce2238c72886f10e421b80e29c97176c7254c939926141a748c2e306ad3a360bf8c189cff1b0437748e383fa238a73cc16b035139ce0aa82ba91171c3c37780d68d8712e425d888a847b07f4361823c9cb30b9c3024e53884a134a725c1fd1d3139161b883949c5317dc31e4e23852239e2703ccf10915380e22f8479111911fe232847f1109256614889589c030b0c17f4db39b66129a6f6c2910b4d241e46d8291120d26864c7899b1341379606784d89bab1d5439d851a93bb11844ee4021811200846c5447d941611c423e8dd49bc70acc17f42f7941611c423e888905ee27da505cde308ee282a6f1c9f108d627fa505c45f1415375623289f69b8710942138ae89b67109426c4da1861a06a26c5c3010606022c1594d7b8112022c18142b385620acc01a4cf78bbe33da6a9c0fd088519f617f81db8aca175a097c12f0cfa076a69fc649064e18fa697ce451a91349e2c585450b4914e629c85350e8f10ac66c46c38e8e1b0a682c2ab066e0c02668c2ab066e0bfa61ac1fd19a12ba63228c348c830c24320864915d1339e650874f0b7e339a649c5b51925340e3908d018afa1d9234bc5df0d2e1a7467786130b760ada67ac1fd11b50ae667782b899b707f44704cd7897a12e45054c83876e0ec41d28c82999f174c17f4537999a14da664ce8d0575330e155833305fd328e2f082ab192f17d42eb4c8d8bbe1c3a642c2ab060d31ce22489f698bb15fc3874c5b8bba1c3a62cc6d90b6a0ad2506c4611419315e2e285c70a652ba61938ae88e6f1cdc3a64c4b89f2179c6824c49862a34025c9cb9313f91b5636a82ba987b)))) (q (q (ReplayFast.packedGroup 6 0x2b7c0028ad30392074432a8ac7158a2b74077808101b62b5c0788ad11bb60e345678ad504ce00fc3a240f188321044570821515b1036e0028ad303922b140408ac701de074456e81cd158638fc32a810d159606c406e841508b6036c52f8e5d19aa2b3c1368663159a35d41208ac8800b0ef456f810d159606c406e827301e22b0c0e381cf158a2b74563808101de34340028acf03ba14ec34f813e8a77043456580630362396c3388ad9083210545708ad7042b0db428641dd867e375a002cd0d01e22b0c56380ef039e2b740d88341000a04fe27081dc800b34340788ac3158e03bc0e38ac50102073c56e810d159609cc03181b10d3e1a943388005082a143c10a8ad681e334340868acb036203c46b1813f158a072c22b8adc81e31a24687810d159606c406e853b0a3236240788ac9159a2b3c120c2411bb919960778ac68cab073472142498f8e2b1a10ac4111a462b6209ec0f3158d04367b0810d15862b1c09e814f042904f656f813d0caa2b8210ac13d15c22b0c10a824915ad085606f80dd042a09be2918216821b2b0c0d880dd1506343456380ef021a395c66a866300e20ef41d3803d15be2b5c75b8ac8827b04f413743079586053c563413d8196007409e83071a3104f65638a831586053409e410d95060374686845708b22b7456b81cb021a2b145638adf01de3adc7cb430781be28a40b282bf05960c1c10a837104de3e245708adf0cab365461d430782ca05145618ac715ae11641838add09c23dac2798924860f2b5c15f82c3060e07c4137824915c10c1e0e58ac515a62b3418382ed11f1092620b80cb1bbe2b5456380dd072e2b6c03d824915a61a040798ad1159e0b8c6eb410d839e0744561810d158d09be06e82170a422b7c75e83a515ad04f654181b103d22b2401e826f15a607340e481d1158e2b0c71f8add01de115c0388d11027909be56381f1159a09bc18a8a8303d2020c564803d00be06c407780710e8a199432a8293159e1c9c37e8add15be073c0868ac28e4f10547a78ad68dff1c9c37f4d0d82b22b1a37ec0cb01ba14846e882a11cd60c3c6e24681836209dc20b82a308b62b740e58ac51c7e020437e42a387fa0a8c041800f801e2b341c5850f1cd5043654180ef03620434564803d198201c4562865d03961a0456e84571ea104360868ae1150639341d48ad6821b30ec54180ef021a2b140e58ad315ba03bc0d88d2b0dd6344a18ec0ef0682343418e4e4d81ba14bc73146cf84820a72086ce4d15061b3c56b841702191b3e7268a83021a104c56c836d01be3362086c10d010206c43674e4d950602d4138827704d62b345698acf039a07245638ac3158a05347268f97959200f46604e4d866a39327cac52f1d713e1e7af8ad29b3709a413b8d9a9e3709941388d9b959e2b8408184211b05365607f827b15a2366c07f807a86bf0d841e14249850e040456381b51f0e342465d8d9515aa007456e835f042e116c2878249027d32c678d8cb08b3b167456d4c3b8b3e2b3a008c1c100c2003433a8d391a820042006c00b001a30ea757c26304f62b2c0f282110d0e3aba7c9c1b51f250b461688ac29f272b0c0db82d185a22b4a7c8c59d15bd3e3e56c8d2315ad3e361628ad09f17074431c85671e92136a008c01104213e262918e2d07293e1e00c80c719753e1603380ff01c53e0e566824105353e061758f7f831e06127bec08304de19d26c3c26704da2b3c6c38acc9eeb3df47ba8ada9efb10242038ad71ef7333456c4f7987722b6a7bbc90b08d624127baca2917ee2a0c0b482cd05820e9c56b837119593dce1b68cac9ee32b441648aca9edf01ac5148d7500e22b2401b81e9007e00d41b48ad49ec73d8c5684f1384c60994133826b159a2b2c7898ae09edb16845674215806608541ca4f6b8732342456a4f698b422b827b3c5a115b53d962d18ace9ec70b245614f6185922b427afc2c315a13d766668ad69e630d846ef8ad48027018c33d820b0e16004c1e3421384261d7c35580011e613d6e2cf8ade9eb3168c56d4f579586390c3594f5595a205747a9c3a7150534ee03d8bf782ba2b423a0c6030b3a167c56d8acf04fa1d025c5c51706be105c1c54b898626026c0d74b8589c62fda5b3c57f0afa255a4fec47b090227f20cac19516cd2d865c484df1715054654e81511709055e0a8815702b22d824e4c0ef1a752126185884892fb272445b812b12f93d460a6813e9e9f10ac75e852f00660e527a6c91d127a11844934ce19cd6399c12f485780aa346a424cce103920bfa421c57d0e1d1f2e1d1839715711f163e2846108e6215a3e2c84308ce2122301c6030f8a11843e54eeb825633da723c44f194532a61848eea8fbb161c654478199e6123a2e7c5cf0ba614ca326c57b1c8d02a629f83a90151180e3ee85f50a7e1e0432686028f030b9c3c087cb08c61f12326c53f0c9a0354069808d011618546e4cdc90add3d2e0458089055633827a4c4d90952129a7a3c08b01123d1618483029e870c2c122827d060a07240714f41844e0c2c1f88f3f84be03ec0554da9944e3cfc53e4d65884e36a2388cd650e2126264c4898e9e6f0e8c1d78f3714f53cfe1d18a7a93130dfc4c44db180b636c41c24cf599ea24da79ec9190bc211dc4954f3b8b7e0ad279cc5e10ab107ae026820703d6081430f861b0d46) (ReplayFast.packedGroup 6 0x8560d98ad7082e0314565851700262b0c0dd8081016a1d7c0dfc1b315ae004c5618107004600a400280e501ba038c56d841f08362b743a58ad8818b00bc06281bf027a0d2456741bf82d606f40d98ad700262b0c0118029000a101420b841508122b8456e8adb0512365c07182af0202047c541844d020a1ada062c0c501ba04f456d8acf043a199454140c5818a2b7c29081b315ae2b84068c41701a106f60d98ad701a3004c56180810376041c05a84591a7103160b581b315ae004c0118029000a14fc0688289018a101420481bf01c5031600981b302d614fc06882890a522b0c0dd808115ae018405a8107004600a400280c519aa36ac56e842d01c60e840df40d181a2173c29985d1023d06ce0098ac3016a041c0d984050852108c20e8add15b22b6c0e1808501ba115c69c41b38062336208cc1b5158d045e343879280d31a3c6a081e5041d004e009806915c20a245658117050a36245664117802601a4570828915960454562828b15a60a1456682ed03ca02d431b40698026045c567827904f62b3456581190d5a01a4287879280d304643568013022e2b3c13d8acb04f22b340f281b300d22b5a0d9c01301c200c41ca4119822a2b140098117159e09f45698279159a0bb413d8acb03ca02d429841179ee200c408b840d082e085456d4117827a045c08a8ac5010202d400980e10062336456b85170ebd045e08a8ac503662b1a009c0131f1a2b4a009cf611596018c08a8ac5010202d40de84c30a52004c202842b085a109c33d8ad715ba2b6438584870ea5004e2618529022a2b140de8f611596020408c8117016a001451483630a1e149456b8655159a14b42b38add15b2105424380128cab02d40f282ed0f2618de35685319a66087a296c5650ace163c2eb8f490ced0d8e2618529022a2b147b08acb0232045c018852d06c6195456c43638062130c2988eb915ae14a408a8ac5010202d40de8f611596018c08b81190a5a19ec385836300c6001451483c7090a19dc2eb85650c6d19de31a84da8a63130c2948115158a020405a81bd1ec22b2c0318031022e0464296867b0e162b7433b8ad9090e0f1c1b185308cef2b1432ac0630ace18de33b8acc8a5b14b456e84150a633ae456b452d94523ae456b852d081e2b62296c5990ac618d42eb4529804600a400280e501ba038c2108ada898704545628f611596008c014800515c214a407280dd01c62b6c20e841f08362b5c56e8ad9090e115472f86ff098514a65708529022a2b1404080b5037a3d8456580630a5a19e439480310a622b7431b851707222b5a31bc62b016a1632298c52d006236fc56b8f611596145c08a8ac5010202d40de875e8a5b105c2098f8e8a5317ec08c8117145213f42eb45278a5214c42eb41bf95b604041d48a82816b149c570852d15ae02d40838029000a28a415786550a1e14842c78591037e2b7c08c844d1586136c56e874b15b2159c56683a10c6e2b6a32ac0b504c600bc10b452784ee149c569452d816a3e1c05a803104ee3e5457045279ebe02d20dfc5270a5902d6565826d159a09cc569865505f602d413a8ae1000a06fc56e86391f16113426d41bf959609b4566827515c2159c56c827315a6195417d8ac505d6030c0838031090e06fc348870b078e0d8c3a38ad68cab2b2c1338acf000a00a413180b51f0a2a0c1398ad30046038c3938adb04da2b3413a8ae1006200bc67482971c36163c75c8654816b008c565872715b609b45668267159e09cc569827515c202d41318107000a28a42168add0e8a1f1c19e82af158e0cfc1a6856509c6347416a8d8d15851f1e13a8ae1084e2b642158ad706c610b456e826d159a09cc56980c3020e0bac17d8ac5090e06fc348870b078d1d1613a859515c11c9e13a8ae1000a10846c346379e3609b456541db8c6e076a37ec1c5058a2b4a18ec03307210b460e181c505a1076613f80e3054210b474241058c522b1c0da80c7159e0014037814d020a2b441618ad31b360c72001c14d036a041c0018e3f1efe0762340c1c10cc2018406e8f7d159a1974005867104e609a45658acf1b2a2a0c735852f0cab0e8c56b436994520ebc56a836907460eec56b8adf0a460e4229dc1c100c203740008003007a34f456486851cce0e8c56b852f15c2146620682770ce909ae56981b7158d01de215800504fe3e1400c807684830e7c56d421d820632ec00f8de115aa0e6410accad15ad077613f8d42839f09c410e41cd9bc207320d8cd0903623c620e6c39915a906c66dc801f196604fe1b28ad5021b0eac56d40f5800a098c1358f85159d03ce6878792800b03cc541800515b6032c6ef83ab15a903ce0028f7881e3007c68c40dd81ea2b1a01fc459158500160028a83007e2b7c68483b115a900fe563810d159628a406e8acf04ce03cc01f40dd81be032c06e829d1bae110c64f8f0a807f001454180cb007e036e0a2807a807f06c456e80f101b602040058ac5038e0724561813f007d06c60d881cf158506c60e58ac503a22b4c0868acb1ac604fe343813e81e310540788ad6827f2b4c0868acb000a2a0c6d185191591036e0028a83021a2b2c03181b1018a335409f8ac301b62b740e881cb15a6358c562413f819634ea06dcac7021a2b2c01f8e3f03922b4c22b8d20807f06c46ec4005821a2b2c03181b1077a)) (q (ReplayFast.packedGroup 6 0x10ac06d8adf0c062b1c033800501c6098c144828505162b2c5668ad303ca043428782111a821b341498d291591043607a8ae100ee2b3c06d8adf021a3d6207ac0db15be03d4287851115ae1674086c101196103d60868adb01ea3dac56b41199a120e6c56a411784f21b3a07ac0f5083a2b6c086c0db1f2104160f48f0681eb036c56f8603000a03d45658105159e03fc6c1410581b63d6a07ac0db15be30ec0828add021a2b4c31580db15be180c07a8067000a03fc6c28acd0f261ad4376858c821b036c56f8603000a167c567827d1f09041606d8adf158e001408281b70e822b4a082c0db15be30ec06d8adf0c0603d4033800501fe36147c28acd04fa2b4c3c986b11ade1ab438380ff001a001408681170d5e041418f4117867e1e4c3568d3303ca0c640b9410d801a00141ad831b020b2b141758c9d090a127456c84131e620f1a062c0c50309036e06d810515c2043456b813f0a19043606d8240820b041456780db1ecd041e2918e2d072504166f08ad5021a036e06d821d159d036e06d81011e39036e789813d0a7e0254570810515862b1c08080db03622b7420c81b515ae32cc22d804f07fa2b545c582a315950416006800517ee050a079cae1084e2b642168add010a019406e840503d207c45648acd04ca0b4433c86bb03c502de05b842b15c23e4406cc31d04dd02de05b80051d490346002842901a209ec05b8ea481a310a4567839500662a4c7b440c585d637ca001c0c51f262b3c09e800d000a3d7c569834101b2034456882c905960afc5618f6f000639a206ccad3159a02245628c8505da1eea068c0c51f2604f400682eb055637cc37386eb0cc234ac7b782d7158503160a68f62816f040c56d80b595a20b2c15f836881672b0c0e08f56812b02cc0808a83012a2b7a059cadf01662a0c04ac421012902ce6598ddf003e2b542868f16812b0ecc1d38ad515ae147c1c7406986ca143201fc43f095e110a014c58504c1008e64e8ac48023040c0ee400f958e2a0c0a68011001e2b3c0368ad7081e2b6405b80c300d62b2c56880d9019210145148d7115920a7404a8251070632bc1f384408023004c002801104fe365a009c00d00560064016808d0c062b6456f840f15ae147c75d400f80d6003a008cac715062b3c0088405000a038c39f8acb020a166429783a715ad0046144800f8e7e2b2a006c005145200a4011803100262b0c0d98ad700d22b1408d811d001a101420b8415081e10245708add15b22b6c24e83d30ac6175c31a84e9158e10dc144827f15962b3c0d8873f15050036563801101662b840dd800d15ba003c01f8013158602d408381b5037902ce0d98ad701a22b2c28b800d15ba0044007803f00262b0c05a81190189004601f80d1159606cc56b8013158602d408b80b3037e2b8428b801115a609f41418acf159a16843c98adb0d6a1c0c72f8b8b15b2135456a40b3807e034456581b315ae004c5618107016604f4567827f04f205045708acd0d12145c07941bf807e004c56180b5020e0a2c1428ad3159a07046c94117807e003456e8069158a004c56180b5020e127456c8085022e06fc570828b15a6070469c41bf80d22b140068add093a2b64242803f01a22b2c0d98ad70a2e1bea08bc03f001a2b740098ac3020e02cc0a086830e0e045a0b9c21b045e0a6a08bc069158a06cc56b8485093a211c56c40d180262b0c0d98ad708b2045c13d8acf027a004c561828715a607041408acd010602d40684117801a2b740098ac3016a041c007803f022e2b840dd81191a71045e08b81b315ae05cc1d18a82807f06cc56b8013007d05ce6ca8f6c822f003456e800f03662b5c0098ac3004600a40028adb083e2b1c07181b502022a0c0a68459001a2b740348ac503662b5c0098ac3016a041c68f8085073a2b6456a849d09a9003e0118029000a039406e80e3083e2b6a006c00d1596003c14380131586070c0d98ad708b601a4562811d023602d40838a29022e34e40418085159a2b642b482d30bad045e0178116801f0034565802f001e04f4567827b022f06fc2878216801f2b4c00781b315ae041c0098ac30386116c0348ac5023602d469c81bb15c20b6c2fc862b10b1003e0d98ad7020e004c5618dab0d161c0c342800d1596070c22d8061016a045c69c8f7d001d045e0348ac5023a28a409e8acf04f63c5428781be801b05cc56781b315ae08545708517022e004c56181c308b602d408381bf001a34e208bc1b315ae004c561810704f22b3408b8daa842b05cc56780131586070c0d98ad708b602d4083827f0a5206ec69c41bd829e347a0b9c13d00262b0c0e181b315ae116c05a80c50a2e2b840b981bb81060214566856715b105ce0098ac3016a070c0d98d7715ad03460838d38818b1c04781838a80d301a40688ae100262b0c0dd808103662b5c05a8107004600a4002827f0a5203140718f8502062a0c5638adb029a3bea062c0d115c206cc56b8421048101a65678069027a031456581bd03662b5c0098ac3004600a400284050812038c56d810115061cfc5634069827a034457080c51596004c56181bb03662b5c05a8107000a0384145828515a62b341768069037a05cc20a848515ba165c26d40d1842a2b3c09e80d0842b08540d98ad7018a2b2c28b8013158609e456684591d5d03460d980d115ad) (q (ReplayFast.packedGroup 6 0x9f620d8e2e82e306440b8402d8c521de2010c02d004109ee03f8f08831b071c0c6427581fa37e2137c4251dcd09b61868b6a84d715ec71142698bba16e2132c5f3168909262bf8a96847b15fc11e402180320082121cccd071a0ffa05fc49d017d090602b8cfc84670724720421f86960d3c313421d829e28ba10dc28d085e16aa10ac58b1d05084e65f841f01961362108c3111d2103d62bc80f48167193c258831106ba02ca105c1211cf1080625884f083ff166c1a141238b0e3852031c57b0ca5010e2108442802b07840318237008601fc35682010cd21a9c00a8d9f01d607fc1548579024633da0f9c5850ab907c62b8856b050a16620f2c46b090507762388e03110e11b44f841cf8106345a0e6c4b109e9070e36a871680ef0b6c16e828700ed07062ec8d4c837b177c3b186130e661b640de41bf8afe07f439786d1037b3cec28341bb89ee16c4749856c83670c64318413b96e22fcc5858b8f183630741eb813a836305546d741a782aa36620c2c2a70f2905ce209835e82df00cc1c2416788360f4a0a8c41109c213020a1c0df1cc101460d580510351050632985b70a0904fe0888186827b160c767411985f6126a03cc04d00f1045e2c282270616097a07ac4330b4903ce2bc8aa481bb177c65540db983238ec19081151cd60b8206cc5f50c0d03461bf81a6819316dc65040c5862606a2061c5e91245004e0098b31161608c459240c186120d5a05fc1cb1ca502de0e58c9c816b0aac71e40b38c9e0c441ab40958b0e10fa036cc9102a101ae2c282270ae1019e1e68dd2807f161c446403d822237d2011c31106b1004e0098c3f046a304a009c23704663042007c6171dd100362cc84270ae100162c18df08007003c0028acb1f0e004c0818adb000a2b2c0118ac300ce2a0c563814d0006030c05f80e504ee14ec57080710cba1a04768400595a2008c561806715062b1c0a6801301ca00fc564803d000609cc5698267159e0d341368acd001a001414d824319822b1417d8e551d82327201fc00304e62b4c1338acf069a09b47c1400f959e000c1348ad304ce3d7c5654003807e03040118ac3002603940338a8300062b2c563814d0d65000e0078ad70026019c541806b15b6040c563800303e2364456f806d1d7a2b82036c01300d62b6c0818c3a80d7003c56b80671506102c2068add15c214bc068400f80462b0c0338409082e105456d800f15c100fe01f8acb1ebe01aa01fc03f00462b0c00980e500ce2a0c56381b50d6501ae569806b159601b404a8ad5001a020c56681f1010a2b6400980c91dfe2b2400580231586070407280671506390c69e8d111ae902560098067150602545678103075e2b6a04ac06d01022b140058023158607040338a83001a0014563814d068234f46aa8689031e1bac062406d80462b0c0e0801301ca019c541805f0ce219d434f8685016a008c56181c1002603940338a8300be00340028adb02062b1c56782df06821ba45628f81139101ae0118ac315a6070400980e500ce0924541403f860e008e0118ad7001a00147aa81428047003400281431eea051400980e5019e019c5418a2900462b6c0818ac702d22b3c16482c5059a0b045658ad31c8a099c0db850f0425008e03383b91505004e0098adb00ce2a0c01183af15a9008e0a08ad706ca050456b8cd900262b6c0a08ad7007e10ac7b4401382822b5c05b809515b2050456b841d000a01b4059826b1c822b340358acb03ca004c01f8267001a1e4c3568d330e0e087c175843f07aa0f14242816f004502ce04a8ad9010a02cc0a08ad7016f143c79040b3802600fc0358acb04ce04f43af409582823d72009c14115ae004c57084131ef5004e05b8add007e01ac5658267027a019c541809501662b4c0a08ad700da004c6e540b7807e01ac5658267027a019c541809501662b4c0a08ad700da0014205841908222b6c5708ad90516349204ac00d000a3dd40a140938836059a007c00f15b901ae01f806b05122b847b3806b05122b8401f8f5b0282364456b406b82e6024c56d806b000a1074071802d0c062b7c2918d36812700fc14680931eca2b7a049c03f012614847b4409381262b5c01f828d000a3db410b80f31d49024e29180d8807f019c5418acf01b62b7c0b9803f15b6024c565827b0a4602da049c03f15b60374567817300da03d40028ad1012a361404984050852108c2158ac915ba2b6457081e1010a3afc13a8d0f0232082a04acad1007e2b6c06e8acf02e601b407a80db15be019c541805f000a2b34041826d0f2635046878117012a038c20284290cf22b7408cc6fd1d5a2b0a04ac08d012a1f5208bcacd010603740338a8300be09fc13e8ae115a609ac28c40958a3a147c2b94093822e2b3a01fcacf000a036c56f8173083a024c565803f00da361456681e5012a2b8407a829b045e1e4c3568d33039d024e13d85231d4900fe06d8173083a0254570800500da3614566803f01260f5407a811907d20fcc56c8ad508260d841e1813f0e1105ce56b814180ce3d4a09fcd410f2502d603380b515050466514835315a1043637c83c281eb036c287855315bd036e03383bd150501de0f9821680cf019c56b80db15be01dc56785a302322b6a03bc067039a2b5a033c0db15be03d45708077159e019c0808f5880cf03d45708077159e) (ReplayFast.packedGroup 6 0x1de61348cb9001a140466942698ada15bc0468518846b303c5878235183d02a605482688ed31f34772475f90fe11b44b044f1883e13c2374c6e9156231e41d18c708e6f1cdc2ff47538ea6271a3adc9df08c227523a9c461139d1d2e19b831c85133bbc1448d468e9315f455247478af607023a2c5ff02831d3c3a8872f02811d0635182608e7f022c043825e84370ddc10d472994061184507472788ee11ac4c5471788d626b210dc1fb04351a7e3b385b7007d086e10d8416819316bc06441cd8c9e0732205c577081514a618585288cfb191c34f43fd81020ff2308c2fb0cf905062ed81408b9f182c1b5416f810e173a064c6110191007600e816e82a306e40a8470987763cda381c5851e811c063078e888b7335ec2dc46af8d5e11cc45d42878eae1bdc3aa865905223a5c14346ff89ea0bda37ec2911ab11bee2588ef30222399237cc6150c320962376c8ef08e630f2358c473132917563588473141906060c086ed094a17545d446ed8302129a375ca0917251a9e501847b112d0eb63538258815302a43c78ab5075a2aea374ca95155a0ea4636462f8bca18ba170ced7016a0b82373ceb91b7e18ea36ac295061e0d62367c05300ae06ba366c4b10c9e33aa35dceb11bd1110606680e108811ade2fe82f68d6b11cc4ee46b38c1e26da233c9ad08ce26c2358ca0108ce27e2357c8c111790b460e482d08d4f301c12e469f8bf20cec265863e8d2327f443c41f983f215ba347c5d109411a2e1888ec082d3032c6f2416382c60b140b44689894218742eb43398672038a343c333066a038a1c1c25907060972342c5490cf11a0e742842d0d7d1a061558321170e30621fbc2e307ed030619080c08cf715e477140b385c602ca33cc92708c22472320c32d0c8119de23389268ceb182c683432b8656038a338c30b1d9904be0a3812e8ccb12bc27a466187a215aa2c9c64f004508062bb8aa481673a2c05982008b2316442c980e28cbf176c73e4657864e0c242fc8e850d7e19f471d46559d46123a320c2e3076918de2198e828c6b05dc14a46318b422aca303cc9d1cc9086e10d87668bc7048471c4533862614ca27bcd9d04b1131e76b81a881b7131c2fc8c191d0a036c2658186898f131c27b423b8bd2070200bc01704750f1e00b83c6878b005c1e24241802e0902119c017046502ce00b80b28023005c00841d9802e07622e7c0171e850ab600b82ac8b9b005c78f45b9802e378a14ac01705290cbe00b832e84db005c13645b7802e3b4a191c017064510de00b84368b57005c52442b3802e0aca2d2c0171b09167600b8e408b37005c676458d802e372a2b9c0171b99038e00b80e2806b005c01a453b861614ea29fc5191c1514ee1138cd0824b074c09286568a67161c053825e8a63023c0d2452d8b2a2ba2294c227199e01aa293ced91acd149629282fb19cd14962c183cd00ce15bc27e8db68313383c24685d10311136621684d8831312ac1e6806703121292290c017078a3c0401a439589520e5228ec5d70a33005c3a4450d8b1e3bf2282c4ab1a5913de69f85cd095219021fbc32d07ed0e56263839489b7005c2c2835d044e01ac2b785d3109200421abc64f06ad13562718b3889872a7455784e3155913062c28626890718340e04471861a3b6a20cc48507a5105e18980a70b0e098220ac6471c51103627c8dd4881713e42a0850485fb08ac18242e58556387a142c5d705fa08b2134c26915823bd464742818ad615c4142822c84d31df41408abc84af09a415b85bb0b822db20f9c04b1975077e67a88ee820b041469a8cd9020e0b9420e8429081505762a58a70820b04140838cc5195a041c29781050a9631fa09dcb3b032e3012082c2c302ba057c0a282e305ce07cc35181051e56041c69a854b04ae004c3518ccd19b232b421481df027613cc1a78cf5128907ce29781f30c4610320f9c41503e614bc310840c83e70b9c16186a302be14bc0f9861508190c0660684e5192907ce2e4862703e606bc2ea83010bc613c423e41df9122077a20ac415057e149a20ac61b0a5e10366668df0881713cc23e43fd80fe021457d43f3893210941b943e9810601fc0428b1e87cf0dfc79343c78bae0f16226844b00690f0e47082911215043e0ad810f0ed10e866eb80e106950e5632384f0871f1834797438b80d6109c705438380a6081a1b4c60b0c1e27121b2c57d09790d8e0b8865f00750d7e2c28503044a15b21aec30b044e338a09bc5df025604da11dc08b04750d6e06580df08850d4e18482fe869f138426f8c0883bf2df46458c0d16b6325427283db03bd0d36027838680e326742308990807700ec077815300e10d2e08184428693020c03f8b1c86870c4c44e431f8af21d7218ec5f9098e1e32002c3cd00090c6e306860f12f10c1e2ed85771ced0bb66798e1c85d710cc2d542df8bb22dea16ec3bf05b7163c6f842d7884e0f4a169c14f150d0b46145833c859b15e42bb89ea81cf030c550403981ce00e2165c2cb115a049c092898e85972224437812b11050b2618c860b0eba1d6c36d85b51dc1025e074809680ef174c03b42c18bba177c47442af934e11cc4d442a98aee244a151cbbd174e2ed45bf873f15310a4e2b485d6851306446ab42878af637b206dc2af01b50a061d087ca8087040c02142018c9e080206cc2e701b1))))) (q (q (q (ReplayFast.packedGroup 6 0x30cc2dc460382fe22ea07ac4ad1d5203d215cc65305721f1a2eac63506b916e61e6876a89b312cc1e6813d091a060426c455780662d22264ce9f0645082e6a3820b05e109b6264826c8a530814011450986ee1422292cb150a2e2d32152c2a50a4307ec24044c9845616e2262c70f1cda0c6c0fe88ac81b70f3403585290ba2036a241c60b071f176c698437b92ea14f44a442df8c160a1e306893480e303cc038875a81e701c4375807109061a142bc837b098a0b7c2f485ff03821834307838f0c8e17e407987bb076a0a1c4b140f380e21d2c07942df8d0a0b7c4cb44c58d0a2a9446188cf0bd20704306860f11921d2c45942df85be04ac4f94483804601c43a942898e9e1d5c36886dd0dee0a221dac2ab09010e3e5528a03071e268a19cc6470cfa17e447c863b1d6a132419c437b8bb21bbc37887690e1d01c6038837b0d0a15dc1f38483076a25fc2398984876b0b7c095890c80e30dec3428521055601c437483b511ce14f416f812b12a50ed61da88a880e3045c3818e1f1c0a0fc4038801b0392061c27d838b098a0f3c34745218d0a15dc1f384830a420b7c09589a70c1e07042f489d28a4325fc2308980890722a445c845105bd12067028c4907e10dee2be868506f60f9a23dc4fd0559119e2be837f07cd10fe2428cb6882b086417743e78bb21d142d885af1cf90f2e3058652876b14f4450438f82560b7e16f85af0b762a8218ec101087d0b8628083ca8477183470342018bb60e3a063c0c70da906262ee83e682df195c60c40f58e2e148206dc525031101c607d816e804701c479180710d0a036c2fe80230c920cb41088e87128a0bda011c07100461afc13f832d0d0a036c7428311053a35e407d83b501ea08043038cde8403192419682110bf20c441558c190c060b8207ac071065a1a1406d831100461afc13f829d01fe03ec32482110bfa12b434581ab02fa2e747628556804701c434280db065a192401140db80e2176406d86bf0b120aa411d832504021d8c0e086590bce163c49c80f5122908ee03880db061e16144a2808b00321f52100c60f08cd036e03882010d7e162406d86e904760c7429e88d511a61964594431d8dd2176433081df11ca18dc473423b80e2080406d8e850d7e17e42fe83091c763064320861104760c740fe81df090221c218ec5d514a908ee439847b11d1036e038832d04020c7437480db082a14f446c88ad0475105637488eb0bd2120c476420180e2176410086bf0b121054374893711fa244c31bc60f0c6d17562c78550882b0c243208690864f0704166c5e9124d080603882010dd20cb418e81850f761bea100c07101b70c9c06d81858b1e1052079c9b308c226ea038c68500e203cc2ea407181e606140388ea71242118479e40719102080407980710aee240430782a7113e3bac490420181e6080450a8473140508060798071030a0b3410089c30c1e0a9c5018eeb08c2233c79e8ea6840303cc10086a68d6b1ad4486488d80d60e2c1e94881864a06123cbc57d1919080632780c081e70aa4552407181e601c2060c2e3018103ce2fe8e37040203ca31ac2270a523d1433884270c691ca62c282271c1621242c8800c81e738d407989868cc3032444681c0830b252c394868500e2061429e8956830b01c434281850a7a25520c2c7970cc201c447186850c9e14f4342895f06fe06144a78321042211ec44047978cc201c43cb89db08c2278a3cbc8e30d0a14f44af88a706fe04ac3cb47298e52252e342894a92ab25a4239895e92971ba455248db98ba1d3a145c28b06b11c5e044808d094911de23b8716918b0c3466844f599be005a278c4f109e91bee0e085e90bce266446288db13e90fce1f9856a80ef174403b42d99c7630647358b8105b1181e25886fb0c0d2516327832d0d0619f436a48db82560b7a175c57905d522ae4c9816d11551ed630789008e231c4401c46258c4a09823b4c5af151909a62c882688c0739ac70040138116180c04380130f69155e2ab87691a6e1e3a46ac8d501ea236a488c9c1136a11744de48f98b2e165407148cd8af22792154c5790551231e4ae896108ba259a460c57b0aee237245ec9e113cd22ee1e684ab19ce12942e88633027922b6306860f1295225e46688bf08ba231a441c9ff06fe279a43fc577110516f606684428a1710dc66344538eca1d8c38c87330a1616f427c8453140902464ae89d9012222fa330cb6710fd09a6134808b0a32198401a489193a211844e5488d8b621f1a444c4f90a3507c621681f088cf119c443c46108e626e2441c57b12c921fe4f5858112d91cd61bf873501a11e3625785830f1921f6052803490f715ec2bb896a90df117c45f455b8a06156a423c57b0aee21f23cacbab0801156e28c855b011609a22ccc0cd019e16622adc5190aca156c06987948cb7182c32d47df99061f7c644839f190d1f7e1d58399191d1f5679f82588f9b15e42bb89e88f97192c30247c78bb62ec23ddc60d0c1e26fa3cac50104d2334c2cc43cb8796374a3c9c4250add128e6d984a28dd315ec2bc857712a9153e2a786e88f1f1e3c1de83b1076e2ada3b4c7cd0fbe1da23c7c78f07660eac560478f95720ee4644475f90f61d7a3c6c3f91a4602a21c2c031070910d621a8431886224421edcc7918d20f6c59d477d803e0e42006c00d0ad9) (ReplayFast.packedGroup 6 0x1a14032c8e105360f0c1028dc100ca293c43d8e371422184c11c870112161bdc36486d9043223fc32680d7047e0aec1558315032e0bfc186889c80cb24f414d820507863704527887b037a23ca02fc649053a0cbc6644047865a0d6201dc34f060100265fa8689007630941d98aa30732309c65a803b184a024c61481f316e600240238bb707662a8c032805f090a2e040c6830d0d4637ba02fc1f316e6024c6148009007630940238bb708220ecc551836106ae019403a81510e4a0e64383805e80eb071c25a809314b21154613841d195a0e4c1b784ff17c61aec05a405f8782309c1ea8e4e808f042c0c88487034e19fc0b8403b801207cc5b980471722017c57c8cd50cc6342401d8aa280bf116c2824047808e34245518095176e02240e3805f012630a400484110372021403a835709c209e413180ee812b2a8c0f98b73012630a4004848706c5011e0f98b73031e065c13a8b0e801330b40498c290012103c6138413008e30c2032c1f316e611440498c2900ea2e440b281091b4e065458740479b7630941d88496801330b4004834d185500260048c31092a2a8c0238d091849011e0048c3107320ec424b8c26801300246128c2d008e150c5514047812a2c3c34481f316e603a40048c25008e308c13b81b7185a024c61480851b76309c03286730cd2368c11a8040812b00246128c2d06ae29641a68c2b083e317c13a83f506260254657843c8013024c61481f316e601d422883b3154605cc0048325032b0f643354173812630a40428047184606dc13b83b3154607cc5b986a3161e03a41ec883f0ce5011e3748c25081a07cc5b986e9184a11446168093185201d41ab8047186211a42c68b0f01120f64335810b176d011e0f98b730dd230940238c2d03a20d5c344841f0b3a307c0498c2904e205cc2b98089010e2edc0d28195161e1ddc1ec875882e7024c6148c1f184a0d5c6108da3181e078c35e870b1b1e05ca1a6c3ab073e30946dd8c26864b1a8c5874093877e024c344834d184a0e641b3409398522a8c3168aa301260ecc612409386ae024a13cc41d064908d61178c0f046e3084047823504f20d5c14e46898d1230ac1d58c248a8736ec19243679ee6309a1a6c36707ca0d320f9c543184a0d5c1d981f28dd31a241c683251a122a8a344c3570c5a377c551462d877230aa303c6ed1341098e13180e283e707cc551454386ae01643038c27074e150a303c0591a35150e65d8aa280eb01d45fa4505871a309a03ac14506ae056455180751722051c3b68b7280eb01d40aa8b7280eb0564551835700e9125e36a8c2e86af0d5c61580cf07560e7c6128dad184d12561d983bd074e30946178069184d0d5e1ab8c25020210361d98aa286af0404551838d064b0e9c61343218bc219146534309835a08645cf42238b0a0c4c130825b0142088a156c3c50559046e08d8c9685bf05fc17242d98f8209bc2b742038bbe183c2bc831f0c261b6c1014257862a18fc31e84b50b1233e41a085a88423177412b42038db2082a077c0ef1a29064e6e3859082bb15640ae41878bce10342a1416f83262cea09cc9ed0c5a27ba060ccff01820c2419082e306ae11f2060ce3b018208a41928321061233fc09c864f05ed04e61ac829d02061bfa060cc190556061c2498495092e03042fd84fd0d11030630e8325030e3a340b784a90612185c2828cff018215442a68205026601c41658a3d027224f20c3c6170642061c310861d0d9a33fc10882f6830f0c241908c19064a185c37d81870c3a0aac6548c99003600c423d82d904060b8c0b78cff0a9a0bdc16f84af0dd201c449e891f11c2181c47946fb9af20d62378ce0d1c211abe2c481f48383184c62c81c08c070c5431b45d38aae2232275c5df1ced135e26b890884cf1abc44b420f917a27620f0c26709d500560f0801504ce083a09ac1af0356044409a45c984be098413c87888b73186430a829b1aa2169412f43ff810e02341ff44159c3e174c03541bb8b7e10540dd448d8eea06ca0c0c30d095a160c1e685b9091a06042e485d1195e180a36ac51f1ca10b4e17c8e3c82af055c169814b02aa2a42169c15705a62a221b8c3710dcd1b4e110825e8d67236414889048d4f03846be438580360e12348c37507a503c61c98391019e03c231dc5f50f9514766de8e510c7507d634281f4823f047c28e468f9c36357412e44d785222372212c42509ad1a2e3ef8ddf0e711a062f086450fb9126624c84d28b6f16dc1ff46119db21de20f8c58507a207c407a46078c22114430342d985b217ec34046358256247a263c95d02562292229c60b0f69102e3ca843a800b162400242b98c6a21c210ac761098d04e62ed85770ca61cb409c896f0a82102c4418989057207f410a8970827315dc2ed813908a63ca41bf8ce4805b00b436946618d06134c74244a39dae128a32bc60b0d6518de1558e04842b182c10a4243999a090c20042b98866245a09cc5db0ec61ccc09c82b91349133626680e28c6b07f4439461183fa0ae62ed82b88c0f15fc61a429f912a0a7a128c58704a201c2111c22501e90096111802487f732d41fd46038b06331c2b58dd3013a005a0f8c1f10ad5100e05383130b0612cc29984171c7206ac11082251bae04441508e951d56100a26cc603061a16e42e884d88c07160c259830d0c06)) (q (ReplayFast.packedGroup 6 0x5a406785e1095a16140be817900020c4c03e807f02363ac41e88017094603d41128567006a064c025832b020604c42f982650bae0afc5428b3716062b940a684d50f2104c62c28d2319c204c20c9c4ad171104c62a981e281eb0c4c12f8d4f035d005e75883d10b0a12b418985e1035e04c407a839d044a0d7c65c801704bd046e189800102f2161434784ad00fa021403f8083093e2c7c59f8b51044a0f1405d8193023608520c9c08500fe115c57540bb9046216418c8814806701f400084ad00660c4c05d811b826206ba019c58502fa05e41898277006600d41ce822506be3b640c9800c806716140be827702f200cc13481f0817705f42568001062606bc6a7858504c20a7c15040178be60902000c3130bc2005c32283c30002029c05d80810106050c08d8833102e0d94402411b81020214306811b1bf9050e0408083105e20441b287fe8237176c390811b1a021ff208dc7230dca1c842ed83df1a02203a05dc0010102021440c885d100e0f7c37187211bfa212a05cc3df101501b640683df0ff5005e053822f016202e405d80bd01020214041801700da000408d8827106a216c47d85791c4a073c37185ad1c11046e040808500fe020c097870d1c320b5c40f406d90ce046c41e400180020b9200bc001014e12b400b8143014e020404182df00da07b41258bc717be091c12282831de2088a125c081010610cc41e880f1c4a1b943ba81b3106107b605381ed086620f418c880e83db0c4c2f08081010a020c5f38bc7049609142b38ec717a22fbc2cf8bd70c022fb20a1c27d02863b72036c0810106207c4068579097a1fea00bc0010142029c2f088350af20b7c2568867002e182c413807d0102020c47d8e250dca1dd455f87d307a213f41568081010608945218612802f209c03e8081010a291c25384a5089a112c25a82b3059223ea000c4bf0c2a1914036800102f205f404d80a104ee15ac2b88225002e03d2000c06d097e19140cf80a7045e063c040808500fe020c0f6818d000204bc3868e19103e20f416bc80f10660bb4712412f8102020c36d812f104a21847128816825f1b6c6788081010a020c70e848f05ea2072000c0b1000202e405d80bd01020214413883510ce216c47d8579039e17745268a41025e28ea0f6c06d097e191430a80a102f605c613b806a82370204042807f10c2216470c871f1ac101b603684bf0c8a13a405085e10236127c07a85f503d9046e25f8645033e026c050811b02e1077670c85db081505c60c68b6303b9046e04d80a100fa05dc0bd81710a7e359431b406d897e191430a807d00da044e04d80a1014e0b7c0bb817b044e0fc40b8836f04ee1842036c4bf04fa067c04d80a107de044c018850107a20db464e818d0236159c03686a30aa602a2036cb650c021a8c5b1806c8237354437c411380fa12fc32284e90c2a028405381130df2046c07a86a707a5046e04d80a705ae0d7c0bc83cf032632e2089c1a301420c4c2f082250ad200d4089811a897f068c2f08322892f02bc31344599e0a11a422c44958c561fdc148882c88b31edc22c8e59061a125423c87c2892b01fc04187870f061e14244c3df090f1b84362827881af09e473f80d688d333fc3ed4459815e3b0a093c08100fe38440cd812710e511166fe871b1c2110f67088808883f161411384c8882737f4426441187be2022207c6df07bd103604080851bfa122442041e38fa601fc04181e3081e2c3458885670a222c5a0f1c7d3081a01fc0418b250ace078a207c07f0a2614545a7856706911036042807f16a62c4a205c7151ce90f6677e87d2878702bc763434d8bfa0192110c2230442026c26784cc86570c4c25682230d9e03d2194c329065503561a688ee81a7022c04680d301aa3722036c06d05710ec6081843b0b0e102a1cecd6d04c10dbe01982d78b0a140c11282d6856700d41598f2486cf1884103873e85af15b416b857086c733dc15388fe849b0dfc126435795da11645a5435382ae0ae2078c3530d1a03c43ef43538e72342c3c7434f8bf20c2c682833719a22f940e584f50c790d366a388fa865f191c33243279aa20042192cd4511f50c8e18984c086131a142ff43018bbe03743808613051a07ec3728eed04b10b4e3018344857321dc22f887482e732a40b940938626024a14fc5850da501de2e58076818f193c06341818302136214ec1c905a508062a0820080ef171c03b42798af6384a13bc4fd0ab5031e06580c683770c640dd42758af207062ec81c084e31a146a4416d82da1e0471242638d0e18da12ec583088a03f442941e78aee23320e7c60d0c261b941648ee11c4a12fc0f381ce847f186430b829e83df09742bf81fd052208fc2ef81ef0576065c445425d83fa15fc50d42358d4e35440818dd70b4a330a0f9c58b0a8a34ba0f1c52516bd071e5138a7b073a29da079c3d501e5048e2578122836f04ac108416f97b205bc60241a7929a25c418c8950832b0ae443c417386460d4a0b8c5911df904d66d3813482a3127c64c410b84ae1932084c30f0c8103be2bb867880bf360402f40b589660c4c05383090a6502562f387370a35024e050825c80eb12bc5ca4065812a024c032807511d614f446c409580ea0194049846111ae14f447440938ab2135c03a8065053629a44608326811312bc258807080eb) (q (ReplayFast.packedGroup 6 0x20c3f387e50fee224c2f687ec80b3005c00080bb00b203d43f884bb0fd903d600080170176016407a88fb0976205207ac017000200d400080170176016425c808101060bcc370871301ae20941e68e21103d035e040808305e61b84362807f04f10166040807f010620b43fb8059103902ee00b800101761f8425d8034815b2e146214059890e0bca01dc07f010620b43fb881d0912202a012c017004a00042b3855d0076016401a80ad01ae14dc3e98d231871035e0d085610bc2068c31386011806139463b40ad8002159c01d805900fe2d745ab85a105362cba02cc5690ace009420d800106b610ec06b844280770004012801700b200ec056835b0836178427780f50be616f411640f58ad22e8c2b380f5027a06340818d23025103d627785690bc211042fa8284815b00ec02c8001004a0a6c0008017006a2e8c26f807f165a12545a0403b80b215a42b080010ace009400b85e10342068c13e8627006a149c27080f509be2fec05686010b3e00ea056c19f1d920594056813d031903d60cf84df16de2fec070814b1dae2d82070c78305221e1a06bc0cd027a2e5a02cc07f0002005c01a856700b228d451980d7085e038425d87ed04d6208a070c82d04d61fda06bc56700fe137c5ac40598002005c01a856704fa13846054025804a159c0128001010201fc2b0856900b22bf45f8827d17d6149c2d08bd280b3035c02c40df87d638aa06bc08100fe09f457884e101ad0166040805901ae13845d740d7802e000401a4059804a15a40008017006a138c21980d700b220b440f84b9027a209206bc7e90fee04f425c87ee80b301fc04180d6804b005c000808100fe020c13d8bc904fa2f1c26f8024806b020403f8083004b209c43388fb0fe2121c7124017802e370c0128035174a2ba454f8567067601f40718081010609ec5df80f901f60b1416182a2806b009400b80010102020c01a8059174e020c0408bc10102020c14d80df177902fe3fd857b0979016600b8001004a00d431c808301022f2c02c80af0ad90166040808309fa140c3e98d231786145c7658bb4806b370c2f885e10ace15d40e884991e1d009600b85f100021784012856715d215d408c8f0e804b005c01a80bf0be2178403f8083174a2ba40e484ef16320af42b185d6802f191400085e1002e009402c8001010202140418bc50506038405781f881c3021404080590c722fa45d684e10f9d0166000801701020214041857500b22f145ee855f0aca149c5d68bcf01bf0d043de40598002005c01ac6450bc200960d081a3092d005e2f885e1010a01fc0418b1f07fa005c5d285750936157c2b28280802f19142f8807f010a020c58f83fd0bc233a478781f702322d4461b8b3506e20b145a38aeb08b61f22000c5e1010a01fc0418001002e009402c8035163e0ff406f8ba515d23b5414e811d03b5037e06f8001006a0ff403f808501062c7c01280e1167e320411940e1810a00d403f800101c22d5400b802500b2040c5a840e1800201fc0428035004a0ff41688b3f002e0634575805916a2115c05d40df802e0094000803500b214b403f808501c20ff40c68aeb16a22e8459f80df085605345a340df810a01fc5a8810316a900d601280170bc200d407080df1b86109c19e811b01ea38f42778569192d00d602c8025002e00042f0803504f6046c09885f10d022e9414e8690826309ec03f808305a22c6c0b48e9b1aa204c20b4c08300fe09ec0c68ae3164632dc1a4814d88b602ea098cc9d0062044471c83d28237000413d8059004a0c4c574811b1abe338a08dc07f0002020c593805915d22c8c012801702062c6a01ac5f500b2009400b856715d2178401a8e1b01ea38f4277829281eb01645748025002e0004040807f15fa2bfc0818af6806b0164012856715d20004189808100fe046c2598d8b006a2bf457f81ad15ee18ac09080f4806b0c4c237835f000201f40ba8255006a015c201411b80b22ba401280170002178403f8cb707a61a44018811b031a3b5409480bb06ae02ec03f8103169e116c577412980fe2d0c59e8ae708b6215442c84b910a1046e02c8ae9004a005c000808100fe2bf457f810315ee0af457a41038c5602ec43384b710c1016600b8001010201fc0418059039607441fe8af30ace15d42684059802e00940008e53199617841fe8c9d1c7a126c01785d709a601fc04280e1085a10a427e811b0fa5009600b800102060c840948059084a009202cc08100fe020c0bb8e32804b0004040807f010638cc000818f0162002c03f8083004a0bec5918b19058a2c0410e8ae2804b00940bd80010206178465381310ece1a7c02c800e826304a425983e507620d72094c58300fa136c74a4103844e040c000807f01060b9c58c4103802e00042f08131020617c46e18691044e05a417c827a820704c408180170002178403f8083029a05e4113827b16460a7409485f50d2104a6000807f0006020c20d8b211602138c48d8791025223ba0bcc001002e04c40b4c1170ce2158c2e9414d810201fc04184e91c6504c6000807f010a020c1138b1e823737ac10b8b128207005c000811706de37da00bc2df002d03d640e840f1015005e18985e1002e00ce32283c2802f12b40008313035616140be84ad000201f401980cf02d2040c2e88eb1002e15a407a41038066) (ReplayFast.packedGroup 6 0x19141a7402581020214012869319e21b6c0198017000a20141ef853b102d009601a800108d2020403f87a1004a1fea01ac001010201fc01a803b0332049c0e9878a80771e943bd84630f4d00d672c800a806737f424784491081005e00280010102021403f801710c21ec44278dfd0e461a740514017802e00d401980051236216c040808500fe37f4391869d1c2223ba01ac033000a11a4040808500fe00d4412803b1bfa1c8c34e8e110ff500ee2348820806b002c0198005166601740288841001601740288081010a020c2ee8dfd088e1c8c678816d0d3a00d418f803a80bb002c2c2864b000a020403f884500ba12bc41985790712201202ec0050016178470a8817100a04ac207405181020214224807f0caa074c01ece59057100ee2c2800b010201fc03a803b1c221ff201dc585001601d4417403586162052019c001002e1eac00280010f5200d43908032806b020404284910f4d00ce000800b1cb21dec23487a10dc61b5c37a8033055618dc240879d062a07ec7398344802f0014005800108d20204042808309ba005c3d087b10f5200ec70e84b90e461bdc3728033055602bc1138e0505b20c5407a8cfb0ef5005e23480050102021403f801710c220b40ea86550892216200bc00508d2005c6ff86930d361bd409781d505a5005e00284690102021403f87fb104a3874391869d00490016002803d002e219c427845d10b1005e01a8005103a0c2c00b800a807b00d41ca803d0a7623ea01ec035007a02bc00586450bc20c2c70a8d0509262f9201ac005000200d43d883950f561e94000845d0f4d00d601a808100fe01441ca88ef00ba246a028c005010201fc42780510dc61a6c051ce111015014600280b8806b00d46ff86930db60f7c3ff845d100100d60008469010201fc01a87a0800b11a4002805100fb1194411405d8de20f7a028c081010600140288dff0d261b6c71286990e261a74305808500fe386402c883701b6206202cc5db00b90146002860b0002021403f805101b61e8c0ee87ac80a3000402c800480770004185803b00a201663cf80330f4e1b9424640518102020c6ff86930db6389401ec81508ba204201dc00108d2020403f803b0f4100162c2800b0bc20004234808100fe00143d088270c9612a470a803b901a00d63fd83df0dc61a6c012ce11104100162c2860b0016001418580db004a20d4431857d0bb6021403f87630e260f841bf891a804b12a45ca40058f720004040807f01063894371869b000a00943d58e111235009600087990102020c71286e30d360c64005807f024a384472c878a800b02040418e250dca1dd455f87d30dc21c4c40085ed004a1b0c00287fc80670004234808101061e7c71287a0804b021403f8e16802f12a40578b948017005c234882b00021ebc03f808300161fd42bd82790d8e1b1434d8dff10ca0e54436884d0c1638c2005c025001615dc434400b802e021403f800b0d321a4c34e87130db6184c208860b103621b406d839510763864432400b80021ebc040807f001500962ef8808802f217c42680010f5e020403f843d010202143498cf10825002e21e884c80031f6c2348459004a005c2f085f50556002c01d800106ea00f2000c00b002e014417d87bd0002021403f8033167e2c1c042807f006900ce005801700a20bec0578033045200943de8001061a178404281a30c4e191411f8b3300fa0b9c02c407d98c22ffc1a08c5080b30b0402c87cf08ea1f0a02cc0830f060654070884704710146019800b002e0aac05880bd0102021477c805116d20ff45ea82e705860b146b58da717762e0c5d981491535014601d85e1002e0aac2fa8375004a002c01ec5691c8d00ee0578033002e002c11482ab0bea0094000830d0bc201f4040808500fe006c018817b04da341419a803b0ba200f41738bd515ea159c06f8bdb17ae149c2d08bcc807b13440bd807d010202146d08617096600f434880e316d20ff45f480f908fe2a6c0a98bac807b05ec00d80cf1d66069201dc01b00fa0c34018826d02f60aac2fa85e101020214651811f0ad20b145ea4033800200ca01ac34105362caa019c1210069002e00b82ab004a0004186818f0162002c03f8083060a23145f082ff00660b1401d803d07d22b8c580826f043a2c8a01dc001040a005c18682ab05fe00040128033058a0b9c03f808300762b8c584807f0006020c5808147032900ee1738da706a500ce155830d118a17d42f0808500fe020c6208b1906ea09bc622803b0146059c019403b81060214620807f1632037c019c0ad0f9d009600b830d0bc200cc00b800103021ef42f085f508e2009418a82e70f661edc3e7877f0f7e1f842ef81d70b02173a01ac07f01061ecc3db823d0fa10096155830d00fa020404284ad02fe2f54182822b0ad201441e3401780b2009400b80010102020c3dc803505ce1f8471283190dba1bbc3e78cfb0efd00d6040808501062f546208ba318c20c6401d4025802e009425a800100b200d405d405980021f9c4068081010602fa01ac7cf006a01643b787b903661f2202cc07f01061b0413c4035802e1f82012c017000200d400b80010076020c012805917f2035c40681d70f0a03d61738c4481af000400b8059010602ec04080d70bda224c05f40d79046005c000805901760c6406b40bb8102)))) (q (q (ReplayFast.packedGroup 6 0x7ec026863f096a01446a2847680a301c40fd871d00fa15e445489731302373c4c1404d872a1a1402c874f0a760204026807103f620e403e404d810201c40fd80590e9e1b44026812105761c9a026c081067201340f280cf063a058a026c339019e0e54040836f00e2191c2fc85850bfa155c1038a4507a6013416d855100a1020639e833908720cba03ec5d90e1e017418d405f8d6a083a028c6e70151011e2ec80468027004c188807d0c9217e4341832d1d0a1afc02f8e8b0b26030433e8081052a0144294405f80260fdc35b405189660c446bc805f0b3602746ad80b6808f352c02c40138d7e02140098595008e01c40288e7b05290146009830f0105011e2ca80130b0a02140288649061e024414a804681230c3c015801906ce0ffa042c0511e463c340658e510d1501463248013061e0144040c27f0515014621080130102004c187834b0105004e2fe801300a20bdc196835481070cb4324835880a3004c03e805080273c34041802b00320824737801281073c8c32485f90a3a19f435f86851e1a17f404181d9002209fc07d80ff0a52160c3c6850b0a9e36a41a883ec81073c8c33e86bf065a3c341aa852901e2165c21b4081865a19f406380e31d1e0944740407f852a0a5c26585cc80fb0e542fe807d02120bda03ec5291d0a133c35f83950f8a23e412e837701de016434281410dd501d619288ee80db15dc649821b07cd01162c586290a8213e42bb806d012a1dc40f98c4b03ea1d540f0873b0cb235041748d27081203dc022407380b21d3c34285d90e1e2a94143405986120b3403683090bce17a42fe857700b2266403983090bd201b42f389991e46163c40185b30bfa17644bb80650dda0ce433e8395171a030c01a88ab096a08ea039cf230a1a019202cc5770d0a0c242f485b50b5e16c402c82b7111e197a02cc6d900b101b63428d49061217a4496406186f626ca02ec1c10b5e16ec65240519af21982000c0010d950116000886a80832a2c0b082b8807f11b4491403b93f6232409580e6806f15246494035819a033c2d540078d462cec01a80cb019e039408080ff18f2315401f8051028a01cc01d815b006e00046028b9b036a01842728b3b0082063c0b7813f199a121463a840707ae001c3508673051e3b7a003c7070cd20f040038096808306d451f80451b5a31a201dc03500a201cc01f8c0501fe04043518b79007604ec59d8b79008219b43528c79036206e463e8dbb075631a2028c299007f31c401a8101073e31e201dcc55167600de1178237188e35a460b40359bbe31a401d803f18fa32ec02580371bbe34a403d86a3006a05146348b7908a22cec602813b037213841278a3f07aa0f6c079822f083a182404840359976007c01a8cd8807f32ec00f803f1b7231c201fcddf073231a201ac18f1bbe31a4351803500770e646384035880a31a459d8423083a31d463c83db06c203b4086866680670e7478340258c6a23ca00bceeb054a04da005c121016900162ee861280030004002874f061217a43e44005802e001400080250a7609c40058308804b001436e8001061217a440083df1029005e3e187050d8201d4028806c801717a442c40058dba002c03a8017105e017440880db002e002c03a87570dee21143ff871d0da20204042800503f60ad42e0848e802f002c03a87570dee1c7436886950102021403f8dfd006a07ec01f8025002e384415d85e30f5100960fd80db0066036c1e686dd0da21cbc00082b5004a00ec2df8e990d0a142201fc08501021c746fe86dd0d2a01fc41987fd07be384440782df0f4500d604280810e3a37f436e8001006a01c441982df101e0f7c3fe4035807e001600283b5006900fe002833f079a036c0198025014e105c189803f053e375a019c033100d01d63e180750d8201fc041807d04921eda03ec7e90fc60214040871d1bfa1fbc36e869500fe0f7c70887e503021e6a03ac6c100db001403f808300e9002e360800500fe020c005806d00eb09e43f9406d810a020438e884b1bfa0f5436e807503f601b203ac00100e2217416f803a80db201c00086850da20ad42dd827480171c1402883d500021a1400587ff109e14f40a1853b0fd5002e00086850e910016000800b061200042f387d30bca17a40028f2310b101761ef87fe80a3021403f857d1c4d009636e8695010201fc1ef80248077201c1ef8818806b1c7436e8081010a005c01d83df006900ee38e86dd10220f7c00b40359bfa205a00bc081010a005a012ce110f3d002e002874f00161b74060802500670c1c3fc402587be1ee2005c74f0dba201c1ef80c1103100163fd800b0fce15ec03f8083000a1d3c36088288017002c000853b0c6e20b418a81f50b12162c1ec400b800a1d3c36e806c800b000434285ff0bd2208a000c00108d220842348001000a1e1c2318822800b11a4000800b1cb201f44134001800a00043d94017900a37f43ff40018002002c03f8083052209e436386c50d361bcc6ff834703a61f3c72c877e800300043cc4005804a001400084690102021403f8017100a1fec3ce88ef0ffe111c0ea8654802f00d4012800b002e0014234803300a204ac01d840f102d0146422891b1042103438d8dfe80770204042807f088900d600b8025001600140008081010a1ea43d28dfd0e461b941ef879f0067) (q (ReplayFast.packedGroup 6 0x15dc01480590e9e176432b870e813b026c03881fb0d0a032402c874f0bb2210a04dc02900b21d3c04d81fb013a114c1c7409d8026161c11380c10115026e02c874f0d0a03241c7407b862212cc03d4013869a15dc00980590e9e17640608e7711a5025e25080188027025c1a680590d0a1d3c0df801311e9025e30588db00b10256147831681273a2c194409182f6089c0b8806b0ade024c27e8dfa81170c2c66184f6810f161c2578062810b1884312400b9a8a351c0fd800a81070e5400c400380060c8a040c00308f501fe00184c080fb000c1ba407b800634b203cc0030d9901d60018ca680e7000c10f406f800635ca036c00306f1019e00182ce80c7000c66e4061800613fa028c0030bad013e2c28f4b0c6e089c131858d0f250136121841d1aa500fe25580188077000c753402b809a045a00cc02b003100de18c8300803b0c54357401992620074032803703f624cc00e8019080600a449a89330c1601643a788ed0f2e243a01bc8ed006e24ca00ec01d126100be2bf8e4a80330064499802b80563964017402b807e0ae200cc03b003201640148935009e0a243a8874f0c16176403985770056010c30189be809f006402c8029126a013c4518043062a0c6431b88b0809f1a1401489350c16030c3a340198032240c23089cc8087182c2ec874f0e9a1d5c3878c9b0dee07fc317403b933e00a42bb8072805f24bc232892280570e3c0318962803f000c09140198182007c00c899e803f33fc00ec93300b21d3c00984831269006667f89330d0a26fc153803a8023140c017822b056201440338bb880070064008861f0c3600743a08002803b07ac00c400380321a8c00c801d003e057c015861d0c3e17840d780430006013c5258a2b032e21bc79e404f805617846e04003802228dc51c82370005010e2f0895d08be258200fc02b003a0064008861d0c3e178430d80791b4e04d413082cb003e01b2015c46b1e79007e00c815f026500762f0815c803300442f0802b0bc2006400e801f0086152c04140438bc21564384401f8bc2006400f402b9e72152c533401d8bc2006400e801f944a168c2ac8a26803b178400f8019003a296c2d1855914b9007601585e10086143c00c8f330d5a19a42a5804f0ab229f400e83af10ae29da021c019143a294c1d185a30b42294452a851f14ad00ae00c80110bc215442a68a6714fa16840308a80803f0064008861f0bc2186c106802b0aa215347358a6714fa010c00f8a5504b2370446f88dd0b42061a00fc0110c3e186c0f4801e808708bc102801114ce29541188a60805700ac021804f803217842ac8da88087010c01580190a4614bc53e85a11501010e01580190022299c5328a1f0a460e8c531402b802200ac50f801907762992015c0190056167c2d18a7f0a5e0ea453c402b8032168c512402788a22c1200cc02b0031007652a801114ce187c2f0861b04c228c40328dc10a520f540754019803217842ac8a2714aa01bc008861f0bc2186c1d983a714ea298c1c083f507aa098451682370e2205143af40198032007200fc3830409007679c8027083a155c66c401980b6004430f861b040a155c103838707ea0e72008c02b0bc2156403e80111e9e013c00c8a2714f603fc03d86a300ea0c9c00e4011809e171c2e280111e7214e4513801f1979004603e804f003217142f08e510aaa29ec51386a3003a004421080431aa235e403f8cb880fb013c2f0807d0aaa153451380ff1bc232ec53b801f07220e6453d407d9e72013c2e385c50bc214d462b807d0a96289a03ec0ff197601ec00f8104809f02040278f3900df0e3403e404f8102333430e861b00de013c121406f9e7201bc1c0878e8107156453e40819e720ef41d38a7a80fb0ef41d98a76804f071c03e8027144501f61cd83a91441013e42b83f8805717842a5401d8c3a186c53e8a27072e29dc1c08385003a013c2db40198032022c0158087143239ba03ac2e314e101b66e08a3680c329f45138da91afe0ebc53b40018b1617ac1e58675071e3a0c32d87310e86071444485a704e60002026c09b014218dc15586871c3e0e2c0bd8518806b0c64105402980da247401a804d110e01643a786d1006a01b40308029066211cc465406d80c200a401a80590e9e1b44026806d123623ec198889880db01643a7830708e623dc026c0130bfa0132030c0350dd9014615882fc8053004c2fe8029009b14ec0324029805201643aa86590e9e1a14026805100c225d403689b280c31b44307838f131a178c6a3405180b21d3c34285d900c2183c387838f0af6256a026c04d006a1ac2026c02900b21d3c36e86d1006a01340fd805108e621fc47d800b01a9014602c874f09d6221a026c0590e9e1b440264029805200d4443860f00b21d3c2ec870f08e6079a014c03500b21d5432c874f0da21a1448d80510c1a183c2dd89af102625d44d382b505d607ec14680610626096c110802880a301643a785d90e1e15e42bb89d4809b11cc03a40478aee011a01ac04d00a20c4c738853b0cfa0e5401a833880a3004c1a6404d81de1a1402c874f072a1764026870f0c1a16ec01d899e809b013434280590e9e191c1ca85d900a2162475a833709890146009874f0eaa19642ec870f028218341be85a712b2240a026c647072a17e434280590e9e1b4429d808100e2) (ReplayFast.packedGroup 6 0x4c3078a1100021d8c32c85f9018a06a40508619021500660638075000210cc009801d054e183c50887630e26008467b8121004605ac00c83bf0a623862011c0130c1e284406380010ca633bc00e8d4503f61d7436d87630cb217e417884bd062a095c10c86430b1209ac2d480a1051a1be2010c0c700ea00042198013003a13743078a110eba1b6c3298cef0ec619642fc8d4503f600840b582f1097a0c5412b82190c86162413585a9051a1be407240218c1e00641df802707b900760738001941600042c28647010600742fb858f030a13f475082db017a10fc033401d808a004c06f8083018e0a9c30780590bde11242e18f4c800301945058f230001004e009803300c5006e306837f00e60f7416e80de802714ec03140118242181c01d80cd00d62c12006c04d0875000e00182ab1c3e003408b80110222015c0104011801a0d74113830b1986045c0fd86370556387c5f085851e9a000c00882c70d4e37240a8802b09fa153402287d9008e03dc05480c70c1606f2008c00d06ba089c1858cc30f120114020800d022e07ec1ae82ab1c3e0c2c1138be10c6e16147a68003022a0b54788802100b608d404480c7004613f42a8854d14e606f2006c2ab1c3e089c1858cc317c218dc2c280d31e9a000c0478011008a003400d8049014a015404c8f11018e1a1c0278729075a03d42e8828d0ade025c21084fb002601b42618a6b075e29ba006c00300220aac70f82270616330c2c280d30042047408a801d00ee0032010c2ab1c3e089c1858cc317c21614069851902e200340a8801c80230aac70f82270616330c2c280d30006004400d803101e200b405580cf004100b62c280d3002200c41558e1f023a006c04080f10c6e05ac18a82270616027c343804f079215bc2108053095e02ec05c848b0e421dcc016807080a701fc27986508023089c001830b00a60044170887c80a70aac1138637058e1614011851900a6022a044c03f01ee0fe2043c3b91555004e03a891b00260324108407d960a009c09085311d3901d6258847c80e70dfc100403b800600ce0608064804310646e440038a760c34001803b0962008417280ef02f618dc01982f90b0a024403983330d9e146400685fb003a01f407d40738b0a00840898116800701cc07680ef061a089c20a80030606023407a841f0ca101ce1728a0b1e9a01cc03a80710c16176c681407582d601c470e83bf0b0a0304048407382d601c403982ab097202d472487210ee6036c2fd84fd004501ce1138585014e12cc03a8e9b0ca201cc0754071811201c422e809a808f3c4407c80cb109205cc03240018002021c06f8f4d00f2011406a81c280033d34063854d008e037c27c807900ba00040418043088e1cd2000c0a3045e176c06f833f0152182c000404780f23d3406f84f9018e15347a68047110a011203cc07919fe009601280b080f30484188864f01260d640598ef3039a12c418881a900f2094c02482b91dae055a049cef3039a03f432784b109e2024a05cc0b9011212dc04d40fb890a113a07cc48503150066252801881ef0f3400c40f5879e0062079c49d003103c60c1801881df05fc00c40ed895a0062074c0e90cdd03ae7a385d481cf266c056406b8aee3d3201bc03700d502f62e883f280db284418a82ab060a184c655816b0d3a01b405e819a8027004c79640e58026231a012c0130049038e009836281c3004c0d340df8026250206dc0130271035e00984c681ab004c66d40cd80262442064c0131105031e00987cc8187004c1b440bf80260d0a05ec01312f902ee0098c728173004c66b40b7802627da05ac01313b102c6009889c815f004c4bd40ad8026263a054c0131285028e00987d68143004c4ae409d8026254204dc013142502260098a1680e3004c503406f80262532036c013116d01ae00988b480c7004c47f40618026234202ec013122d0166009892a80a3004c4a3404780262382022c01311e5010e009891e806b004c45f400b8ca61d7467786db001500ce17d8ba280570aac02840298d463694019402380a20e2c0358373061601ac113806c8027008c00986768047008c00988f1113600a401580c111f900ae02c874f0da2004c01540298046004c44d88f100b21d3c368802911fa00ae198891c8053004c49b8909005212bc2fe80650b0e0c2c037893f00b2180c02140298046004c478868500e207ec154805c804701643a786dd0da21d4400985fd0bb2008c25888f10052242403283130056244c33d8019072a24fc01a82df11f900ae02c87570dee1d3c36e86d10026002c05388fd06ba312431b40298046193c01d807b0a51008e0098936803b018404040138d0a0074233801d002615dc305805918b61d3a009c029004600ac00e80590eae1bdc3a78685013615dc4d580450556316c00985210191008e009802b003a01643a786850052026c0608577008e26ac305802303f6018c01d88af026e25ca031c01d013600ac060868500b21d3c02382ae8047026c01140478182004c2c2872f08e6093447d81fb0112018a022c029112100ae3078046803b00ac04d801d134e15dc02c874f09d625fa00ec02913b601144eb80130c6e007477e402b813a028415580131e9615dc01480590e9e1c7439786850b0a030470f802b05be05ac04881fb00320efc27685068143))) (q (ReplayFast.packedGroup 5 0x5e01482048013000400a8cc5155a0e9c636852300120ecc632806918f6143c00b8f351a36305402a8ebf166e1aac32e8038802b007400a801b1559005600e8019003e002401080151829008600e8393019e34a200fc001020e036200ac0010d462cdc35c8a6d14de007c07f859918a631ec2cf8014803f00743be8cba803b31b41d2855318f1006e1d98d0b18c9006615c8017802e2ab40ac8c00802f30040a781551732043c5bb40138c760002008c921125a004422e893a8023000401e892d08c62482005c9190016000472c800f88ca246a005c2b908da2462002ccff0001000e23286b28003011400180010182018a000c001016201ac30782a71dd6010a000c003000a0004324807a800b00ec002800300f211f2002c0c300d6038a001cf7700ca002c022800500d6000c2c280c3001e018405f8036801f01142ef806b0016000c06186130db2010c09587650e322a3c1be8f4c8017002c00280b080170114021806b025606dc34b8b0506ee003c62d86ef1e9a07bc005801700c5002e037800b01c9003e09580010b06183404180f7007e10040478e11033a05ac47d841500c9002e000800f00c90016005800101523ddc009803b0c16002c000807500d6284400c801b00de028402880e1054e001471880dd06d633dc387870104061bdc3728733051e04b43b786231dde06ec6da801101d203442d18188803700ec0318075008a0c4c00c8f770632080a00cc00b00b9004e7bb803b002601ac305829101ba0c640314013807602bc05686fd0dee182c03580048023027404a86a905dd002e0328a11002201ac0058044802300ec031400b8c1e002a007c0030c8e007a000c00109ba007417b80c700262c1400084dd018e004c307801100be10cc508870f0e56006c25a84e7003200d43ae86db0ec61964007864903220bc418a8eb50b1216a4146835480373a1400740198002117402c40118002137417b83f7001f000426e805f001e00042198013003a0a9c06384dd0c1e28443ae8cf119ee04840088019016e358477b816b0042099a00cc0110026183c50880c7000200741538cf7001e10cc3b186590bf23d34017801b0c2a1884311858504ae080c06b40119206004c3078a11018e00043298cef003a35140078f4d003607f42c2809c801f0004007890308ba2412007c013003a0a9c063860f001e009467b400f800210cc00e8013018e183c26e8a110eba1b6c3b186590e2617e400c8011004e01f41f1816b011e0bc400782568033004c50880010c1e137400c80c7086600743ae86db0ec619642fc8011004205ac07982f1097a095c10c86150c6615ba010c0c700ea) (q (ReplayFast.packedGroup 4 0x2c15c4001802e005400c80130002007c00e8005000600b46d68024800b007c01040018002001421d8003000e3cac01384e50861001e00080050876000c1db8007073e0eac6318c4d0daa1684018400580021a8c0048005002200341cf800f0426000a008cccd07f5003e351839f0732000c6338c4d0202368c22a84430046106c0428de6801b00040028c630756000c659804b16ea003c44740059a12377c00180cf1b5a009c272800f124900060008005005e000a002cf21001e24a42a3855318e20e9c55840018036006430b86150002001428f800d000600a41dc8630800b006c00c802b1b620024012800306b614ac01586190c2a004401983f504c200d41d38aaf000a2a9a01acc4f000a31ba019c4350876000a010c0ff1b4a1a8c0104005804612ec0024031875631aa017c02d073e342c043402d87560ee4554402b80562aac1d98c6280570e641d38aa88053000c1dc8aa6804f0e7c5fe400f88be003a005c479001500961dc839f155500160028906804700143594021800a16e200fc0050d4d007600283a080033314000401b8be6000200cc6050001005e1738000802b17d400040098d720002001c001000a00542f986050c2a186400486a3002e17240008005002a00242f986050c2a186400b8c150f960a6c0ef800318a5) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20567 : (runProg 6 (evenMask 217) (s20567,get4 s20567 0) p20567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h36 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20567 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4279 u90 90) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z5773 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1975,(R (R Z7448 u28 28) u80 80),Z1975,Z1975⟩,Z3115⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4783,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z6710,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2261 44),Z7794,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3422⟩,⟨⟨(R u71 Z367 71),(R (R Z5114 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1496 u125 125),(R Z6934 u80 80),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 (R u117 Z2550 117) 121),Z3649⟩,⟨⟨Z641,(R (R Z5364 u90 90) u107 107),Z641,Z641⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z7181,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,(R u62 Z2792 62),(R (R Z3980 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4431 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),Z5998,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),(R Z7578 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3207 126)⟩,⟨⟨Z290,Z4926,Z290,Z290⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6788 u80 80),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2342 u125 125),Z3470⟩,⟨⟨Z440,(R (R (R Z5156 u20 20) u84 84) u106 106),Z440,Z440⟩,⟨(R u91 Z1580 91),Z6977,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2646,Z3739⟩,⟨⟨Z686,(R Z5401 u90 90),Z686,Z686⟩,⟨(R u36 Z1824 36),Z7272,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u56 Z2888 56),Z4071⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4555 u106 106) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z6209,Z1103,Z1103⟩,⟨(R Z2080 u120 120),(R Z7646 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z5022 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1370 91),Z6876,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2423,Z3528⟩,⟨⟨(R Z519 u27 27),(R (R Z5185 u20 20) u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1614,Z7004,Z1614,Z1614⟩,(R u56 Z2667 56),Z3825⟩,⟨⟨(R u7 Z722 7),Z5570,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,Z7334,Z1893,Z1893⟩,(R u57 Z2947 57),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4647,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,Z6486,Z1128,Z1128⟩,⟨(R u44 Z2245 44),(R Z7735 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3353⟩,⟨⟨(R u71 Z332 71),(R (R Z5071 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1393 91),Z6900,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u44 Z2461 44),Z3594⟩,⟨⟨(R Z593 u80 80),(R Z5283 u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1666 1),(R Z7038 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2755 117),Z3875⟩,⟨⟨(R u1 Z814 1),(R Z5723 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1949 u46 46),Z7370,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4187 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4307 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5796 u107 107) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1984 7),(R Z7481 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4866 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z6733 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2316 u46 46),Z7810,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3428⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5121 u20 20) u84 84) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),Z6947,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2584,Z3665⟩,⟨⟨Z649,(R Z5371 u90 90),Z649,Z649⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z7197 u80 80),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,Z2825,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4447 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),Z6030,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2021 71),(R Z7591 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3211⟩,⟨⟨Z294,(R Z4941 u90 90),Z294,Z294⟩,⟨(R u57 Z1245 57),(R Z6840 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2377 126),Z3491⟩,⟨⟨Z456,(R (R (R Z5160 u20 20) u84 84) u107 107),Z456,Z456⟩,⟨(R u91 Z1584 91),Z6985,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2655,Z3756⟩,⟨⟨(R Z701 u80 80),Z5535,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u36 Z1828 36),(R (R Z7297 u28 28) u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R u56 Z2902 56) u64 64),Z4091⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4564 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1110,Z6271,Z1110,Z1110⟩,⟨(R u57 Z2095 57),Z7668,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z319 71),(R Z5030 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1375 91),Z6887,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2435,Z3534⟩,⟨⟨Z548,(R Z5225 u106 106),Z548,Z548⟩,⟨Z1633,Z7017,Z1633,Z1633⟩,(R u56 Z2677 56),Z3833⟩,⟨⟨(R u71 Z745 71),(R Z5615 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u117 Z1900 117),Z7340,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2952 121),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4687 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z6527,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2249 44),(R Z7746 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3373⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1439,Z6910,Z1439,Z1439⟩,Z2482,Z3610⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5297,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1694 65),Z7062,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2764 117),Z3879⟩,⟨⟨(R u65 Z840 65),(R Z5741 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1953,Z7385,Z1953,Z1953⟩,(R u57 Z3021 57),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4383 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z5809 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z7510,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3181 62)⟩,⟨⟨Z267,Z4876,Z267,Z267⟩,⟨(R u56 Z1197 56),(R Z6749 u80 80),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2321,Z7830,Z2321,Z2321⟩,Z3449⟩,⟨⟨(R u65 Z418 65),(R (R Z5141 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),Z6964,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2619,Z3674⟩,⟨⟨Z653,(R (R Z5381 u90 90) u106 106),Z653,Z653⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7217 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u117 Z2863 117),Z4023⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4519 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z6094,Z1077,Z1077⟩,⟨(R u56 (R u36 Z2042 36) 56),(R Z7596 u28 28),(R u56 (R u36 Z2042 36) 56),(R u56 (R u36 Z2042 36) 56)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z302 7),Z4971,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),(R Z6846 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2390 126),Z3503⟩,⟨⟨Z477,(R (R (R Z5166 u20 20) u84 84) u114 114),Z477,Z477⟩,⟨Z1589,Z6990,Z1589,Z1589⟩,Z2659,Z3778⟩,⟨⟨Z705,(R Z5544 u106 106),Z705,Z705⟩,⟨(R u44 (R u36 Z1832 36) 44),Z7313,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u57 Z2939 57),Z4119⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4591 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,Z6374,Z1115,Z1115⟩,⟨(R u44 Z2151 44),(R Z7691 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z324 71),Z5056,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1384 91),(R Z6891 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2448 u107 107),Z3564⟩,⟨⟨(R u44 Z555 44),Z5245,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1643,Z7024,Z1643,Z1643⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3860⟩,⟨⟨(R u71 Z751 71),(R Z5624 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1914 117),Z7348,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2961 121),(R (R (R Z4167 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4751 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1145 7),(R Z6562 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7752 u28 28),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3382⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1470 u30 30),(R Z6917 u80 80),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2503 u80 80) u108 108),Z3616⟩,⟨⟨Z621,Z5312,Z621,Z621⟩,⟨(R u65 Z1701 65),Z7093,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u117 Z2770 117) u125 125),Z3883⟩,⟨⟨(R u65 Z849 65),(R (R Z5754 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,Z7396,Z1961,Z1961⟩,(R u121 Z3045 121),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4399 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5855 u114 114),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z7547,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3203 126)⟩,⟨⟨Z285,(R (R Z4914 u20 20) u84 84),Z285,Z285⟩,⟨(R Z1229 u84 84),Z6767,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2332,Z3455⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,(R Z6972 u28 28),Z1557,Z1557⟩,Z2634,Z3713⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5385 u90 90) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z7252 u28 28),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R Z2876 u120 120),(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4532 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),Z6126,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2071,Z7630,Z2071,Z2071⟩,Z3257⟩,⟨⟨(R u7 Z307 7),(R Z5002 u106 106),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1312 u28 28),Z6861,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2404,Z3521⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z5173 u20 20) u84 84),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u91 Z1597 91),(R Z6998 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2663,Z3787⟩,⟨⟨(R u7 Z714 7),(R Z5552 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z7325,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u57 Z2943 57),(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4619 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z6410 u28 28),Z1124,Z1124⟩,⟨(R u44 Z2198 44),Z7705,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3335⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1388 91),Z6895,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2452 u107 107),Z3570⟩,⟨⟨(R u44 Z564 44),(R Z5269 u106 106),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1656 u80 80),Z7030,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u120 120),Z3866⟩,⟨⟨Z779,(R Z5715 u106 106),Z779,Z779⟩,⟨Z1931,(R Z7360 u28 28),Z1931,Z1931⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4762 u20 20) u84 84) u114 114),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u71 Z1158 71),Z6634,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z7761 u28 28),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3388⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z6925,Z1485,Z1485⟩,(R u57 Z2509 57),Z3620⟩,⟨⟨Z629,(R Z5332 u90 90),Z629,Z629⟩,⟨Z1718,(R Z7135 u28 28),Z1718,Z1718⟩,(R u62 (R u56 Z2786 56) 62),Z3974⟩,⟨⟨(R u65 Z856 65),(R (R Z5760 u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1971,(R Z7431 u80 80),Z1971,Z1971⟩,(R u121 (R u91 Z3057 91) 121),(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4280 u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5778 u106 106) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1976,(R (R Z7450 u28 28) u80 80),Z1976,Z1976⟩,Z3119⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4797 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z6713,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7798,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3424⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1497 u125 125),(R (R Z6936 u28 28) u80 80),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 (R u117 Z2551 117) 121),Z3651⟩,⟨⟨Z644,(R Z5365 u90 90),Z644,Z644⟩,⟨(R (R Z1760 u100 100) u106 106),Z7182,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u126 (R u117 Z2806 117) 126),Z3983⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4435 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,Z6002,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z7588 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3208 126)⟩,⟨⟨Z291,Z4929,Z291,Z291⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6808 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2344 u125 125),Z3471⟩,⟨⟨Z446,(R (R (R Z5157 u20 20) u84 84) u107 107),Z446,Z446⟩,⟨Z1581,Z6979,Z1581,Z1581⟩,Z2649,Z3741⟩,⟨⟨Z687,(R (R Z5407 u90 90) u114 114),Z687,Z687⟩,⟨(R u36 Z1825 36),Z7273,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u56 Z2897 56),Z4079⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4556 u106 106) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,Z6245,Z1104,Z1104⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7647 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z5023 u107 107) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1372 91),Z6884,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2427,Z3530⟩,⟨⟨(R Z541 u107 107),(R (R Z5192 u20 20) u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7006,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2668,Z3827⟩,⟨⟨(R u7 Z723 7),(R Z5576 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1894 u53 53),Z7336,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2948 57),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4651 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z6506,Z1129,Z1129⟩,⟨(R u44 Z2246 44),(R Z7741 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3355⟩,⟨⟨(R u71 Z333 71),(R (R Z5072 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1426 91),Z6905,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2463,Z3595⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5286 u114 114),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u1 Z1672 1),(R Z7043 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2757 117),Z3876⟩,⟨⟨(R u1 Z817 1),(R Z5724 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1950 u46 46),Z7377,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3018,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4311 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5800 u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1986 7),(R Z7482 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4868 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z6738 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2318 u46 46),Z7815,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3430⟩,⟨⟨(R u1 Z392 1),(R (R Z5125 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),Z6957,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2585,Z3670⟩,⟨⟨Z650,(R (R (R Z5373 u90 90) u106 106) u107 107),Z650,Z650⟩,⟨Z1791,(R Z7199 u80 80),Z1791,Z1791⟩,(R u56 Z2830 56),(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z6046,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2022 71),(R Z7592 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3231⟩,⟨⟨Z295,(R (R Z4943 u90 90) u107 107),Z295,Z295⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6841 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u126 Z2382 126),Z3498⟩,⟨⟨Z459,(R (R (R Z5163 u20 20) u84 84) u107 107),Z459,Z459⟩,⟨(R u91 Z1585 91),Z6986,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2656,Z3759⟩,⟨⟨(R Z702 u80 80),Z5541,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z7300 u80 80),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R (R u56 Z2904 56) u64 64),Z4095⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4567 u106 106) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R Z6294 u80 80),Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z7673,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z320 71),(R Z5036 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1376 91),Z6888,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2437,Z3545⟩,⟨⟨(R u44 Z550 44),Z5227,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1634,Z7019,Z1634,Z1634⟩,(R u56 (R u36 Z2678 36) 56),Z3854⟩,⟨⟨(R u71 Z746 71),(R Z5616 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u117 Z1903 117),Z7342,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2955 121),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4691 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6539 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z7747 u28 28),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3375⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,Z6911,Z1447,Z1447⟩,Z2488,Z3611⟩,⟨⟨Z599,(R Z5301 u114 114),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z7072 u28 28) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u117 Z2766 117) u125 125),Z3880⟩,⟨⟨(R u65 Z843 65),(R Z5742 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,Z7389,Z1954,Z1954⟩,(R u57 Z3029 57),(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4384 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5816 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1993 7),Z7520,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z268,Z4882,Z268,Z268⟩,⟨(R Z1203 u20 20),(R Z6754 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2325,Z7831,Z2325,Z2325⟩,Z3451⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),Z6965,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2620,Z3675⟩,⟨⟨Z654,(R (R Z5382 u90 90) u107 107),Z654,Z654⟩,⟨(R (R Z1816 u100 100) u107 107),Z7220,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u117 Z2864 117),Z4030⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4523,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z6097,Z1079,Z1079⟩,⟨(R u56 Z2044 56),Z7605,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3245⟩,⟨⟨(R u7 Z304 7),(R Z4973 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z6847 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2394 126),Z3505⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z5170 u20 20) u84 84),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1590 91),(R Z6994 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2660,Z3780⟩,⟨⟨(R u7 Z707 7),(R (R Z5545 u106 106) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z7314,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u57 Z2940 57),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4594 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,Z6382,Z1118,Z1118⟩,⟨(R Z2161 u46 46),(R Z7692 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3319⟩,⟨⟨(R u71 Z325 71),(R (R Z5059 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1385 91),Z6892,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2449 u107 107),Z3566⟩,⟨⟨Z557,(R Z5258 u106 106),Z557,Z557⟩,⟨Z1650,Z7025,Z1650,Z1650⟩,(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),Z3861⟩,⟨⟨Z770,(R (R Z5708 u106 106) u107 107),Z770,Z770⟩,⟨Z1919,Z7350,Z1919,Z1919⟩,(R u121 Z2962 121),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z178,(R (R (R Z4752 u20 20) u84 84) u90 90),Z178,Z178⟩,⟨(R u7 Z1146 7),(R Z6563 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2254 44),(R Z7753 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3384⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1471 u30 30),Z6920,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2505 u80 80) u108 108),Z3617⟩,⟨⟨Z625,(R Z5329 u90 90),Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z7097 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u117 Z2771 117) u125 125),Z3885⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1962,(R Z7409 u80 80),Z1962,Z1962⟩,(R u121 Z3046 121),(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z5868,Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z7555,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3204 126)⟩,⟨⟨Z287,(R (R (R Z4915 u20 20) u84 84) u114 114),Z287,Z287⟩,⟨(R (R Z1230 u84 84) u120 120),Z6773,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2334,Z3456⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u27 27),Z6973,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2635,Z3733⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5388 u90 90) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u36 Z1821 36),(R Z7255 u28 28),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u56 Z2882 56),Z4055⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1100 u30 30),Z6145,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7631,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z308 7),(R (R Z5012 u106 106) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6864,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2407,Z3524⟩,⟨⟨(R Z514 u27 27),(R (R Z5177 u20 20) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1598 91),(R Z6999 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2664,Z3789⟩,⟨⟨(R u7 Z716 7),(R (R Z5553 u107 107) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1837 36),Z7326,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u57 Z2944 57),(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4623,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z6430,Z1125,Z1125⟩,⟨Z2207,Z7713,Z2207,Z2207⟩,Z3341⟩,⟨⟨(R u71 Z329 71),(R (R Z5066 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1390 91),Z6896,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2453 u107 107),Z3589⟩,⟨⟨Z574,(R (R Z5271 u106 106) u114 114),Z574,Z574⟩,⟨(R Z1657 u80 80),Z7034,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u117 Z2746 117),Z3868⟩,⟨⟨Z780,(R Z5716 u106 106),Z780,Z780⟩,⟨Z1937,(R Z7361 u28 28),Z1937,Z1937⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4775 u107 107),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1161 71),Z6646,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2258 44),(R Z7762 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3390⟩,⟨⟨(R u71 Z363 71),(R (R Z5108 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,Z6926,Z1487,Z1487⟩,(R u57 Z2515 57),Z3644⟩,⟨⟨Z631,(R Z5338 u90 90),Z631,Z631⟩,⟨(R u36 Z1724 36),Z7145,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u62 (R u56 Z2787 56) 62),Z3975⟩,⟨⟨Z864,(R (R Z5762 u106 106) u114 114),Z864,Z864⟩,⟨Z1972,(R Z7439 u80 80),Z1972,Z1972⟩,(R u121 (R u91 Z3059 91) 121),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4283 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5781 u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1977,(R (R Z7451 u28 28) u80 80),Z1977,Z1977⟩,(R Z3120 u108 108)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4859 u106 106) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6721 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z7800,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R Z386 u80 80),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1498 u125 125),(R Z6939 u80 80),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2581,Z3661⟩,⟨⟨Z646,(R Z5366 u90 90),Z646,Z646⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R Z7192 u28 28) u80 80),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,(R u126 (R u117 Z2807 117) 126),Z3995⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z6010,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2018 71),(R Z7589 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z292,Z4935,Z292,Z292⟩,⟨Z1235,Z6811,Z1235,Z1235⟩,(R Z2345 u125 125),Z3472⟩,⟨⟨Z452,(R (R (R Z5158 u20 20) u84 84) u107 107),Z452,Z452⟩,⟨Z1582,Z6980,Z1582,Z1582⟩,Z2651,Z3752⟩,⟨⟨(R Z699 u80 80),(R Z5410 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7275,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R (R u56 Z2899 56) u64 64),(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4559 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z6247,Z1105,Z1105⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7649 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z317 7),(R Z5024 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1373 91),Z6885,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2429,Z3531⟩,⟨⟨Z546,(R Z5201 u90 90),Z546,Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7009,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 Z2671 56),Z3829⟩,⟨⟨(R u7 Z725 7),Z5586,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1895 u53 53),Z7337,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z2949 121),(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4667,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z6514,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7743 u28 28),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3357⟩,⟨⟨Z334,(R (R (R Z5074 u20 20) u84 84) u90 90),Z334,Z334⟩,⟨(R u91 Z1427 91),(R Z6907 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u44 Z2472 44),Z3596⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5292 u114 114),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1689 65),Z7046,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2758 117),Z3877⟩,⟨⟨(R u1 Z823 1),(R Z5732 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z7378,Z1951,Z1951⟩,(R u57 Z3019 57),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4371,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5801 u107 107),Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z7486 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4869 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z6740,Z1182,Z1182⟩,⟨(R Z2319 u46 46),Z7824,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3443⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1536 126),Z6959,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2586,Z3671⟩,⟨⟨Z651,(R (R (R Z5376 u90 90) u106 106) u114 114),Z651,Z651⟩,⟨(R (R Z1813 u100 100) u107 107),Z7208,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z2851 u53 53),(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z6074,Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R Z7594 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3232 u64 64)⟩,⟨⟨Z296,(R Z4950 u90 90),Z296,Z296⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6843 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u126 Z2384 126),Z3500⟩,⟨⟨Z460,(R (R (R Z5164 u20 20) u84 84) u107 107),Z460,Z460⟩,⟨(R u91 Z1586 91),Z6987,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2657,Z3763⟩,⟨⟨Z703,(R (R Z5542 u106 106) u107 107),Z703,Z703⟩,⟨(R u36 Z1830 36),(R Z7301 u80 80),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u57 Z2936 57),(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4583 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,(R Z6325 u80 80),Z1113,Z1113⟩,⟨(R u121 Z2128 121),(R Z7689 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z321 71),Z5040,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1377 91),Z6889,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2441,Z3547⟩,⟨⟨Z551,Z5233,Z551,Z551⟩,⟨Z1637,Z7020,Z1637,Z1637⟩,(R u56 (R u36 Z2683 36) 56),Z3858⟩,⟨⟨(R u71 Z748 71),(R Z5617 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1905 117),(R Z7343 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2956 121),(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4731,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6549 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z7749 u28 28),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3376⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,Z6914,Z1461,Z1461⟩,(R Z2501 u108 108),Z3613⟩,⟨⟨Z609,(R Z5302 u114 114),Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z7075 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u117 Z2767 117) u125 125),Z3881⟩,⟨⟨(R u65 Z845 65),Z5745,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1956,Z7390,Z1956,Z1956⟩,(R u57 Z3030 57),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4387 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z5842 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1995 7),(R Z7526 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z269,Z4888,Z269,Z269⟩,⟨Z1210,Z6756,Z1210,Z1210⟩,⟨Z2328,Z7846,Z2328,Z2328⟩,Z3452⟩,⟨⟨(R u65 Z424 65),(R (R Z5143 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z6969,Z1553,Z1553⟩,Z2623,Z3677⟩,⟨⟨Z657,(R (R Z5383 u90 90) u107 107),Z657,Z657⟩,⟨(R Z1817 u107 107),Z7241,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u117 Z2865 117),Z4042⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4527,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z6099,Z1082,Z1082⟩,⟨(R u56 (R u36 Z2047 36) 56),Z7613,(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,Z3254⟩,⟨⟨(R u7 Z305 7),Z4977,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6856,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2401,Z3506⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5171 u20 20) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1591 91),(R Z6995 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2661,Z3782⟩,⟨⟨(R u7 Z710 7),(R Z5549 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1834 36),Z7320,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u57 Z2941 57),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4595 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z6394,Z1119,Z1119⟩,⟨(R u44 Z2194 44),(R Z7695 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3326⟩,⟨⟨(R u71 Z326 71),(R (R Z5062 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1386 91),Z6893,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R Z2450 u107 107),Z3568⟩,⟨⟨(R u44 Z559 44),(R Z5262 u114 114),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1653 u80 80),Z7026,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R (R Z2716 u84 84) u100 100) u114 114),Z3862⟩,⟨⟨Z774,(R (R Z5711 u106 106) u114 114),Z774,Z774⟩,⟨Z1924,(R Z7356 u28 28),Z1924,Z1924⟩,(R u121 Z2963 121),(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z4758 u20 20) u84 84) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),Z6602,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2255 44),(R Z7757 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3385⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1472 u30 30),(R Z6922 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2506 u80 80) u108 108),Z3618⟩,⟨⟨Z626,(R (R Z5330 u90 90) u106 106),Z626,Z626⟩,⟨(R u65 Z1704 65),(R Z7130 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2772,Z3886⟩,⟨⟨(R u65 Z853 65),(R (R Z5756 u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,(R (R Z7413 u28 28) u80 80),Z1963,Z1963⟩,(R u121 (R u91 Z3048 91) 121),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4419,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u53 53),Z5974,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2010 71),Z7559,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3205 126)⟩,⟨⟨Z288,(R (R Z4919 u20 20) u84 84),Z288,Z288⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6783 u28 28) u80 80),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2336,Z3458⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1578 u27 27),Z6975,(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2642,Z3735⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5389 u90 90) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u36 Z1822 36),Z7258,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u56 Z2884 56),(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4551,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z6163,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2078 u100 100),Z7636,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z309 7),(R Z5014 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1368 91),Z6867,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2413,Z3525⟩,⟨⟨Z515,(R (R (R Z5181 u20 20) u84 84) u114 114),Z515,Z515⟩,⟨Z1603,Z7002,Z1603,Z1603⟩,Z2665,Z3823⟩,⟨⟨(R u7 Z719 7),(R Z5557 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7332,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u57 Z2945 57),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4627 u114 114),Z88,Z88⟩,⟨Z1126,Z6442,Z1126,Z1126⟩,⟨(R u44 Z2243 44),Z7715,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3351⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1391 91),Z6898,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2454,Z3591⟩,⟨⟨Z580,(R Z5275 u106 106),Z580,Z580⟩,⟨(R Z1658 u80 80),Z7035,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u117 Z2748 117),Z3873⟩,⟨⟨Z783,(R Z5718 u107 107),Z783,Z783⟩,⟨(R Z1945 u46 46),Z7364,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4778 u114 114),Z194,Z194⟩,⟨(R u71 Z1163 71),Z6682,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z7766 u28 28),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3413⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5109 u20 20) u84 84) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1490,Z6929,Z1490,Z1490⟩,(R u121 (R u117 Z2544 117) 121),Z3645⟩,⟨⟨Z632,(R Z5350 u90 90),Z632,Z632⟩,⟨(R u36 Z1726 36),Z7170,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u62 Z2789 62),(R (R Z3978 u20 20) u84 84)⟩,⟨⟨Z882,(R (R Z5768 u106 106) u114 114),Z882,Z882⟩,⟨Z1973,(R (R Z7446 u28 28) u80 80),Z1973,Z1973⟩,Z3071,(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4291 u90 90) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5788 u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1981 7),(R Z7461 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4861 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z6731,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z7801,Z2310,Z2310⟩,Z3427⟩,⟨⟨Z387,(R (R Z5120 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1499 u125 125),(R Z6940 u80 80),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2582,Z3663⟩,⟨⟨Z647,(R (R Z5367 u90 90) u114 114),Z647,Z647⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z7195 u80 80),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u126 Z2818 126),Z3999⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z6022,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2019 71),(R Z7590 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z293,Z4936,Z293,Z293⟩,⟨(R u57 Z1242 57),(R Z6829 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2346 u125 125),Z3489⟩,⟨⟨Z453,(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),Z453,Z453⟩,⟨Z1583,Z6981,Z1583,Z1583⟩,Z2652,Z3754⟩,⟨⟨(R Z700 u80 80),(R Z5532 u106 106),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z7295 u80 80),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R (R u56 Z2900 56) u64 64),(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4563 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z6269,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z7650 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z318 71),(R Z5027 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1374 91),(R Z6886 u80 80),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2430,Z3533⟩,⟨⟨Z547,(R Z5206 u90 90),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7016,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 (R u36 Z2672 36) 56),Z3830⟩,⟨⟨(R u71 Z742 71),(R (R Z5611 u106 106) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1897 u53 53),Z7338,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2951 121),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4671,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z6526,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2248 44),(R Z7745 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3372⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1430 91),Z6908,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2478 u46 46) u64 64),Z3609⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5296,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),(R Z7058 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2761 117),Z3878⟩,⟨⟨(R u1 Z828 1),Z5736,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1952,Z7383,Z1952,Z1952⟩,(R u57 Z3020 57),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4379,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5806 u107 107) u114 114),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1990 7),(R Z7491 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z247,(R Z4875 u107 107),Z247,Z247⟩,⟨(R u56 Z1191 56),Z6741,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2320 u46 46),Z7825,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3445⟩,⟨⟨(R u65 Z415 65),(R (R Z5140 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),(R Z6961 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2613,Z3672⟩,⟨⟨Z652,(R (R Z5380 u90 90) u106 106),Z652,Z652⟩,⟨(R Z1814 u100 100),Z7213,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u117 Z2862 117),Z4022⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4515 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z6079,Z1076,Z1076⟩,⟨Z2030,(R Z7595 u28 28),Z2030,Z2030⟩,(R Z3233 u64 64)⟩,⟨⟨Z297,Z4968,Z297,Z297⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6845 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u126 Z2388 126),Z3501⟩,⟨⟨Z462,(R (R Z5165 u20 20) u84 84),Z462,Z462⟩,⟨Z1588,Z6989,Z1588,Z1588⟩,Z2658,Z3776⟩,⟨⟨(R Z704 u80 80),(R Z5543 u106 106),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u36 Z1831 36),(R Z7302 u80 80),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2938 57),Z4115⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4587 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z6359,Z1114,Z1114⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7690 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z322 71),(R Z5046 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1378 91),Z6890,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2443,Z3550⟩,⟨⟨(R u44 Z553 44),Z5234,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1641,Z7021,Z1641,Z1641⟩,(R (R (R Z2713 u100 100) u114 114) u120 120),Z3859⟩,⟨⟨(R u71 Z749 71),(R (R Z5619 u107 107) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u117 Z1911 117),Z7347,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2957 121),(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z4749,Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z6551 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2252 44),(R Z7751 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3378⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1469 u30 30),Z6916,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2502 u80 80) u108 108),Z3615⟩,⟨⟨Z615,Z5305,Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z7077 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u117 Z2769 117) u125 125),Z3882⟩,⟨⟨(R u65 Z847 65),Z5752,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,Z7391,Z1957,Z1957⟩,(R u57 Z3032 57),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4391,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z5852,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R Z7529 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3202 126)⟩,⟨⟨Z270,(R Z4893 u114 114),Z270,Z270⟩,⟨Z1222,Z6757,Z1222,Z1222⟩,⟨Z2330,Z7852,Z2330,Z2330⟩,Z3454⟩,⟨⟨(R u65 Z427 65),(R (R Z5146 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1555,Z6970,Z1555,Z1555⟩,Z2632,Z3679⟩,⟨⟨Z663,(R (R (R Z5384 u90 90) u107 107) u114 114),Z663,Z663⟩,⟨(R u36 Z1819 36),(R Z7250 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u117 Z2866 117),Z4046⟩⟩,⟨⟨⟨Z35,(R Z4531 u114 114),Z35,Z35⟩,⟨Z1088,Z6114,Z1088,Z1088⟩,⟨Z2058,Z7615,Z2058,Z2058⟩,Z3255⟩,⟨⟨(R u7 Z306 7),Z4989,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6858,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2402,Z3519⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5172 u20 20) u84 84) u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1592 91),(R Z6996 u28 28),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2662,Z3784⟩,⟨⟨(R u7 Z713 7),(R Z5550 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z7322 u28 28),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u57 Z2942 57),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4596 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,Z6398,Z1123,Z1123⟩,⟨(R u44 Z2196 44),Z7698,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3333⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1387 91),Z6894,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2451,Z3569⟩,⟨⟨(R u44 Z561 44),Z5267,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1655 u80 80),Z7028,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),Z3864⟩,⟨⟨Z777,(R Z5712 u106 106),Z777,Z777⟩,⟨Z1928,(R Z7357 u28 28),Z1928,Z1928⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4759 u20 20) u84 84) u107 107),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1149 7),Z6622,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7760 u28 28),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3386⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1476,Z6923,Z1476,Z1476⟩,Z2507,Z3619⟩,⟨⟨Z628,(R (R Z5331 u90 90) u107 107),Z628,Z628⟩,⟨Z1712,(R Z7132 u28 28),Z1712,Z1712⟩,(R u62 (R u56 Z2783 56) 62),Z3898⟩,⟨⟨(R u65 Z854 65),(R (R Z5759 u106 106) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,(R (R Z7424 u28 28) u80 80),Z1966,Z1966⟩,(R u121 Z3055 121),Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u53 53),Z5986,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),(R Z7568 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3206 126)⟩,⟨⟨Z289,(R (R Z4920 u20 20) u84 84),Z289,Z289⟩,⟨(R Z1232 u120 120),(R Z6786 u80 80),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2339,Z3469⟩,⟨⟨Z436,(R (R (R Z5155 u20 20) u84 84) u106 106),Z436,Z436⟩,⟨(R Z1579 u27 27),Z6976,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2645,Z3738⟩,⟨⟨Z683,(R (R Z5391 u90 90) u114 114),Z683,Z683⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7265,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u56 Z2885 56),Z4067⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4554 u106 106) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),Z6206,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7641,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z314 7),(R Z5019 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1369 91),Z6875,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2415,Z3527⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5182 u20 20) u84 84) u114 114),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1606,Z7003,Z1606,Z1606⟩,Z2666,Z3824⟩,⟨⟨(R u7 Z720 7),(R Z5560 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z7333 u28 28),Z1871,Z1871⟩,(R u57 Z2946 57),(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4643,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,Z6471,Z1127,Z1127⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7730,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3352⟩,⟨⟨(R u71 Z331 71),(R (R Z5068 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1392 91),Z6899,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u44 Z2459 44),Z3593⟩,⟨⟨Z586,(R Z5276 u106 106),Z586,Z586⟩,⟨(R u1 Z1663 1),Z7036,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2749 117),Z3874⟩,⟨⟨Z784,(R (R Z5719 u107 107) u114 114),Z784,Z784⟩,⟨(R Z1948 u46 46),Z7365,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z6686,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7768 u28 28),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3415⟩,⟨⟨(R u71 Z366 71),(R (R Z5113 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1495 u125 125),Z6931,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 Z2547 121),Z3647⟩,⟨⟨Z635,(R (R Z5363 u90 90) u106 106),Z635,Z635⟩,⟨Z1729,Z7176,Z1729,Z1729⟩,(R u62 Z2790 62),(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R Z5772 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1974,(R (R Z7447 u28 28) u80 80),Z1974,Z1974⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4275 u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20567 ok20567)
