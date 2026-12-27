import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s14205 : Store4 := (node (node (node (node (node (lf 1204357) (lf 864795044787617948) (lf 2007219) (lf 1130525562327777302)) (node (lf 1237015) (lf 1026937276696404162) (lf 3383707) (lf 16845979752)) (node (lf 12013854883) (lf 12544308436063486623764) (lf 3473789) (lf 747678908983590932)) (node (lf 4228243495) (lf 15504007363) (lf 9371810780636921724982) (lf 891820485338775620))) (node (node (lf 11074183301) (lf 140200686117023) (lf 2007269) (lf 1130500274499485732)) (node (lf 102814874558611) (lf 1646665) (lf 3309887) (lf 675614717875765256)) (node (lf 127005875364007) (lf 66526963769417) (lf 136350985551916) (lf 999881587628425238)) (node (lf 11215908654132681342992) (lf 57731273252903) (lf 8486457146985404858440) (lf 11215908654132681342992))) (node (node (lf 11543879812) (lf 21475369022) (lf 1693419988130267224) (lf 1130500274902138922)) (node (lf 4228112411) (lf 13490495625) (lf 3359067) (lf 855785093397463048)) (node (lf 1333122666856742920) (lf 23220437018) (lf 126456722931776) (lf 792724800862027814)) (node (lf 65425170161703) (lf 8121032807) (lf 139653412798566) (lf 65425170161703))) (node (node (lf 14161191059) (lf 13624729795) (lf 1810621) (lf 138004682702958)) (node (lf 15100797085) (lf 13893198023) (lf 3285391) (lf 6272559594774731063308)) (node (lf 97318390292645) (lf 1843297) (lf 2031736) (lf 8781650069469870669862)) (node (lf 12886417590) (lf 17114718439) (lf 1130534357481406472) (lf 12886417590)))) (node (node (node (lf 1597587) (lf 69823350956087) (lf 2023603) (lf 1130496975293464602)) (node (lf 12215050386) (lf 1630279) (lf 3260687) (lf 1130534363252768862)) (node (lf 8338730055520019054755) (lf 9003002018649834406084) (lf 3383707) (lf 7969849205141493235732)) (node (lf 11879702695) (lf 13134604255219359170628) (lf 9371981917422762115126) (lf 999907975907491910))) (node (node (lf 139273) (lf 140200551866543) (lf 8121147447) (lf 1103500666968145956)) (node (lf 102265185853586) (lf 57730333745223) (lf 3440961) (lf 828752500516749320)) (node (lf 126456052433063) (lf 123709622493385) (lf 9371783753541599313964) (lf 7969741127546529169444)) (node (lf 105564995961004) (lf 127008828350631) (lf 9371954905720602493000) (lf 105564995961004))) (node (node (lf 1695919) (lf 12953575609) (lf 1121531563521802424) (lf 138002266669098)) (node (lf 6375858207) (lf 1663170) (lf 3490139) (lf 7305793433487435923464)) (node (lf 102816082665643) (lf 14832803997) (lf 125357748158536) (lf 111063023796262)) (node (lf 101717107859607) (lf 7047258185) (lf 1130480481410842632) (lf 101717107859607))) (node (node (lf 12013756563) (lf 8338874188302428700867) (lf 1720444884563640382) (lf 1130525565012131902)) (node (lf 15033680028) (lf 16040714439) (lf 3359091) (lf 7231790286609372577804)) (node (lf 130303739076749) (lf 15101321433) (lf 139653010145376) (lf 1071957878195994672)) (node (lf 34638576050203) (lf 17114718383) (lf 138001058463756) (lf 34638576050203)))) (node (node (node (lf 2483200005) (lf 96114251527134608588390430) (lf 1859795) (lf 1130511268944838682)) (node (lf 5972877333) (lf 1468229558850871362) (lf 3326231) (lf 828743704423596040)) (node (lf 125905692565637) (lf 9003002018649834291348) (lf 1277980) (lf 7969732112650693017622)) (node (lf 12819226795) (lf 1099008066820260036) (lf 7822320309438543102010) (lf 12819226795))) (node (node (lf 13422895236) (lf 7084410014100092207262) (lf 16712130791) (lf 1130500274633703462)) (node (lf 10537312397) (lf 48933166948361) (lf 3195205) (lf 7969741112153366380552)) (node (lf 7046750245) (lf 1117015867454554312) (lf 136350985551916) (lf 855785095276511268)) (node (lf 12282388627) (lf 1108016365720846502) (lf 136353669906516) (lf 12282388627))) (node (node (lf 3288473609) (lf 12953526449) (lf 3113076) (lf 1130507971886301232)) (node (lf 1826975) (lf 1695823) (lf 3514795) (lf 891787499989942280)) (node (lf 102266125508770) (lf 8523604047) (lf 1736788) (lf 1071957877524906022)) (node (lf 105015642742935) (lf 199018987405354) (lf 134702523547656) (lf 105015642742935))) (node (node (lf 5704491029) (lf 97926681115941660810297348) (lf 1148555360443678942) (lf 1130525565414785092)) (node (lf 1335331) (lf 1843401) (lf 3424633) (lf 8781316788803793485836)) (node (lf 8707709976289488486540) (lf 1843417) (lf 136354877866086) (lf 104465953521726)) (node (lf 9224218816401005428890) (lf 15973843120) (lf 134702523645972) (lf 9224218816401005428890)))) (node (node (node (lf 13221568645) (lf 106115691372719) (lf 991349) (lf 137999044902938)) (node (lf 3959660571) (lf 1035941177416278210) (lf 3391789) (lf 666607518621007880)) (node (lf 125355399856260) (lf 6510288981) (lf 8486403079600620503068) (lf 7969786155846221561878)) (node (lf 16040583343) (lf 1099008066820014244) (lf 9150620990736868098106) (lf 16040583343))) (node (node (lf 9887652997286160605188) (lf 9371810785588483047582) (lf 16577781943) (lf 1130512369261789222)) (node (lf 14832345229) (lf 119310502125765) (lf 3457357) (lf 828759097586614280)) (node (lf 3288637449) (lf 136354476007624) (lf 1523770) (lf 972867686445547556)) (node (lf 1499191) (lf 9076870067985174806694) (lf 136354475212896) (lf 1499191))) (node (node (lf 1812127763) (lf 13356277955) (lf 2007277) (lf 138001461477438)) (node (lf 12819095703) (lf 1695947) (lf 3359079) (lf 5534689831825006821388)) (node (lf 26941055131661) (lf 139653010940062) (lf 139652204838996) (lf 8191246172719034187814)) (node (lf 9076626847213796245654) (lf 15906676909) (lf 138002266390536) (lf 9076626847213796245654))) (node (node (lf 954848892909928580) (lf 125908377215173) (lf 9408965512754617893054) (lf 1130525565549002822)) (node (lf 11476967587) (lf 14295916691) (lf 3219847) (lf 828744804740546580)) (node (lf 3288719403) (lf 843875) (lf 9150422830154240180278) (lf 999917876880851032)) (node (lf 12685107357) (lf 13651122103079349665842) (lf 134702523662358) (lf 12685107357))))) (node (node (node (node (lf 1335429) (lf 1564735) (lf 2056439) (lf 1130534358420930582)) (node (lf 1252030385236402194) (lf 954873085387358340) (lf 3195149) (lf 138004682850414)) (node (lf 15235080355) (lf 119311307530437) (lf 3506557) (lf 7969786154746709934100)) (node (lf 7449468967) (lf 15504007331) (lf 126456051843126) (lf 111063828594756))) (node (node (lf 13221666949) (lf 105015911309487) (lf 2007253) (lf 134702523777060)) (node (lf 102815008776339) (lf 48933166964805) (lf 3350935) (lf 828747002958528520)) (node (lf 100067236438178) (lf 6510288969) (lf 9371765739143089799212) (lf 972878684917268506)) (node (lf 11879702701) (lf 61029808136231) (lf 9371900862525073948744) (lf 11879702701))) (node (node (lf 1216014783430770704) (lf 21475369008) (lf 136905775325369) (lf 138001058709546)) (node (lf 6375596059) (lf 14564270217) (lf 3391835) (lf 972878683709308936)) (node (lf 1400875) (lf 23220338714) (lf 136352327729216) (lf 855785095410728998)) (node (lf 65425170161687) (lf 7047274569) (lf 139654620758136) (lf 65425170161687))) (node (node (lf 10403111059) (lf 14161600707) (lf 1126034063100707004) (lf 1130511271360757822)) (node (lf 15101075615) (lf 14966972619) (lf 3309935) (lf 6493920523659648335884)) (node (lf 103915728511141) (lf 193520556818520) (lf 2080894) (lf 972878685991010346)) (node (lf 136352328261814) (lf 16040911055) (lf 1103463281961631756) (lf 136352328261814)))) (node (node (node (lf 1597603) (lf 69823216705591) (lf 2056419) (lf 1130500273828397082)) (node (lf 12215107735) (lf 1468216364308684866) (lf 3293455) (lf 5460866824533992112136)) (node (lf 1351717) (lf 9003002018649834406036) (lf 3408255) (lf 111060607369236)) (node (lf 12819243183) (lf 13134604255219359170596) (lf 9372062982216054931510) (lf 8781650087062056714310))) (node (node (lf 598025) (lf 140200551866527) (lf 8523800679) (lf 1130525563267301412)) (node (lf 1286173) (lf 48933166964745) (lf 3506497) (lf 738665112659066888)) (node (lf 1035927981531652258) (lf 136904298930389) (lf 109962706092076) (lf 747687705076613156)) (node (lf 1466419) (lf 131407143297191) (lf 9150620998433449492552) (lf 1466419))) (node (node (lf 13825851550) (lf 12953575601) (lf 136905573990584) (lf 1130525563669954602)) (node (lf 1302683) (lf 13826089154) (lf 3318163) (lf 7969876220142187741192)) (node (lf 837765199746654370) (lf 123160135106716) (lf 126457259802696) (lf 972878685722574886)) (node (lf 135802102669479) (lf 8121032777) (lf 1130493675550572552) (lf 135802102669479))) (node (node (lf 14161240211) (lf 1613893) (lf 1720444884563509310) (lf 138001460822078)) (node (lf 123158188507292) (lf 16040845519) (lf 3424627) (lf 7305577262904345001996)) (node (lf 6936768500368374268044) (lf 1843423) (lf 126459138850916) (lf 972874283515314224)) (node (lf 9224227824150620029098) (lf 1144045712428351662) (lf 138002266423308) (lf 9224227824150620029098)))) (node (node (node (lf 9463472261) (lf 96114251522628260181950494) (lf 1859763) (lf 1130512368456482842)) (node (lf 5972877321) (lf 127007083520195) (lf 3293467) (lf 7010429355525432049672)) (node (lf 94569074278532) (lf 1777753) (lf 125354795368476) (lf 828753600967917590)) (node (lf 16040452267) (lf 1099008066820260004) (lf 8486403096093294919738) (lf 16040452267))) (node (node (lf 1638537) (lf 9371810785588751548590) (lf 16712130743) (lf 134702523793446)) (node (lf 12684861589) (lf 57729259970569) (lf 3211591) (lf 8191102041038283653128)) (node (lf 3288653833) (lf 123159866671304) (lf 9150620983040286703660) (lf 101166076461092)) (node (lf 12550824099) (lf 1071983720075411622) (lf 8486511196778003169364) (lf 12550824099))) (node (node (lf 1204243) (lf 869299194305118384) (lf 2056429) (lf 138002266718256)) (node (lf 10671579287) (lf 6375989319) (lf 3375461) (lf 111059802062856)) (node (lf 102266259726498) (lf 140202833862815) (lf 125358553464916) (lf 7969849215037097885734)) (node (lf 7010591510958326464662) (lf 24294211626) (lf 138001058430984) (lf 7010591510958326464662))) (node (node (lf 117108525670547) (lf 117111478853827) (lf 1148555360443678910) (lf 134703328591940)) (node (lf 2885984291) (lf 15034073288) (lf 3449251) (lf 828753600296828940)) (node (lf 8707709974640019669132) (lf 1859683) (lf 139654620758136) (lf 972886383511928902)) (node (lf 9224227823600260169882) (lf 974965) (lf 138002266488852) (lf 9224227823600260169882)))) (node (node (node (lf 10000375941) (lf 106115691372703) (lf 958565) (lf 1130534358689366042)) (node (lf 10404224882845128286226) (lf 126457260597442) (lf 3457325) (lf 6124994647185017716744)) (node (lf 125355869642884) (lf 66526426865737) (lf 136349911810076) (lf 972878684648833046)) (node (lf 8781505959783715651750) (lf 1892455) (lf 9372062984415078187066) (lf 8781505959783715651750))) (node (node (lf 95118293049477) (lf 9371806279240076607646) (lf 2039929) (lf 138002266636326)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 3490125) (lf 7969786148149640167432)) (node (lf 7046832165) (lf 1117015867454554312) (lf 136351925076026) (lf 828759099599880230)) (node (lf 34638307680295) (lf 57731273498697) (lf 126459138850916) (lf 34638307680295))) (node (node (lf 10134659219) (lf 13624713411) (lf 2007229) (lf 16845979832)) (node (lf 14966579351) (lf 1695943) (lf 3391851) (lf 5682263784414951669772)) (node (lf 24741897609229) (lf 1144037465621381278) (lf 1835104) (lf 972868785957175334)) (node (lf 9076653869361651826838) (lf 1957999) (lf 1103500665089097736) (lf 9076653869361651826838))) (node (node (lf 116558702747794) (lf 117111478853765) (lf 3318163) (lf 1130534361642156102)) (node (lf 12013838499) (lf 116562394103954) (lf 3375485) (lf 6494001592850987663380)) (node (lf 4228259887) (lf 15504023779) (lf 9371783759039157452854) (lf 118759604682840)) (node (lf 12953559213) (lf 2023669) (lf 138001058545686) (lf 12953559213))))) (node (node (node (node (lf 1597573) (lf 35738356244535) (lf 2023651) (lf 1130493676758532122)) (node (lf 100615985488019) (lf 1026930679425286276) (lf 3211535) (lf 134704670769240)) (node (lf 12013887651) (lf 119311307530389) (lf 3539325) (lf 792714905257377812)) (node (lf 7449600047) (lf 1035953273856082082) (lf 136351656640566) (lf 972885278631592004))) (node (node (lf 13221798021) (lf 105015911309471) (lf 8523817079) (lf 138001058660388)) (node (lf 86871888846994) (lf 57729259987013) (lf 3375425) (lf 6125057697579801018376)) (node (lf 126455515504802) (lf 8120967257) (lf 7379535393577343860780) (lf 6494001601647080685604)) (node (lf 12953460911) (lf 108203214782563847118798886) (lf 123158724870216) (lf 12953460911))) (node (node (lf 1433759) (lf 12953575613) (lf 136905708437720) (lf 1130507971483648042)) (node (lf 4228112407) (lf 13826089154) (lf 3440987) (lf 101164197412872)) (node (lf 3959791659) (lf 15101305045) (lf 116561655005256) (lf 882806693175001126)) (node (lf 101717107957927) (lf 66527500738633) (lf 9372063005305799114848) (lf 101717107957927))) (node (node (lf 12013723795) (lf 15235342531) (lf 69826438225983) (lf 1130512370872401982)) (node (lf 15101075613) (lf 16040714443) (lf 3342703) (lf 828743704692031500)) (node (lf 97318390243469) (lf 193520556818520) (lf 126458870415456) (lf 855785096081817648)) (node (lf 16644513974) (lf 16040911023) (lf 1130484879725854732) (lf 16644513974)))) (node (node (node (lf 106663500726404) (lf 96111964126363120197550110) (lf 2056403) (lf 138001058578458)) (node (lf 100066162565266) (lf 12027736546106405347394) (lf 3326223) (lf 6124985639985762959368)) (node (lf 6778363941) (lf 9002984002601856041108) (lf 3506559) (lf 972858890352525332)) (node (lf 16040468655) (lf 125909316706469) (lf 105565599039546) (lf 1071978764487688286))) (node (node (lf 1122436) (lf 140200551833775) (lf 7986798647) (lf 1130534359360454692)) (node (lf 10537361549) (lf 57729259986953) (lf 3522881) (lf 6494001586253917896712)) (node (lf 3288653861) (lf 136903762026697) (lf 8486403088396713525292) (lf 828759099465662500)) (node (lf 12550856883) (lf 135805189808295) (lf 9372062992111659581512) (lf 12550856883))) (node (node (lf 1140957193) (lf 12953559225) (lf 2089211) (lf 1130534359763107882)) (node (lf 1302679) (lf 2719812) (lf 3408225) (lf 882780300735184904)) (node (lf 95669055742114) (lf 1826911) (lf 136352864600136) (lf 999900283486847014)) (node (lf 105015642841255) (lf 7449894955) (lf 1130496974085505032) (lf 105015642841255))) (node (node (lf 7748434236364146507923) (lf 6778593349) (lf 140204310388959) (lf 1130534361105285182)) (node (lf 15033958558) (lf 1695945) (lf 3252619) (lf 8191020978444014092300)) (node (lf 8707709976289488486564) (lf 15101305049) (lf 136354743648356) (lf 891817192172601406)) (node (lf 9224227824150620029082) (lf 1958065) (lf 1130534357749841932) (lf 9224227824150620029082)))) (node (node (node (lf 10000343173) (lf 106115691405495) (lf 1728691) (lf 138002266538010)) (node (lf 5972860937) (lf 127007486189767) (lf 3408169) (lf 7231790284410349322248)) (node (lf 125355869642914) (lf 53332287332425) (lf 136349911810076) (lf 7969741119849947774998)) (node (lf 12819226791) (lf 1099004218327990436) (lf 8265096210403906191418) (lf 12819226791))) (node (node (lf 13422895236) (lf 9371810785588751548574) (lf 17114783975) (lf 138001058676774)) (node (lf 14832345237) (lf 57730333745161) (lf 3227975) (lf 747672311913824264)) (node (lf 7046832167) (lf 136354476007636) (lf 1490998) (lf 1071957877390688292)) (node (lf 12550824083) (lf 1108012517094375590) (lf 9371954912317672259668) (lf 12550824083))) (node (node (lf 1543675923) (lf 1597507) (lf 2056413) (lf 1103500667773452336)) (node (lf 12819095707) (lf 7449731143) (lf 3391845) (lf 972852293282758664)) (node (lf 1417261) (lf 139653010940110) (lf 126458065109076) (lf 855775195645329446)) (node (lf 9076653869361651925158) (lf 1941733) (lf 1130507969201946632) (lf 9076653869361651925158))) (node (node (lf 117108525670533) (lf 125907571876035) (lf 1148555360443547838) (lf 1130534361507938372)) (node (lf 2886000675) (lf 696403) (lf 3506553) (lf 6051207677487115059220)) (node (lf 8707709976289488437388) (lf 6913040483) (lf 102266795671606) (lf 108864000032838)) (node (lf 12953559227) (lf 974931) (lf 1130534358286712852) (lf 12953559227)))) (node (node (node (lf 11074117765) (lf 140200686117047) (lf 958549) (lf 1130494776941264932)) (node (lf 87421711769747) (lf 126457663258823) (lf 3309873) (lf 6493929528659879837704)) (node (lf 6912663591) (lf 5973385289) (lf 116559775957036) (lf 891795196571336726)) (node (lf 1450033) (lf 61029942616135) (lf 136352327729216) (lf 1450033))) (node (node (lf 94568470126724) (lf 1581121) (lf 1693419988264583272) (lf 1130525563401519142)) (node (lf 1302559) (lf 13490512009) (lf 3424597) (lf 8191147077034557440008)) (node (lf 7046733833) (lf 6376022043) (lf 109964048269376) (lf 7969786164642314584102)) (node (lf 34638307680279) (lf 7047274597) (lf 139653278580836) (lf 34638307680279))) (node (node (lf 10403094675) (lf 14161584323) (lf 1941725) (lf 134704671424600)) (node (lf 14966841503) (lf 1827023) (lf 3441003) (lf 6051198665889813790732)) (node (lf 26941055082509) (lf 1144037465621381278) (lf 1867876) (lf 8781623047872106397734)) (node (lf 9076653868811560468630) (lf 8523735143) (lf 1130522262853320712) (lf 9076653868811560468630))) (node (node (lf 116558232961156) (lf 125907571875973) (lf 3350935) (lf 122059347632222)) (node (lf 15235063971) (lf 48933972254741) (lf 3391869) (lf 828753600833699860)) (node (lf 4228243499) (lf 15369789635) (lf 8265006136212335362102) (lf 130854232637544)) (node (lf 12953559197) (lf 2056437) (lf 1130507970141470742) (lf 12953559197))))) (node (node (node (node (lf 1335443) (lf 69823350956091) (lf 2023635) (lf 1130494776270176282)) (node (lf 10604437650) (lf 1026937276696404100) (lf 3244303) (lf 138003608305758)) (node (lf 15235113123) (lf 119311307415701) (lf 3359103) (lf 972878684514615316)) (node (lf 11879702699) (lf 57731139018789) (lf 139650191573046) (lf 972886378143219782))) (node (node (lf 1122313) (lf 140200551866551) (lf 8121147495) (lf 138002266619940)) (node (lf 102265185861787) (lf 40136939708425) (lf 3408193) (lf 6493992579054663139336)) (node (lf 126456052375714) (lf 8120901705) (lf 8486340038001930223660) (lf 828753601907441700)) (node (lf 12953460909) (lf 131407143526567) (lf 136352864600136) (lf 12953460909))) (node (node (lf 1695903) (lf 106115691389105) (lf 136905708437688) (lf 1130512369530224682)) (node (lf 6375596055) (lf 1687755) (lf 3473755) (lf 1071957875511640072)) (node (lf 10994520702001000833058) (lf 15101304989) (lf 1638472) (lf 891813892429758502)) (node (lf 105015777091751) (lf 8121032805) (lf 16845979765) (lf 105015777091751))) (node (node (lf 14161207443) (lf 15235375299) (lf 1720444884563640414) (lf 138002266832958)) (node (lf 12886196380) (lf 14966972615) (lf 3482023) (lf 7010429357724455305228)) (node (lf 103915460010125) (lf 23623114840) (lf 136354475212896) (lf 101166881767472)) (node (lf 16644571321) (lf 17114718415) (lf 1130494775330652172) (lf 16644571321)))) (node (node (node (lf 872488965) (lf 96114251527134608856825886) (lf 2056371) (lf 1130507970409906202)) (node (lf 1543675913) (lf 1468229558850879559) (lf 3227927) (lf 6493920521460625080328)) (node (lf 125905692565667) (lf 9003002017000365523092) (lf 94568469331996) (lf 6125057705276382412822)) (node (lf 11745452199) (lf 130307497435301) (lf 9150449853951027707962) (lf 11745452199))) (node (node (lf 13422895236) (lf 140200551833759) (lf 17114800375) (lf 1130496976098770982)) (node (lf 14832345243) (lf 57730333745221) (lf 3547567) (lf 828753600028393480)) (node (lf 2617548809) (lf 136904298930377) (lf 116559775957036) (lf 792723701350400036)) (node (lf 12282388643) (lf 1108016365720846534) (lf 123159530176596) (lf 12282388643))) (node (node (lf 3288473613) (lf 12953559217) (lf 2056379) (lf 138001058758704)) (node (lf 1564831) (lf 22280699916) (lf 3490145) (lf 7969885227341442498568)) (node (lf 102266259734699) (lf 8523620447) (lf 139651399532616) (lf 101166210678822)) (node (lf 100617327796375) (lf 24294309986) (lf 1130500272620437512) (lf 100617327796375))) (node (node (lf 1220629) (lf 6778691653) (lf 140203773386943) (lf 1103500669115629636)) (node (lf 15033958556) (lf 1843407) (lf 3408249) (lf 666609717644263436)) (node (lf 8707655931444491223180) (lf 1843421) (lf 139653278580836) (lf 972881985465417790)) (node (lf 9224227824150619963546) (lf 1941681) (lf 1103472078591655956) (lf 9224227824150619963546)))) (node (node (node (lf 11074084997) (lf 140200686117051) (lf 9224480056518695862450) (lf 1130525562596212762)) (node (lf 1269787) (lf 113263121064130) (lf 3195179) (lf 7305577260705321746440)) (node (lf 1026915284114751620) (lf 66526963769429) (lf 7084369465202851627036) (lf 747680008495218710)) (node (lf 16040452263) (lf 9003074083391570215076) (lf 139650460008506) (lf 16040452263))) (node (node (lf 3020136461) (lf 9371810785588751483038) (lf 17114783927) (lf 1130507971215212582)) (node (lf 12684861581) (lf 13490512069) (lf 3342663) (lf 828755799051681800)) (node (lf 7046750217) (lf 136354006204616) (lf 139650191573046) (lf 882795693897973796)) (node (lf 837769598262853778) (lf 1108016365720617126) (lf 9372062998708729348180) (lf 837769598262853778))) (node (node (lf 1812111379) (lf 4765294659) (lf 2056381) (lf 1130534360165761072)) (node (lf 14966579355) (lf 7449862223) (lf 3506533) (lf 999873891047030792)) (node (lf 26941055131685) (lf 123160269275294) (lf 136353669906516) (lf 7969885243834116915238)) (node (lf 9076653869361651925142) (lf 1941677) (lf 1130512367248523272) (lf 9076653869361651925142))) (node (node (lf 85771907383428) (lf 125908377182403) (lf 1148555359906676926) (lf 138002266898502)) (node (lf 11208532131) (lf 14295916739) (lf 3539321) (lf 6124994653782087483412)) (node (lf 1433647) (lf 827491) (lf 8486340043499488362550) (lf 1071965575314260038)) (node (lf 12685107373) (lf 811091) (lf 1130496975025029142) (lf 12685107373)))) (node (node (node (lf 13221601413) (lf 140200686117039) (lf 2040053) (lf 1130496975964553252)) (node (lf 102815008792731) (lf 126457663250626) (lf 3277119) (lf 828744803935240200)) (node (lf 127005875298467) (lf 8120901717) (lf 1409068) (lf 972859989864153110)) (node (lf 4362477613) (lf 61029942616103) (lf 9372062987713613070400) (lf 4362477613))) (node (node (lf 10470137988) (lf 175926223028272) (lf 1693419988264583256) (lf 1130534359494672422)) (node (lf 2080595991) (lf 14564270277) (lf 3490133) (lf 792708308187611144)) (node (lf 7046832137) (lf 23220437074) (lf 1572928) (lf 8191147093527231856678)) (node (lf 34638307581975) (lf 66527500755017) (lf 136354877866086) (lf 34638307581975))) (node (node (lf 12013707411) (lf 15235326147) (lf 1941693) (lf 16443179112)) (node (lf 12953313437) (lf 1958095) (lf 3457387) (lf 6124985642184786214924)) (node (lf 1351106279510458404) (lf 139652943691934) (lf 1884262) (lf 999890383721447462)) (node (lf 136902151184567) (lf 13503584176538181550126) (lf 137997836943368) (lf 136902151184567))) (node (node (lf 116558702747780) (lf 125908377182341) (lf 3514795) (lf 138003609108574)) (node (lf 11476983971) (lf 12544308436063486623812) (lf 3416479) (lf 7969741118750436147220)) (node (lf 7449468971) (lf 15369789603) (lf 9150449851752004452406) (lf 7969885260326791331908)) (node (lf 12684992669) (lf 2007267) (lf 138002266505238) (lf 12684992669))))))
set_option maxRecDepth 524288 in
private def p14205 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf7406880470cfe0984165867904aa096c04c448f85ae15f21fcc44d03d2070e227859682af055c29441bd838606f41fc41d1817a1134227860903a2033406880430bee192c243805908ca13b42478083040a165a2bec2d501a2046a0e0c0d10c1e19a406685fd00b202f40e08043090e13b425a865703721e7224ec49d0d0515d62f486668a2f05e40bd8644807b033401e41c185a606ee33382610cc9060e0dd8183030a18da0ddc63f030219b208dc11b0cfd026640c8670810307040dd83f8807b00f432885fe807b103c2018081007a161c30e820303ba032c09b8619025e04cc0df80d10bce0114226857503d2188431282510b0202641a7851701c215f2312c643101618922c3c5870c3b00f40408045026e17ec3354587807a02042078403040607742c345e7826e1a1a2c6c0d10c2d161e0df844d0aea081c2c34575889e15d201ec0810196011c022840f0806113422786070bf6077431b803d0c760b2c00581530c5e07a42ba82090b2d00f60228047089e00f4317815300160b2c31d403d808a02042fd86370196181c22781e90b1a011404085fb0c6e05f4068863d0c72037c01e863104a218d201ec0bd00a206840aa815902ae179c01e861c8ca3011c163417982fa05e4328481f87560faa40ec2c70ced19360c2864c8c3f1ffc40d861e8caf011c022866704c20b2c332800b04aa195c095481b808a1f623eec1b9008a1f7240cc2a70519205e1cd8124902b0b5c3f04813858e19fa3f5c4e1093d188622786210fd61902407c80f0c35202e07c880a9023036c043480f83d2193204dc0c1013512de02d84b68f6f03e40b844b7819a021a250c4a3096d124e05887b68137083404d84a10996124a406c25103cd202e227816102a11f9e07b87e69013079c0eb47f788321fda23dc3e308f5201e0cf8242900b115c229844f100705d40b9818702a51ffe22787fe802b0054016480185b6096414b44a989e212a23ffc0ff031e054a308c2a70c211ff60c481228ff7114427784ff09f91fe602d80888c0b04e43024233889a113c12382328fef109421e44c389fe130a3fac3db07e113c627984f08c1b1f8c30647ef81aa08ea3f1c0d30fc518b60ce87ef017e18b431a812d026618942e987f3802e00b23f7c199089a033c3f782df07d51fbe1f1804a8c9f0b7c025463985a618e2316c64f033218b2327c19d0c9d1f9632482610c8d1f4e028804f0b91175e2ec82610bad18e631d82610c711e7602187e5010519861b880ec8c9f114c1f845fb889e11342078403019e18b40ec823a89d318ec1d18676890713e424143f987f211443ce84e889031204235403d803a00f222ac45708aa004c00a80ba8bd30b64163449d85aa19da23ec4b7008611f424643fd890e010a168c4ed0969046e1308678817f12743f6811b0fde02fc32141d1889a0b5c160864a817f193c1fe849d0fde1fb40ca844f089a033c11b823b03a217a42fd8661017e013c0ac823d02fe012c16881a08cc318343e98001000e00b408986608c9f1fbc32747f185b2012a3f7c1950c591276067849c8fcb123c2768486893b06543f280f70096049423dc40b08060b6c1d741a18086122c0d0847b09391f96067844d032a113c11d81c70fca004c33047e7832a071c09147e5832a113c226823b038e00b4330c6250c9e04e42e9465787360a421fec3fd0fd2195a1fec7e507fa115c229819d02da064431686608fcb033c3f783fd02ca195c3f885e1089e11343f28237032a04cc31f40ad815a1f9a3f8c7ef003a00b23f7c3fd0fd21fb622b8453089e05c40ba81910fd703e40a942e385c60d7a3f4c0cf089e11340c5824b046d1f9e22780a68c5b113c22680cf049208da1fec7e90cc2091c32b80cf07fa113c22681150c5a04b431f87e7038e08ea3f4c0cf089e113411b87e787fa06540c5863f0cae04b408a862c8237113c08d450b802600b226dc50b09fe136a3f2c2490cc11f8e22787e2823706440a74115822a000c08d47e380c602a23f0c2d30fbf19ec13086828fbb1f6431647db832a1f6607b812287fb114c20583fd07221e8434147d784b20a6a3eac0050a0f002c089402f803200ba240c507090213ee27d84508fa7113c054423585ce0d7a119c235008a08ca3e8c44f089a06641f58047046d040e1f08472820304040818416888b107c1968444889310cc20f81df089111fe267847f095609023e7c7ab001910fe20c843e89d713ac1fc44bd89e612f235bc44d085e11ca351c6c10d6e07a435144c18a1213023e6c41f08891f2e0d2804a8f93064c0a647c783fa118a3e2c18f02991f0e210839108ba0c223e0c00100120a0a3dfc0fb01f21eca3dec1ed0f6603e43ddc19102991ee610b81ec85c3017c03b426185c2098416547b780b601da3dac077000e04620f8c44f03ee07c23d9c44f03e11ec622687af83f6118a3d6c04701d11eae07d80fd082d1ea6175804a8f4f03441ab47a5819a03a2225c41f08951e8e1b784628f43096c162435985b60a6615b825905310d561ac804706a90b06068836b05ba0d6a017c2c1005d0b1616c82c48f3f0b6c15e82968f3b142427d479b8326053a26ac4ff09a9126e0af84510936139c28047998a12141a3cbc06b01491e560cb81228f2710641e5832108811e4620c8429087d0be617b82f900191e3e07f818f0255) (q (ReplayFast.packedGroup 6 0x6242078403035200b412880030ffa04940eb847b01870334025404f8c2a013c33340bf83260faa028c0170061013e22682c1009e014401e85d90d0619fc23280bf007a17643f980c2817f113c3f980bf0059030e313865308ae1134229844f0c9205b40f48156817f000c009880502a1013e061804f0326113c0a9800b0816100c226804707d602fc04040c38386013a05fc79f0769013e02880c3018200f42ec863b0c9203d40f4850b008719243298457089a114c22781710bd6056402781470a52125c27c848500860d44160867e80a7122402140518c2a014c028840f080603340ee865904a20782029c40f08060fb431d805303ba17fc0df80f1017e1a02078c6830816100c226844f03d215ec1ee83b10aed02fe09881ba80a70334028c44f00a2061c0a98053010102b616e804a80a7000c0164051807a01441f686150c9202b405f85d50cb2094402980e6817f103c20181dd089a113c0f4863b0bfe1a0c0df857b08ca08d433f40ad8cce100c1f6840b0772192430a840f00a2077422781e90c7617fc34184e9037e15da028c051010300f42ec405388aa00b2028c087000200b201ac2bd0065006600c8034807b01440e8803d015a03c405f403d83a200f422780530152002416580490101014e0298178815b1fa402840818fc617ec028405380a2020401e840f08061134227818b046e08ec123860d03b10146040803d089e02b40298081007a11340e881830ffe046c078819104c2020401e844f00a206043094051807a113c0c080810c16186c02882d50086121c27684b505b215f4165419185c603120c1c05303a200f422781790303064405441798102181c04081330c15046e0bc85170c81014e040803d089e014c056c60f01520024162866680a700f410881810422020401e844f00a602b413082cb0c26002405440ad80a60fb4108803d081e100c226820d0fc6012c0ee835f030e113c3f1844d015a1f9408d863b0bfe11940df857b028a068c29140ad889e00f4054805d0fc606f2029c211007a11341af85e908060fb420582890772060c226849d041a014c274867f08ca1702029c44f007a02a402987e301020314301863f037e1e7402680ac8423012401e87f103a300f4227820d0fc602a402e81d0841b020430a41d18bfe023c2f941bd8c06023c2fa40ad815a17b2062c0c5019218043f186168377192440586268323002416440818102113401e835f05ba02020c0c1890095030e0bd81810c6102062f4867f0bd206ec0408667032a062c1064081832219240dd817703a21a0c2e3833d102a030c01e81e908ca0f3404081890ca60144021848909c2127c10981b9037a0842040c1d10d06064432481bb02ee205406180810052010a108c08b0bfd020631d846503d20f342e3833d01861224270849f0102084a0c8c1d1102a030c0dd8177030e194c02887ff0c761a0c0c8866708ca083c1cf8680841f010c24584cb09c60f7a0ddc1d1041e192401e844d089e06ec3338237042218ec3f480be837707a40dd42118266196c1238652841f113c3ff81530c7603e40978626841b194c099863a83a30b7c16383ed0ca604fc34041c38326193a0e0c44f0326054c00582e5059503c617282c6807b00f42f483f881330dc4179403d81320344067803d0ffe03c42ba81e90bd206ee341867f08ca070a078c5e90c91026604c805107da17a43294099819603c404c861304c20fe20bfc48d008502660788099007a1ffc05e8047008a033406780d1037605fc3f2821100861224270849f041e070413087df0bfe07a433f85c7067a1194106821283831ffc3f281e90cf619e4232867704260b2c0dc81c082ff09540be817f0cca074433642558ffe191432381d1052108461f68815023503c607880cf0cce00f43ff8211017a03c4107866d0c8a05fc0218047008a0b2c12a825b0cc508361e681bc81e300f43ff86510c92083c32883f9007a1ffc10880bd0522010c24284f9092e07a4078814702aa0832078c20f007a0a2402280f10816100c1d78124841b083c32883f903d200f43ff8211017a0a44021848909c2127c1448099008a102c20183af025206a40dc823d0419070e22681c287f3032c30a429182fa193212ac48709da12d412a800b054e205c1464211841e0b5416980d10d11083e1f680998132011c163865283a3113440f41c18016048a04cc03d017a011c022844d01320fac1cd83ab038205ec06881d10086121c27684b5041e04fc340829104aa0b2a107c04710390746023881d008e0b4c40941c181a2026401e8047008a11341f583ab07361ffc05e80cf0a2e19ac3328669055a0b4c23e828e8133032c01e87ff017e145c0e08099007a1ffc05f851703a2123c068803d017e1ffc28b809903a2032c05e80430912138424f820f08ca163432581e9041a06e440d81390c55083e01e87ff017e145c05e80430912138424f8099042206e410783f90272187a1fcc0cb007a07a440d860483a3032c01e87ff017a203c06886890fc2010c24484e1093e083409c87dc813300f43ff80bf0a2e02f4023809901a21a243f08043090e13b425a868304c20b2c33d825504b60a2c15386748133032c01e80bf0ffe145c0e080bd008e07442478043090e13b425a809907f2185413082cb0c2615f612a825b0c220a2a04cc48f08ca) (ReplayFast.packedGroup 6 0x7621fcc3f9100d19b6219866b86661f32334c31b0b49199e1e5853c89e710742794665885e0b8a12dc25b0591198e19787cc8c7f0c3c1ca861484b7002c002825a8c2b0de41ee83ce84cf07d40d6821503d9061e0a681870c7d096e133825b0c2905b60b6847702e118d631a82ca8cb7102422a4659844e195e21b82c48a2f113c0d685168ca7108427045cf86ee173a270c44f09c11946023823889bb106420d856c879b011402384dc84870f34121464d83ce188a31ac26704b60a42083c10701f20c3226ec63502a510f6212843d09b9192e1bd864988620eba323c2f5067d0fee1fd846288a3114426e4645883210742ab46438196012a320c31109de1fda276c41b09d918fe0c983f08c7b0aec1d9463b885e0b12276c37709d918e621284ce88831fec2204537884a10a429b4375862a0c5c2a642ad84da0dd2109c17d04250aae0c485e0818f0aac1564083818e020a31bc18b0b01034e03180d288ab07d422a463580160b2a278c2eb0326012a21ec4f1087918c610e85d487170ef4086838a89ab06240944495877a04340a0c1410716135424a462f800e000408c462b81ee049a313c2510c3111be17580dd08dd18961a282c08c4310e41bd83ae8c3f105c12f861d8706003230dc0ff0f89186607380ed03520a1e1a382868c2f0bd417f45298a520d9a1b6c36d08c5185608982548957090c1b383cd879a12aa309c0f108c5184607281e68c1f09340f3460d87aa0e22305c1f901490abe15482af0d9118261268462855b0ab43bf82b50f010ab615882b30f0d0aae15382ad05561e12151c6d105461b322fac37b06190ede2fa86b487670edc20283b28c0f1084280460587aa0a42301c43303be0832300c3d908c517fe04a86f68bfb024c38745fb81da07f407445f78bee1d7c3ac839d0ec117de2fb8789073e1e2a2fbc3a107461e322fac12d0d7d17ce2318349050517b6382868f026e1bea2f5c133025e1cb22f3c37b0769178601680030245177e0fb81ec81a7034c04345dd84ae0a8c14545d9802600c22ebc04701d9175621b82e48ba7040409145cf861e0e541e744d383ea134a289c51300e2154a27ec42f0f99135e22781f508c50eee1f0843505c50e5e21b821d05890e261bd829086eb0eec1ba82cd87120b341cb84d687270c34148802509f90b3e01b830f07260b3a19fc34f067d173613a827d0019040e21a81028b9710bc10645c9886208322e3c357061106fe2e38093037e1bfa2e3c69301261c22268c4d107a113ce27982fe8b2f063c07f81248b1b06242c34105820a041c20b458781ee0492234c42b08d11606067804a8afb0344025457b85d20a720a5c18702c203e40a545778ff61e4203ec02100f915d60c581a88a530f3419e4059832a048a02ac05500b21b6a291c0250019145e1c0850d8872105a146c2d5073a0a32284c0d300c60232269c215035a07aa1c5c37507150e461c884d28a0b0d941e6850c8a070d142314235868a08d203fc433041901ee03f800100f514061ea846289ff107c143c1ff07ae118a140c281000a0a1a27ec25b050513e63e684f5880a0c32279c399067913b6187839507a513ae208830d0522009412e828289d309e43e14341869e0d0221fc39909ea10fa273c075042113961bf837d0019138e0d1804a89c307dc23144df87d2012a254c4a904811366070804a89a30e5418744cf8ff610fa1a1c2f50685132e00081128993096415c8296897f007c01f421383d2084a25dc0d1015912e600f8040896b0b0c01942658692118a131c26504c6105a05cc0b9007d12c612f8282895f093c23144ad87ce0b8a251c0d90095127e1b580ec893b001c03b4499808a039a1f7c3ef08c5125e0d4848f80920bca246c2f307de1e8a243c01d090d122e0c5848981ba02b2243c165008105a6012828282cf05a40b38462890b0964141447d80160a1223cc41f08c508c63df811282df08c40cc82e282d705bc22f816a88df11bc1ae4477803a00fa05bc0b70172118a12fc25f04ba105a0edc01b016200fa0e9c1d30812076a23ac0210f6911ce22787bc88e300840894455889e1ee2180c41d060110f620c843c8883106422042ff883a0bfa1c4c41b07110e2e20d838a88a313cc275431189fe0c42223c4ff09310fe625784ac879b134426743b989a213221ccc4d1097d0e5e26884ba872b139c26f439389ce12e21c8c50909b10da625184e486bf13e425843518a0a114219ec50308a10c4627e8450861f14042284103889a040a170c02105c10c3621083928617113423c4309889a11da172c44d08e507b622781ec85c7113423842c5889a11d2160c42306150a462108390851310841cc426188420e5212ac421072d091e2118310846f108c186423588460c22108c423061d083620f844683e7113c0f941ef889e07ba0f5c44f03d5031606080c4807b00f42eb41d188621f320dec03d0bc106ee01e85dc832300f42e74183807a17320c0c03d0b9505e601e85c882e700f42ea4159807a177a0abc1fb02d9051e066808a82370dc407740f581a20da407440f381a20d72027c7e90087010c22780cb0152000402740f1807a174a027c02d0101010e30a86670102013c078802d00261ffc3f980f503d2046c060862701e6010a07ac04f0ffe1922078c04f0ffe115c22980810fe603c4285817281e3))) (q (ReplayFast.packedGroup 6 0x183411f85f4818b0d1c01e8496816b01140d4405787aa0c3201ec0e503fa08f400e83d50842015c1a484d708c602d40aa81a702ca1fb40b88111021e010c0a981c100620f3416c8177037a06440b9803d06b60b543e980c5034102d621083d503fa0d242318033015e0644316825b008502be3f4858880af07f41ea8421029e015c231833b00a212e202bc05707aa07a202bc3d50be6060c0a787f3015e02d406f80ab04a2092c0a5823d00ad052e2e287050b6a06040bc405782ba052c19d86b30372015a07dc41301f60d8a02bc7230ec61c1c02b876e83070f540f4809683031064085819d028a126a0bcc3210b29057600384ca82b70094148414f83fa00741ea842102ca0c5426b8463067600cc0dd8179030217140ae815b0322060c0d2814e862b02d406f83d50bea19142c583150e0a19042da85a08b170f542c58033067617d42f5830d051217cc1bf87c1049618742db46b3811a1b0a2f5c03306760f542fa830d05120fc41bf87c1034a092c09285b78d9a0224361458b87aa09442f94321862e0c820b2c1a702e900760b2842107aa07f400e834908c61764078824908420f540fe834908c616262f48042803b0f5400e8473003e0a0c1be830c8a5b16dc290401d82ca039400e44b986ea06ea00ec16507aa00740f4c1a70be505f61658042803b0074020405782fa015a0cfc207033d059e0ca812482cb05940b383d50a5a0074089837f0521015e0f48056813b06641f5406d813a033403642058b3608142c54241840e09020cfc19f0a4105962ec83d5084207fc25c8165099a0b24040416582ce0f540b282888aff0a94367452d82ce11ca25cc3d506fa059c148447b878214b20b2c1650be5059e1ea84210b1217d42bf8347097205940b383f108f619e22bfc4b90b120f542fa810f0afe0f8c1794593887219dc20b457f85e6012416d83b30c42048a237c46f0afd16461e583c10b2515de2bb86a90bd61c9a26dc32509b50c8619085908cfb076403384168b6f051429d4533879614ca2c4c5b7097114ce1e18532899f10642c484ce8cef06bc33b45c5898e1c122bbc5c50aed16de3d085b68cef06c4006461785ba0bca2dbc5b702ca07fc1ea84210c2e17ca31cc6390e7e04fc3594639826a04dc35e461d832e049230bc4cd07e21f4402145f385e60b7c1f8458f83ce03c22bfc58f041615fa2dbc01f0b6d16661ee85988b8b04e409686ae8b6f07fc1ea8421061a102c1be85f28b531f342d1c44b086607822bcc6c50ece04cc3a7456986920be4006807305810c6e2b487930a9d0c5618a831b0b450c562d685b7062a171218dc31b062e16a22bbc73b0bd61ae22acc1b704bd11be10482070af1018623780db03a5017e02f8061082d14be0d881d48a5713ec39d81370d71141e0f386cc89f704d409f86ae899b0d1c23144c78a5e0c6c29544c583ce074a261c439076112f60f0820c892b07e4115809f03d9120611483e905c90ee617a85b0813708a427d81ea812f025c1dc405780ae026a0dac3810c39025e0da80970d9106d62408495036a106c31c8562892b120429a841b0aed120604b856087eb0f841dd848b07e1025e04b855a87330ccc27e430f83c2172a04bc097061e0e641aa856f069e0fd42f4867c861f0e6420d81f9061e158a1fac1f9061d0f46047871886ef0ddc1e843cf823a12521d2c11d07490e661cc83b9812e15721ccc41b09fa0c4c294439584c60a7a1b9c1970ba50d8e148802502250d4602382f2869b019c0444231883218e204bc09703f2113c1fa80af04610d0e1fc835086830ccc225433d898a12f430b43018e1e007c05d423f804a141c1414231847e0f541a0830d004a08c204bc5610602156c240855103f20c5c04b84c5098e130c25e8395099a185c135860506e610141e783db05c60d341b1409787aa0d0c04b834104d619da180c4810c8a156c0fc8559062e0c04209867704d61812180c1f9090219142ac833d07320ee41804559861e1562130c37b04c119fe1ea85f488e70f54144430183f20bd41a186770602025c135806f047e11cc33f825500061174387c04101751c26001800b050519a61f383568a1b10841bd850c8b430f042d045b5862e19a22d0c3cb0b41168e2da83210b4508fe209837f0cfd067e0cf823e8e0b15342b383150aad1bde0d981ea86eb1bdc1ba83250b611bde2d786690b711b4614b83b28d871c6c361808f0e0d16262128429084e1622366c08703a51b2633a85608d030d3c2b14675864a156a32dc419088116960d981ec8a0b0bac3d341b583f21a4c05081b489b70c9c2d241b583f21a4c26d809f010d06ce0d981b50019140632d84c089f7064c17244db835a089c21b868103b9130610b82c488cf14142334481869207e4210844f0a010fd61ea847887a7101c18187cc86830a4433a8288867f0ed41d882e9052d0c3e27d84c1061e0e541a78341067e025c1fb83f507a612040a184da8d7f1eac0894693835a089c0f6468f835a089c0f544e187ae138231ac2d90c691a260c483f08d0f0d3c2dc468387ae0a42340c61b03d519fe3d987bb03d9185620c84ce8b83109c2e044db840607ba21ec04701cd0efe1df843d0c2911a61ee861509b611a233dc41f089e06b421984168cf30f9426c425b87aa096a33bc2f509e5159618b85648ceb104c23946718872) (q (ReplayFast.packedGroup 6 0x7640ca8104864b0654095431982760ec208cc11502320f5c3db41af882606c40d785cd0c09098e1318296861709bc2a2410787aa041a0b7c16f05890bee05f809d03d5017602e80a48537098c14d42ab869e119a147c0dd0205097e30581ea8397072c18f83250b5d084e2b284ca839f117c12941cb8b720c642d841c98d86072437c80950d3d072604980910d2106e6203841503ad05fe0d3825282a709e411b84110c090536202840709d104f606e835c8277104c20281d4819706642c0403581ee148a014c029006a032c34540298dc61bbc01a868b005217942f181370dbe1b940c48626820b04040924069857e0bca029c06900d6014a065c13f0ddd03060a985df0299014e1d483ad082d00a602986ef005204dc36f4083820a054a02ac2bb0539014e01a868a805300a436c804500a61a2c01680030a1e048a029c0290db20114372805303921f62014c045018206e401a868b005200ac37880530196034407b858700aa1bb4109839b0dd6020c169849109420a3a060c0450246000c07b802d0d16014e36e813d0ddd00a637781370dbe00a406786e7030a0344376846505ae032c36d80bd008a014c0bf87eb06d20f7c1cd81290b2e06e406086e08263073c20b825f00ce0be417d40358dca00d409885590dce1bbc3f9802d005e1b741c3800302761b8c0c482ab07da12ec09281cb0de21bb4185862108ca16f2098c1310dbd15663728195038e1782291c25f0a45147606786188a1f072437241318dde04c43f986dc895b012c237c2dd09590816237820481ab07dc06a43ab8a1e01c428e407d834e01f42ac841f034e079c26684b50cb90a3612b828c85d30ba410983ab00160a7a03ec41f034e079c2bf81a70ace162c20f842303ce01f42bc8095011e15f432e458b834e162620f864c8aff04f432f457d8bf203343304579883e079c2f845678ace1084317841f034e079c32f813d0c45159e00081a7005a156620f81e70ba104be29e87330e9e04bc362453d8a7a04dc09886a88a7b1c9c09e86ae81ab07c406a81ea8a5714ac2bc4527896a0d921dbc5ed076e1a640998700876f14f409a868c86cb0edc2ac852706ca0edc2ac85270d4d15661db813b027a04c43564365826a1a92121c24306c9150e15b8290879b104420383cc86530ca4312453d826e04fc37d453b8836173a299c40908260eba293c137027e04f4392452587aa0fc21c3c6dd070e1ba2280c1f503dd13ee1eb847889ef113423144ef8846137e2a883190ab5133621184cd063e1542266c41f0ac1132e19285b2898f0f9432744b987ca0fc2254c43903b90e9621683a487e70fcc26a83f0894f0344065850084cb108c0ff8264894b07540ec80d90cfa021a23ec00308f9126e0ca81c70ba50c461ea8310831b0bac0c6418381ae060a1dbc49b076e1aaa24dc49b026604bc397449b8e5604e43a040418cca122c35b40138026010224bc349042111ae3b683a10e85064e0c98152853b0b6c14e412d88d61ccc3b3812d0e9d11ae235813b02621cea235c72d026a1c9a234c2c70589111e19587cc888304342b64017802e1afa206c129024a072c08043f9856e2002142c00100120a120c7c00b0012156207fc0ff031e048a1fac0cd01d9055e1eb815687e7065c09443cd87c20eba1dfc025067e0e8e08f81128727032c32740638b4a018c006438187460e7c3ba43638202049a1adc2d30bb909161228462868f0f5c3d8433d8ef61dcc1d0874a867707e40f6432186921f1a17ec2790c090aa61eb81a707e109c61ea82790711084e1d5861c8183030410941bf889a181a0cfc3d9033d01e604781be802300441548257070e0bf4138402380461f0403c431b87020a5a188c3f50205026e1728193013607bc03480a485ab0f9c26f418d831a15f2163c221043e012a12dc0c70d9615fc36a424186fa09dc148423d882610140eb423588720ed20d0c2c90085067e1bf810f061902ce0838152807b0f940a9401d807a079c05981ff003a0f5421082350342067c08880310c2506860d08235807a0d1c103c5d705e50816102859e83830b1c021419f87aa067a0d0c0b307aa194a0cfc80303030dfc02b415f801a02842d241458e721b54097875a818b0cf432340b3818a18340a2827707aa17d4012837b03420c4c01e8421022603dc0af8235067e101c059862482bf025c26d8543033e15ca0a2c14b018b10841ea803d05aa03140de823d0ae503162b1842107aa00f406281a106260b541888235037a0c840c0831b0b2202cc019824704fe0c4c059824103ce18942538411088e0c34085811301ee13ec0a2815e830306040e087f7040e12a211ac4cd04b6103411a43218a820efc29e4311834200f41888315098e0c6e3fb83f909ed0c5618f85a086231064333864085ab158426d81a084b700642c741a184b618341ea85f5047e09dc012811301ee068417786790da1096e12d85730832153c1e5844084b700f40d0842107aa06f4118823d8a8614ec10384690ae1070629383bf0a4906f622781f9099906860d0857308320c44277831a834300f404b82310a86067e29d8567040e067c1a784a7094a0c443cc83f308d5064606780ec830703740f641818a6611ea0bcc1910c5a010a0bbc2cb06fa0e4a0b9c3cb0a9d053e02481a882970f540a540c5868e03141ea85f28297) (ReplayFast.packedGroup 6 0x4c209dc41907960ffc167847a8263090421082910822102c202854e807b0f5412084390c1a19fc1bd83be804700b40a5843b00b6007401185a1007a0f540cf812505de04c41f8813b022205dc1358173084a168418a819a82ef0f54148840509ca02740f3852e8277067c1c38288826300b4177814b00b60f54210813100a2058c0bb8081091904c601682ef0296138c21d805b003a008c2d0803d07aa067c092830d03ce036609d80d9039900f602d83d5084207ec123831f0aae0dc40dd402380b60f54275819f084210ec21c860d0cfe0dec011802502d2096428b85e70c4200f43f98181097e05c422b81310a1a071419b81c88303016c306825907da18820a5c05b02960c5410d412180e6125a08fc5cd09ca0a42016c11f00b60f5421081d9005a0adc13c82fd0482104420584050b22125a016c1210876016c08f83d5051209e40a883550b620f541448181061a0dfc202827d035e049401682ed046e077404287cb06c90a6e22e81a30279076615b811f00b609e417e841107aa10ec090824108e6102c20287a5035e10840ec829a856f04840a8821a824b049430e868883030f5414481810b99076611b81d8851b0dfc092813a84370a3430a419b85ea10fc17f412180b6047c1ea8389087219fc3f9837b04e206bc210843b0242066c0f380f10a1a129419a803500bf017c03381c883370f5417680df03350486077805b06f6048408f83d507120bb40d7819b097e086c15b83d50552069c0fd819f072603040b842b787aa0e2413e867f022603dc3d284a8824310e41f28121076105a61ea860502d20c3208fc11f08c90a0e1a880ea84e71eb417941d983ae1814012867703b207720ebc3d50826075a0e6c413039909a6144830d04cf09fc27240fb882603ea123c05100320a220ecc3d501ee1874154811283af0dfc0ee861d0b1a0fc20e6c405039903ee07d830c82ff0aa4065817e839b07640e681d6842b062420641cd81ee059a08fc43b00b60074077860d0cfe00941bd843907aa0734120833f023e1fcc14982138f4202020e6c60d0cfe009421c83d5050613ac198837504b2179c3f981bb0a1a07340e2817f01f5084621b822f0ac9045e0058005022d016e02d81b9878e0f042dd41518782084a084c2c1057e084202dc05b087206e408481ad042a099c0a884d28213016c0dc82ef048e0454084419b8f9612e4025415185de091c30d858e82130bbc12380e300961f2c26382190242066c24f810902a1091e15483e501c6012a0dcc05b08be06e41e2842509b61852084c383021104660fd8118837306e402d845f05e20d52084c11f09861e6c08441b985e219d40dc41d38872074a11bc21b043204f20e9c1d503ae0484042804a83730eec2d7861481e708bc116813c80b703cc065805a81e7152402d83e5027a0bc421c843b01e6079c0e982e9074e17a411b81b906ba09cc134423780b60f941f180c283a710ec0f3843903a614bc283405b848e1524079843b03ce016c09080cf0279016e21c83b10766127c20881d901b2021c02d863d056e08da149c42305f2164a123c43b03ce0c640908549087204f412385330add091e21d854905e2079c18c811f01e60a4c15d82b701de15a4123435d81de033427381d6863310e418c413d85da012a079c54905da16cc2cf835d027a073408180f2827b167c21d835d024216cc21c813d0096036c404435d8b66167c21d835d01bb03741ab435d82060d7406d84c4827b04f406e822d0095141e06685068b4f088c2d345b38776167c21d81cb0b630cd40f385230ef116be21285948b4f0894025459f85e215222cac3c70b7915be06681d686370ecc1d882e7063515261e383cb0a91153e0108210878b153c1e2856e85d70e5c175863089cf0d2420a867704f6139a2c8c073004115a603a85688b1f034c0ee4235823e08d22c5c21b009516060f2877a88bb11741f8457f800600fa28ac2850a2905be1ab816e85b71e5c052805d05b515f631883e909760e5a190c423064115e625080968acf064c0b8418d849606322b2c35305891566162850505c9155e1eb87a28a97085c06f82d50b8e151616e83088a3b10dc2ea847f89160b8a1b3c47f06cd13de125851c8987047c261440f88460d1427b423b8476073a1e8c3d10e0509961ec826486e7104c204840f082a0ed41b98532848f0d2412344e9880a101c19684e881ef0dfc07b830c8a471a042ad451983ee07aa28ac2f90421097e12f81f28a1f085c281c1f503d50636172818d05890d3e1ec834f033e1732191c4db0b4e0c8c2dc449f8812104c1d8446587820f2c2a543ff878214621c3c4bf070d0d3e14884e502220a22038c51500e2155a16dc28504210a6e0f3834e81071024200840f082a020a114c0d1093d026615d809883f30ffc14d4157834e055a0b2c3d702c9057e02783f0813708a404d407983f2057a013c02700f10a3621285c082cb07ec0b2409985b60262010c0210f9d083e152828c81930324232820e85371014209840b0535132e03a8073036904a60ca812889430f5c1324491824a16341bf830c88cf0fe41d9445f87c218c208cc3d7034e04640b243df8862192c2f385f5032e1f621d6c4210c01032e16f80ca8753108c281417f83f605fa192c3250f1e07aa1c3c17502d607dc0c94369866a0bc419b434f83ae)))) (q (q (ReplayFast.packedGroup 6 0xfc433f80c907ce0fa426c867f01920f540738353019e13d416240c985e2007415780e68027078c00940bd81f2061a05dc0810c45004e00780130ae101963fc834d00c9019e038806681570474007403b807605c2026c3890bea0f7c01284848073101425e401b821a147a008c571040a0042009c381035d00462358770801f0044357831f00261bcc00886af009a0dc400780e901ea02f4067874300360a8415d82bf0e8e0b3c3a2825705160b441fe818502f61d441f6873a801f003c00dc371003602643a8874f00261bcc00886af009a18cc0df852b03161d0c064874d0452069425d401b85be0bca007c01105760afc00783ed0a55003e3a287470e9e02ac00986f300221abc007804d0ea2083c25984830072055429e874905d6045c1644011896a006c1b5874d0e9600bc3a28033057a1d3c3a3835b09660d7c00a87f30dfa0044393401b8036005437e401b8e96024438980cd07ea17ec00d874905b21f2c0e6401b80de1d2c04887130f4a03342fd801301a602ea009c0130036121c097401b8a56004e0e2801b01621bf42ec801305861d2c048871302fe0fd20e2c01b01621bf41b8874b012a0c8a00dc50b0d5e076c07483710e96071404a801b0df9076e28586af019a1c4c04781da8647142c357401b8036124a0edc1db0df90c7e3a581c5012a12dc37e431981ee1e52076c2d301d907060e08462862f05240b843158012012c05281490a010b0620d82c085ff000c24e408188821482018c33905fa0cd2002c0050062020214bc37b08620cfc3ec8049032e0a5c32541ed87aa07dc0cf8433024a07b2016c4390842113c01681ad09610be619182fd0395043e088810f001908f60f0843303cd08562028413042a08f217ac5ab07ba16b2175c60506fa0b22174c025003e200a16bc4cb092d0b4e06780d10c7501061f68040826b0edc02d82d30122025434e81350d350b4e0dd86b1026a1aea02dc05b01220254350416b81fe13540b542cf8e8e0b4c3a642cd8b2e059c0f540af87aa108405784ae84cf10e4306867f010600941d141f983f21f5c148407384ce01ca160c41d0aa50ade27983f705990abe022804707d50a8e20183fa83d30f5c0f4429386d60c220c5c7e90315096e2268320836306c412d428d89d211120e9c1b103a504c6098810281930614064418b831613da10ac21503b909de06f804a810317a4040416983fa05a20f6c1ad0b1e07b2138c03d009501ce2088073092d01e613e827500f102fe16f80be84d7038c16a4269826e1cf212dc437045e02140ee423785be1512118c585085a16fa116c0370a6108760ce87f48437012432841d98b32166a0ebc3550ef206e634385c280b71c3402d86d4818f096c06382af0371073622e80cb04a507163a580930e2506fe0df839f07421dda0dfc747073a1d420ddc1bb02660f420ddc6ff011e1c520dcc0c7054506be3bb875107421df209dc37907ba0e92045c13b064e151c1788675027501ce03a807309c901b622684a080cb0224045806500d9066e227857883130e0c261409b808a026a0b9c189092104ee011865a82630eec10f84ba80b7023c38f40238276016c09881730045060613c847282fb105420485d3093d054e1eb83f081ab108422681fb0aae05f2011c05b00460bc4077406189c6058406a4023804601840a9400983ee002400086f70b4a0524051804a82fb0d2c0df417788020dca0a9c1310276016c0a98173824206e20a9c05b05e203bc02d813b02e604c40dc82fd02a60bb420280f508d1054625380e88263016c178813b02a2008c30a80d9884e0362090c3d506920bf413c813108220484272417380b60bc40b9805b02fa054c189817682fb16540b9813b00b608c418981b902a70bf413c815306fe11c4239417382e605de09d8023099d05ce09d815082d3079412940c985ae032209dc05b027609c418880230a6e016c30a8551062e0bc42ad413b878e157206dc3510c9d0366214858280c310ec03040b7803a03ba033c07b005101860f2817e80b70f2c2a3402380c2008c02d813b04f206bc23980f300cd02b60ff83ac81070dec2f38259067d019e188843707aa02dc1f3803d058a036c04140618046016c0bb80d900c203cc210844d086e0e340d78417007a0c44162808300ce2042041c58703b9018602d802307aa02dc21b8061058a08bc16a4061804600f403082110159018601180d900b605dc18880830e120f5409280610cd202da030c02300b60f5405b843b03ce018206cc02300b60f5405b83e7007a0c4421d860508260dfc092813b02e603cc06c8604816f14741f84083807a0c441ea8437089a1084175821d072e13ac0be8169082e1f540d6808303f6155c0d38171016e09ca0bec1d701b7036c0254177804600f402d831107aa10ec02b841306fe049409d82ed02e603cc06c4173807a10dc10e83970096052e06d81dc8277008c02d831108c903660f3828c807b08b41f485d4805b09dc1bd827f0525008e01682f100b600b4011803d07aa0d14098843b003a00fc0a5842104820bbc09d819f024a00c40f380f1075214ac1ea84e302c60364186414b85de0f541a28131033e0be412086770a1a05f43f683ed052e188209dc1a70f5e1fb40be4131800209fc0988268807b00b421d805b003a0f540118345007a04ec135847302ba) (q (ReplayFast.packedGroup 6 0x25404e837b0a860f7c0f2409585be07ec1ec8421001300240e04045808a0044210834707b21134190810703d1011606a8011008a025411b8276812b00440228221027a04aa036c06d01c219b2046c1f7089e038c27d405780220cca013c30f03c500660f18094802f015c00c8011002e10bc3e682bf0731005e04680bd05da015c18882990242005c06e80110032032c01185710396009c1ce83a10eba1ac41f680d28197072c2c040bd803202f400883750662032c011854c8197015c00b80dd0032032a05ec3110242006400882a107320dd419881e5017a1dea065c23f028902f601183c30ae1015e1ea828905220574202846f017a03ec0908019002203e4067805701960b1412f80d703e5032e1ea80f90522101400c8011024211bc06780570902032c08f40cf812e1564067816e81f30f541488405002203e4008804507aa0a44202846f027a0344234401787aa00bc1488405089a108414482910822005a090c43707aa037407d8121045e052c32b4121886e11bc138411f83520fc206ec3d501ee0c44092408d80220cd400cc08d0032004409080ee818f0fb417280dd05c50236008808d08de0bca046c019011610141ea830d086a10bc21b81e30c56025200cc0c704f2047c202808d07aa0062046c3d5023e101418684370022031c13c842f04fe044c0ae825b06a2023417f833903ca072208fc0c704f200441ea80f9831a0fc41f480da818f03e41f382c7002215641ea80f90c1a101421782fd0af6022c2a68019002200c406340f98c0a101417182e500221224022c0450092087c1f485c68033014400c825480bf079c01ac37b0c0a10e410684390cfe1fcc078803506f609d413e86770a1a0e3c07c811f0842017c13c82f1066900d614a843908420dec15c867f0fe603c413a827d0cee143402f85cd031200d40ea8199094619c208cc26d0615045e14783ba821b10bc1dd83e10635042e195801a8167067c1ea80b30326068c1f840e1833e0f5409280e0820f0bb4163834b05fa10142ac40d381a604cc09f875a81a709a43b54095812a15c2060c435086e10bc0ab80ab8abe022c04ac0ab0b09024e0dc85f70ae10246008855a8113125c17b82c880b708642c54057889a0d2c06040378a2604341d5402981a21ea2013c7870eae04dc367401b83a20254225844900ae006c08584750c5618bc044855f0a6a04742ae824904a2016c01385ff0375006e2af8449012a00a417f81270122015c0a38535023a05942ae801b01a617f43944029889202540488057028e157c29a855d023a0ef401480370036034c049808f0e2100de224811702b500a62888029006e147c08b870080b70ef40a040578f9a101402b844b0892041c0ae80890c56016c3e68405012a0a34302802f04a201ec09a410780b61f342018095051a07ec1d680e380220d2a069c5350abe147c1e7855c8123025422480910afe049a048c09508ee112c285825106c901be08c811480b7151c2af83c3089200ac0698535023a00cc03784490122049c003808900b502463588091028e1a6a069c5470056157c1e18095089200cc06982ff024e1ad408e853481a700ac1e18698812b034c0e8855e8127024c04a86f481a70e6c224853509fa158c08383f301c60f5428f80d30ab9041e225824909fa158c3e684490a6a0474083853904161d543a983c3077a151c2ae8011029a137a083c7cd080a10242248535023a140c19d85090142056c1e183bd0a8e157430281070b99056e3ad87170122024c38080150d69055e09484d504a5055621b81f70d26089c347865901ae13c4172413b8c721c82097c1a307d20fc2095c01103d101360268260807300e4148403b83fe00ea08bc62b02d503e61c1823481b3036411840e981ca1412002c0050341013614b87d507b2090402640e78a3202fe0b080bf07e1002600082df034e07ec00480b90acd038e315878f02ad038601e834f036204f2069c3bd07160e4409d40cd83ee068c18b40c988661112061c1d107aa18341ef82b904b20a5c2fa40a7845a146a03bc08b00e1013e2b88645014d012e0ad830c80230dc41b583d50c6a013c02580cb07aa0dbc2108635009e115c025824500220fc40b18574809f0f5421087a301a6032c0af404b81920f5417882ef0022014402780e3049e0fc402581970a55013e00882f100a203241ea80c302c60fc402783190a55013e21085e90086030c14380e7019a0f54008816307e2126408882f100a20324177804f03a601dc0e440c381d20bc410080c301c2007416a830881d3004423082f100a2032417783d5084206f4270849901ce02f432180cd03e60b840e440c98c1e030e1ea842106e20dbc22587cd0806182411e401180220f541b884f88183080430340a78c7e15ca008c0a7101a0042027c43d01ce08441f540118192029c33f83d508420bc417783ed06d6022c31a830d08e6013c2088413080a0dfc1ac82e3003a126431b80c30c86030410a81f302560042064c0a70496093c06940a7819203a404580a681d3092412680d388420f54177836f0381029e17880c901ca00cc33f80e307aa108406980e906de135c0788245014e15dc2cb80f903b20bd401586a281f31da439a81390d8d03a6178803301d2065c2bb40e98192038c32740d384d611341ea842105260dbc12240c987aa) (ReplayFast.packedGroup 6 0xf5c2f980418082010a02ec04b012e04f41414027836e0e1401140178086005c187401582620f8402e852502a601740818117022a0054013813d032a04b2013c3bb0096185a00ac103086a0eec1f08027002a078c0e3831a804f03cc013405d8206122c1dd404b8096010a02dc2ad0a8d0166045856c80af022c2b84053811614b2028c08b0771010e045856080770b5c0114015885e11342e4810d02060eec1f08195038e00ec00a83cd05ce010a027c32f0035001e003851480970dc427e404580120a0200ac01502f9010e00a8262807f0054029403d802a063a01dc015093500e600a8362806b005430f4031802a0402016c0150ba500a600a83ee8047005420b402188360d0a00fc4e1002b008c3f9802d00460b0c00a801f011600d420f842300e2072c20f8610803f022c01180210842116c20f84590c5202042858174802b008c00a84590042116c01481750116108420f801e805b00cc01140298a16008e0188039005a108421182810a8e00a40114039883e108c1b4803905e213ba01cc02d0042195409f8684806b133420f842306d21972018c41f08460da2016c41f084613341b485da80530ad41588672804719bc15986848043107c40680210046197a010c41f0842008403e8080804301f42108115004209442c440218842107c08a80ba803f02042f7401d83f6006c20f836c8033003401e80190cae08bc256400d811610bc2b04001842e07d400680e500021304172809b0051000600680e5002e022c10b84a703ea101c204850f08aa0294000803f003a019c00f82370629007e04580a6803b0294003805d081e0d14312832901ea0b6c18483d90f91003600b821703ea00741cb84c1001a054200ec4a703ea007431881c30d1d007600b821703ea054407482e5001b00340b440178b96092435b82d305a9003612880c08013002400b801106aa007400680af003e0254010801d001a037c3e5402185da007e1ea801d003e00343018247002200841908272804303c41198004803f007402b801a803b007c006800907aa00740b980f704ce0e2433f827d0225007600f843300120f5407d800d016a00740ae80870aea077200ec01f08661f340068009029e004400e82f2803f0f5401c800d0012053c00881e100d2112a00ec3d5057e0a22006c00d003616a2006c00907aa0fc400b800d057e1834144829101fa049420282af02ba021c20884210faa102c0108011096a0edc291813b0c72023c36b400d803a0024133800c803b030c006c009002e0f541f882df002200b2004c01f08160074056801307aa02cc0ff800907da05c401d80b88013007c1bd84050f9a0f6400e80190816002410681e1002607fc008800d00620ccc15d806d09fe0c4c0cf81250826024414d808503ba080c29185f706ce1502018c01f081610143e6800904ca046a016c48f07d5007e004801101de0f640048011003e090413282c90322010a00fc01100121a0c00f81e108960afc1a0401f80221a0c219866d057e1f32006c37d033e0f64087800d05d20a2200ec011001203ba00cc0d100220b741ab40138026016c0088354802700241ec8013061a1a0c00c801d003e020c2048431087220040f183b307c60184028852a803f004c00c801d07b20c3402d81f7001200440fc801f011600b40188241006a02fc0f58409097900d60f1833106ea0cf42b8403183ee0f64025830d017e1bda016c009003e006402d821b00220bca00fc01900261a0c02d80090022007c016825d0cf602da016c225035a0f6418680090022043c01681f1014203aa016c3d9017e0c3200fc1ad07b2004c186805b01cd00760fb819f003a049c0d682cc803b0f64025868303ee067c00e805901fe07ac37b825902ed00761ec804b0d06067c016401987b2004c0258683061a07dc227819f04ea006400e85a50dee0d3c0d9806b0b2e143407f401d82ce1f6c3f3803480330064009801105fa011200cc0130d06006400e82ed0862074426483b4803b0f640fb868304ea012c004805b03660d3c05087b30292067c03c8011003a089404581e305f200c40eb401d8012017c11c401980261a0c13a83d900960c3402d81f700320d3c0d980a1017e1eca00cc0130d0609d417e83d90096016c0fb819f0012004400c801d04360a7c25f80cd047206cc0468092803b004c00c8223044a04f200cc68304ea0f6402581f70b4a1bdc1a78149014604f2009c05b07b2104c1bd80130a3202fc00e837b0032022c02d8181011a013a00cc41306f6004c0488009080a0df42278421082214640a48105011600640f684bc803300240fb819f00220f6400c8111051209fc00f859d06ea05d40ce84aa803307dc03181dd0031007620980130bbe101402d801101420d3c039866b0039004e00480130022175a04ac011051a0d2a009c41306f610142278421072a004a049c2fb044a022c192809280270dec02d81f708260bec202800907b20fc40b985a7011612f4009405b80220f64097809508261014237809d00b60b14115813d01b5016e0fb801100b502761f8847f05c902560aa83d9025e067c0918683012a0f84233409587b20554097819f0246002418781e30155016e0c18356808b10841a584e0801301140fd83d90842067c15482df02560d3c02d8008808b04ac02283d9069e067c0bf82a905be))) (q (ReplayFast.packedGroup 5 0x12d434840078086000c00d80e50665001600b855c8007010c001801b065a042c139400381be010c00386030492006c19684430006007c0118177004e001401d40278086104426386488047010c04c801a803f010c00d832d053a009c021800300360cb4019860300ca008c04486d30f061c2c00f808f0e39009e021800704a2006c19680330886180c03a830501620024037802302b200e41b240238056010a003c043069207f410682a3000e172c301801b065a042c014819b091e0d4411d40078086006c196803301e1000e021834903fa001c23c801b065a00cc0018158800f010c00d830706060d240fe832d0216114c301802d0886009c01783d906f6020c0038301012e008c018803f036d00be0218453069207f400d8307065a042c27d819b06020a1406f80a8804f010c004804300360cb423e8285005a110c30184530606042c0cd803d004d00b6021801b065a172c1a481fd0c06114c183810b02fe00a40cd8301091e1fbc0e740258b92010a00cc6c10e6204e43b2401183a2010a006c0090085002e072800b0032009400883d700190046072800b0022144c00b8037022a144c14081190e6d0096072800b00320044072800b0066144c00b81588033013c03b400b8216010a003c4310bce192c1bd81770632114c1e980228007010c0048043003210c422380030c0611141034003808600d400c843107f2000c02482df0c920ecc205802c8007009400180350692006400581b509960424003400b808600d400c8431005e0ebc1da81970246002c01882cb07da05e201ac3d3008500960218019086211141fc802f0426010c00180190862009400d8603060605dc1428034804b010c00c8431088e03ba001c043003210c4223827b0006180c103400380860064218844704f61f341fc848f004a000c09183b307da149a00cc04100ae0064020805704f20ef402c4041808200ae00c802a80830afc222801b0b4500ae00b80090ad5007e1538546803b00ac2a340198786151a00bc3c90a8d0056152854680270c742a3400d803a010a000c017001a00540008053002613b402c40158026016402083d707e20f6c29d40138032005a006c04b0afa03b2000c01500960004115800d03ee004c00f84950336027c2a581ab081206b416081ef05ca050c1ed830f00ae01641bc80d900a211441bb401f801a07dc000822b008e012c00f835100ba0fb406383090812060a02ec1f707ae08ac009801507e205b41ed814300be18ec02e405f87b60054236844500bb015c26e837909a1007e025800d0696007a006c0010096025c25380ee8003000400684808003012c09e800100ba) (q (ReplayFast.packedGroup 3 0x3e013800b802a0094005800f003300042b1400f8036157c29a811d04120064007400b896a002a00cc12909aa18ac00c40278056009a001c003040d00ae001823c8053111c02140278cc6010a011c7cd0085007e2198042803b0cb4021401b800614fa00ac07f0085002e22580428013010c0648043065a112c003c00303c10016215855e8007010c002804f0ab6000c00d83130aa2000400485630aba09bc06240058086000c02280430036000c003807b0666002c00e8005096a1a52002c043003a006c00f81df0006001c03d8333001612d434c80150d2e01540268004803f010c001800700f6006c199800b003a) (ReplayFast.packedGroup 2 0x1001a1572000c001002e002c00280030aaa09bc00982b6800b016c000c0010036008428f4001801e002c008802300320014189801b0ab60f5c00086810556087412140038012000c003801f0052156a001c3610005004600f8006801700441b8800d00060074189855b058214a2003c0070015)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14205 : (runProg 6 (evenMask 217) (s14205,get4 s14205 0) p14205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4277 u26 26) u43 43) u90 90) u107 107)
  have u67 := (R (R (R (R Z4278 u26 26) u43 43) u90 90) u107 107)
  have u5 := (R (R (R (R Z4279 u26 26) u43 43) u90 90) u107 107)
  have u69 := (R (R (R (R Z4280 u26 26) u43 43) u90 90) u107 107)
  have u12 := (R (R (R (R (R Z4790 u26 26) u43 43) u76 76) u90 90) u107 107)
  have u20 := (R (R (R (R (R Z5079 u26 26) u43 43) u84 84) u90 90) u107 107)
  have u38 := (R (R (R (R (R Z5364 u26 26) u43 43) u90 90) u102 102) u107 107)
  have u45 := (R (R (R (R (R Z5382 u26 26) u43 43) u90 90) u107 107) u109 109)
  have u53 := (R (R (R (R (R Z5386 u26 26) u43 43) u90 90) u107 107) u117 117)
  have u37 := (R u53 (R u45 (R u38 Z1879 38) 45) 53)
  have u46 := (R u62 (R u45 (R u38 Z2356 38) 45) 62)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s14205 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z1547 u90 90),(R u121 Z2953 121),Z6224⟩,⟨Z493,(R Z1759 u102 102),Z3341,(R (R Z6668 u37 37) u116 116)⟩,⟨(R u65 Z851 65),(R Z2159 u46 46),Z3877,(R Z7105 u116 116)⟩,⟨(R u7 Z1146 7),(R u121 Z2547 121),Z5442,(R Z7801 u116 116)⟩⟩,⟨⟨(R u65 Z69 65),Z1589,(R u126 (R u121 Z2996 121) 126),Z6360⟩,⟨Z631,Z1818,Z3611,(R Z6762 u116 116)⟩,⟨Z961,Z2259,(R (R Z5206 u26 26) u90 90),(R Z7290 u116 116)⟩,⟨(R Z1206 u56 56),Z2623,Z5667,(R Z1206 u56 56)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z3097 u28 28) u64 64),Z6452⟩,⟨(R u7 Z719 7),(R u104 Z1857 104),Z3733,(R Z6839 u28 28)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R u45 (R Z2319 u37 37) 45) u46 46) u61 61),(R (R Z5347 u26 26) u90 90),(R Z7586 u116 116)⟩,⟨Z1359,(R u20 Z2675 20),(R (R Z5810 u43 43) u107 107),Z1359⟩⟩,⟨⟨(R u65 Z422 65),(R u65 Z1698 65),(R u126 Z3209 126),(R Z6568 u28 28)⟩,⟨(R u80 Z788 80),(R u71 Z2016 71),Z3823,Z6889⟩,⟨Z1103,Z2454,(R (R (R (R Z5388 u26 26) u43 43) u90 90) u107 107),Z7631⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R u120 Z2856 120),Z6028,(R (R (R Z1441 u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1560,(R u121 Z2957 121),Z6248⟩,⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z1765,Z3386,Z6708⟩,⟨Z859,Z2183,Z3881,Z7141⟩,⟨(R u71 Z1161 71),(R Z2581 u54 54),Z5502,(R Z7830 u116 116)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z1594,(R u57 Z3022 57),Z6386⟩,⟨(R (R Z651 u69 69) u109 109),Z1826,Z3616,(R Z6796 u28 28)⟩,⟨(R (R Z968 u67 67) u84 84),Z2279,Z5234,Z7497⟩,⟨(R (R Z1229 u72 72) u84 84),Z2655,Z5692,(R (R Z1229 u72 72) u84 84)⟩⟩,⟨⟨(R u71 Z332 71),(R u80 Z1638 80),(R Z3120 u128 128),(R Z6472 u37 37)⟩,⟨(R u7 Z725 7),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),Z3739,Z6856⟩,⟨Z1051,(R u126 Z2393 126),(R (R Z5357 u26 26) u90 90),(R (R Z7591 u28 28) u37 37)⟩,⟨Z1375,(R u20 Z2682 20),Z5956,Z1375⟩⟩,⟨⟨(R u65 Z430 65),Z1706,(R (R Z3233 u61 61) u64 64),Z6592⟩,⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R u71 Z2022 71),Z3833,Z6893⟩,⟨Z1121,(R u80 Z2487 80),(R (R Z5402 u26 26) u90 90),(R Z7696 u28 28)⟩,⟨Z1461,(R u120 Z2860 120),(R Z6064 u28 28),Z1461⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1578,(R u121 Z2961 121),Z6264⟩,⟨(R u12 Z550 12),(R (R Z1791 u3 3) u43 43),Z3430,(R Z6738 u28 28)⟩,⟨Z909,Z2188,(R (R (R (R Z4943 u26 26) u43 43) u90 90) u107 107),Z7211⟩,⟨(R u71 Z1169 71),(R Z2607 u116 116),Z5522,(R u71 Z1169 71)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z1600,(R u121 Z3046 121),Z6408⟩,⟨(R u80 Z689 80),Z1833,Z3633,Z6814⟩,⟨(R u20 Z974 20),(R Z2289 u107 107),(R (R Z5283 u43 43) u107 107),(R Z7522 u28 28)⟩,⟨(R u121 Z1277 121),(R Z2661 u116 116),(R (R Z5759 u43 43) u107 107),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z340 7),(R u80 Z1649 80),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6500⟩,⟨(R u80 (R u71 Z740 71) 80),Z1977,Z3763,(R Z6867 u116 116)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u45 Z2415 45),(R (R (R (R Z5373 u26 26) u43 43) u90 90) u107 107),(R Z7596 u28 28)⟩,⟨Z1384,(R (R (R u53 Z2741 53) u54 54) u61 61),(R Z5990 u28 28),Z1384⟩⟩,⟨⟨(R u12 Z453 12),Z1736,(R Z3258 u128 128),Z6620⟩,⟨Z811,(R u120 (R u104 Z2073 104) 120),Z3860,Z6900⟩,⟨Z1126,(R u104 (R u80 Z2498 80) 104),(R (R Z5410 u26 26) u90 90),(R (R Z7739 u28 28) u116 116)⟩,⟨Z1498,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6130 u28 28),Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1584,(R u62 (R u57 Z2966 57) 62),(R Z6288 u116 116)⟩,⟨(R u45 Z609 45),(R Z1814 u67 67),Z3528,(R Z6746 u116 116)⟩,⟨(R (R Z914 u84 84) u90 90),(R u12 Z2255 12),Z4997,Z7244⟩,⟨(R u71 Z1175 71),(R Z2612 u116 116),Z5579,(R u71 Z1175 71)⟩⟩,⟨⟨(R Z268 u5 5),Z1604,(R u121 Z3059 121),Z6424⟩,⟨(R u80 Z693 80),Z1846,Z3675,(R Z6829 u28 28)⟩,⟨(R u20 Z982 20),(R (R Z2293 u76 76) u107 107),(R (R (R (R Z5331 u26 26) u43 43) u90 90) u107 107),(R Z7562 u116 116)⟩,⟨Z1341,Z2665,(R (R Z5800 u43 43) u107 107),Z1341⟩⟩,⟨⟨(R u1 Z398 1),(R u65 Z1689 65),(R u126 Z3204 126),(R Z6536 u28 28)⟩,⟨(R u71 Z748 71),(R u104 (R u71 Z2007 71) 104),Z3784,Z6884⟩,⟨Z1079,(R (R Z2450 u107 107) u109 109),(R (R Z5381 u26 26) u90 90),Z7615⟩,⟨Z1391,(R u126 Z2816 126),(R Z6008 u37 37),Z1391⟩⟩,⟨⟨(R Z488 u76 76),Z1752,Z3263,Z6644⟩,⟨(R u65 Z843 65),(R u121 Z2119 121),Z3868,(R Z7043 u28 28)⟩,⟨(R u7 Z1132 7),(R u57 (R u53 Z2518 53) 57),Z5429,(R Z7763 u28 28)⟩,⟨(R u126 Z1536 126),(R (R u57 Z2948 57) u61 61),(R Z6194 u28 28),(R u126 Z1536 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1553,(R u121 Z2954 121),Z6232⟩,⟨(R (R Z519 u3 3) u43 43),(R Z1760 u102 102),Z3373,(R Z6672 u37 37)⟩,⟨(R u65 Z853 65),Z2164,Z3878,Z7124⟩,⟨(R u7 Z1148 7),(R u121 Z2548 121),(R (R Z5476 u43 43) u107 107),(R (R Z7806 u37 37) u116 116)⟩⟩,⟨⟨(R u65 Z70 65),Z1590,(R u126 (R u121 Z2997 121) 126),(R Z6362 u28 28)⟩,⟨Z637,Z1820,Z3613,(R Z6769 u28 28)⟩,⟨(R (R Z964 u67 67) u84 84),(R u12 Z2260 12),Z5221,(R Z7358 u28 28)⟩,⟨(R u120 Z1212 120),Z2632,Z5671,(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3107,(R Z6456 u28 28)⟩,⟨(R u7 Z720 7),(R u104 Z1862 104),Z3735,(R Z6844 u28 28)⟩,⟨Z1023,(R (R (R u45 (R Z2320 u37 37) 45) u46 46) u61 61),(R (R Z5350 u26 26) u90 90),(R Z7588 u28 28)⟩,⟨Z1360,(R u20 Z2676 20),(R (R Z5816 u43 43) u107 107),Z1360⟩⟩,⟨⟨(R u65 Z424 65),(R u65 Z1700 65),(R (R u126 Z3210 126) u128 128),Z6572⟩,⟨(R u80 Z794 80),(R u71 Z2018 71),Z3824,Z6890⟩,⟨Z1113,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R (R Z5389 u26 26) u43 43) u90 90) u107 107),(R Z7648 u28 28)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u120 Z2857 120),Z6030,(R (R Z1442 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1566,(R u121 Z2958 121),Z6252⟩,⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z1787 u3 3) u43 43),Z3388,Z6713⟩,⟨Z864,Z2185,Z3882,(R (R Z7161 u37 37) u116 116)⟩,⟨(R u71 Z1163 71),(R Z2582 u54 54),Z5508,Z7831⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z1595,(R u57 Z3029 57),Z6392⟩,⟨Z652,Z1827,Z3618,(R Z6804 u116 116)⟩,⟨(R Z969 u67 67),Z2280,(R (R Z5249 u43 43) u107 107),(R Z7499 u116 116)⟩,⟨Z1235,Z2658,Z5700,Z1235⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R u80 Z1640 80),(R (R Z3123 u116 116) u128 128),Z6484⟩,⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3756,Z6859⟩,⟨(R Z1070 u69 69),(R (R Z2396 u102 102) u109 109),(R (R Z5358 u26 26) u90 90),(R Z7593 u28 28)⟩,⟨Z1376,(R u20 Z2686 20),Z5976,Z1376⟩⟩,⟨⟨(R u65 Z431 65),Z1712,(R (R Z3234 u61 61) u64 64),(R Z6596 u116 116)⟩,⟨(R u80 (R Z808 u72 72) 80),(R u71 Z2023 71),Z3837,Z6894⟩,⟨Z1123,(R u104 (R u80 Z2489 80) 104),(R (R Z5403 u26 26) u90 90),(R Z7728 u116 116)⟩,⟨Z1495,(R Z2877 u117 117),(R Z6080 u37 37),Z1495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1579,(R u121 Z2962 121),Z6268⟩,⟨(R u12 Z555 12),Z1794,Z3447,Z6739⟩,⟨(R (R Z911 u84 84) u90 90),Z2242,(R (R Z4946 u26 26) u90 90),(R Z7217 u28 28)⟩,⟨(R u71 Z1171 71),(R Z2608 u116 116),Z5527,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z1601,(R u121 Z3048 121),(R Z6410 u28 28)⟩,⟨(R u80 Z690 80),Z1834,Z3644,Z6815⟩,⟨(R u20 Z976 20),(R (R Z2290 u76 76) u107 107),Z5305,(R (R Z7529 u28 28) u116 116)⟩,⟨(R u121 Z1279 121),(R Z2662 u116 116),Z5769,(R u121 Z1279 121)⟩⟩,⟨⟨Z387,(R Z1654 u128 128),(R u126 Z3197 126),(R Z6512 u37 37)⟩,⟨(R u71 Z742 71),(R u7 Z1995 7),Z3775,(R (R Z6872 u37 37) u116 116)⟩,⟨(R (R Z1075 u69 69) u117 117),Z2437,(R (R Z5376 u26 26) u90 90),Z7601⟩,⟨Z1388,(R (R (R u53 (R Z2744 u37 37) 53) u54 54) u61 61),(R Z5992 u28 28),Z1388⟩⟩,⟨⟨Z473,Z1740,(R Z3259 u128 128),(R Z6622 u116 116)⟩,⟨(R u1 Z817 1),(R u104 (R (R Z2078 u72 72) u102 102) 104),Z3861,(R Z6961 u28 28)⟩,⟨Z1127,Z2507,(R (R Z5417 u26 26) u90 90),(R Z7750 u28 28)⟩,⟨Z1499,(R u57 Z2933 57),(R Z6148 u37 37),Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1585,(R u62 (R u57 Z2970 57) 62),Z6292⟩,⟨(R Z620 u5 5),(R (R Z1815 u67 67) u107 107),Z3531,Z6751⟩,⟨(R (R Z916 u84 84) u90 90),Z2256,(R (R Z5027 u43 43) u107 107),(R Z7253 u28 28)⟩,⟨Z1177,Z2613,Z5586,Z1177⟩⟩,⟨⟨Z290,Z1605,Z3071,(R Z6428 u37 37)⟩,⟨Z703,(R u104 Z1849 104),Z3677,Z6835⟩,⟨(R u20 Z983 20),(R Z2294 u76 76),(R (R Z5338 u26 26) u90 90),(R Z7578 u28 28)⟩,⟨Z1352,Z2669,(R (R Z5802 u43 43) u107 107),Z1352⟩⟩,⟨⟨(R u65 Z415 65),(R u65 Z1692 65),(R u126 Z3206 126),(R (R Z6548 u28 28) u37 37)⟩,⟨(R u71 Z749 71),(R u104 (R u71 Z2010 71) 104),Z3803,Z6885⟩,⟨Z1082,(R Z2451 u109 109),(R (R (R (R Z5383 u26 26) u43 43) u90 90) u107 107),(R Z7628 u116 116)⟩,⟨Z1392,Z2825,Z6014,Z1392⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z1753,Z3326,Z6652⟩,⟨(R u65 Z845 65),(R (R Z2131 u107 107) u109 109),Z3873,Z7096⟩,⟨(R u7 Z1137 7),(R u121 Z2535 121),Z5430,(R (R Z7764 u28 28) u116 116)⟩,⟨(R u126 Z1541 126),(R u121 Z2949 121),(R Z6196 u28 28),(R u126 Z1541 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1554,(R u121 Z2955 121),Z6240⟩,⟨Z531,(R Z1761 u102 102),Z3384,(R Z6694 u116 116)⟩,⟨(R u65 Z854 65),Z2166,Z3879,(R Z7126 u116 116)⟩,⟨(R u7 Z1149 7),(R Z2556 u117 117),(R (R Z5479 u43 43) u107 107),(R Z7813 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),Z1591,(R u57 Z3019 57),(R Z6364 u28 28)⟩,⟨(R (R Z647 u69 69) u109 109),Z1821,Z3614,Z6793⟩,⟨(R (R Z966 u67 67) u84 84),(R u12 Z2261 12),Z5223,Z7490⟩,⟨(R u120 Z1217 120),Z2635,(R (R Z5673 u43 43) u107 107),(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 Z330 71),(R u80 Z1635 80),(R (R Z3118 u116 116) u128 128),Z6460⟩,⟨(R u7 Z722 7),(R (R (R Z1919 u69 69) u102 102) u109 109),Z3737,(R (R Z6846 u28 28) u116 116)⟩,⟨(R u53 Z1032 53),(R u126 Z2386 126),(R (R Z5353 u26 26) u90 90),(R Z7589 u28 28)⟩,⟨Z1369,Z2680,Z5852,Z1369⟩⟩,⟨⟨(R u65 Z427 65),(R u65 Z1701 65),Z3231,Z6576⟩,⟨(R u80 Z800 80),(R u71 Z2019 71),Z3825,(R Z6891 u28 28)⟩,⟨Z1114,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5398 u26 26) u90 90),(R Z7688 u28 28)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u120 Z2858 120),Z6032,(R (R (R Z1444 u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1574,(R u121 Z2959 121),(R Z6256 u28 28)⟩,⟨(R (R Z545 u67 67) u107 107),(R Z1788 u3 3),Z3390,Z6735⟩,⟨(R u20 Z877 20),Z2186,Z3885,(R Z7168 u116 116)⟩,⟨(R u71 Z1165 71),Z2596,(R (R Z5512 u43 43) u107 107),(R Z7852 u116 116)⟩⟩,⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z1597,(R u57 Z3033 57),Z6400⟩,⟨(R u80 Z680 80),Z1828,Z3619,Z6807⟩,⟨(R u20 Z971 20),Z2282,Z5253,(R Z7512 u28 28)⟩,⟨(R u121 Z1274 121),Z2659,Z5707,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z335 7),(R u80 Z1644 80),(R u126 (R u121 Z3151 121) 126),Z6492⟩,⟨(R u80 (R u71 Z736 71) 80),(R (R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46) u54 54),Z3759,(R Z6861 u116 116)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2401,(R (R Z5361 u26 26) u90 90),(R Z7594 u28 28)⟩,⟨Z1378,(R u53 Z2732 53),Z5984,Z1378⟩⟩,⟨⟨Z436,(R u38 Z1724 38),Z3254,Z6600⟩,⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R u120 (R u104 Z2062 104) 120),Z3854,Z6898⟩,⟨Z1124,(R u104 Z2491 104),(R (R Z5406 u26 26) u90 90),(R Z7734 u28 28)⟩,⟨Z1496,(R u120 (R u104 Z2914 104) 120),Z6100,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1580,(R u121 Z2963 121),(R Z6272 u37 37)⟩,⟨(R u12 Z561 12),Z1797,Z3509,Z6740⟩,⟨(R (R Z912 u84 84) u90 90),Z2253,(R (R Z4950 u26 26) u90 90),Z7223⟩,⟨(R u71 Z1172 71),(R Z2610 u116 116),Z5544,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z1602,(R u121 Z3055 121),(R Z6412 u28 28)⟩,⟨(R u80 Z691 80),Z1838,Z3645,(R Z6816 u116 116)⟩,⟨(R u20 Z977 20),(R (R Z2291 u76 76) u107 107),(R (R (R (R Z5318 u26 26) u43 43) u90 90) u107 107),(R Z7530 u28 28)⟩,⟨(R u121 Z1280 121),(R Z2663 u116 116),Z5773,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z389 1),Z1659,(R u126 Z3198 126),Z6518⟩,⟨(R u71 Z745 71),(R u7 Z1996 7),Z3776,(R Z6879 u116 116)⟩,⟨Z1076,(R (R Z2448 u107 107) u109 109),(R (R Z5377 u26 26) u90 90),(R Z7603 u116 116)⟩,⟨Z1389,(R u126 (R u120 Z2809 120) 126),Z5996,Z1389⟩⟩,⟨⟨Z484,Z1741,(R Z3260 u128 128),Z6628⟩,⟨(R u1 Z823 1),(R u57 (R u45 Z2089 45) 57),Z3863,Z7039⟩,⟨Z1128,(R u57 Z2509 57),(R (R Z5422 u43 43) u107 107),(R (R Z7752 u28 28) u116 116)⟩,⟨(R u126 Z1530 126),(R u57 Z2940 57),Z6168,(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1586,(R u62 (R u57 Z2971 57) 62),Z6352⟩,⟨Z626,(R (R Z1816 u67 67) u107 107),Z3550,Z6753⟩,⟨(R u20 Z926 20),(R u12 Z2257 12),(R (R Z5198 u26 26) u90 90),(R Z7276 u116 116)⟩,⟨Z1182,Z2619,(R (R Z5623 u43 43) u107 107),Z1182⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z1606,(R (R Z3093 u28 28) u64 64),Z6440⟩,⟨Z705,(R u104 Z1851 104),Z3710,Z6836⟩,⟨(R u20 Z986 20),(R u45 Z2308 45),(R (R Z5340 u26 26) u90 90),Z7584⟩,⟨Z1353,(R u20 Z2670 20),(R (R Z5806 u43 43) u107 107),Z1353⟩⟩,⟨⟨(R u65 Z418 65),(R u65 Z1694 65),(R u126 Z3207 126),(R Z6554 u28 28)⟩,⟨(R u71 Z751 71),(R u104 (R u71 Z2012 71) 104),Z3805,Z6887⟩,⟨Z1088,(R Z2452 u107 107),(R (R (R (R Z5384 u26 26) u43 43) u90 90) u107 107),Z7629⟩,⟨Z1393,(R u53 Z2836 53),Z6016,Z1393⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z1754,Z3328,(R Z6661 u37 37)⟩,⟨(R u65 Z847 65),Z2151,Z3874,(R Z7097 u28 28)⟩,⟨(R u7 Z1143 7),(R u121 Z2541 121),Z5436,(R (R Z7768 u28 28) u116 116)⟩,⟨(R u126 Z1542 126),(R u121 Z2950 121),Z6200,(R u126 Z1542 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1557,(R u121 Z2956 121),Z6244⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z1764 u102 102),Z3385,(R Z6704 u116 116)⟩,⟨(R u65 Z856 65),Z2177,Z3880,(R Z7133 u28 28)⟩,⟨(R u71 Z1158 71),Z2576,(R (R Z5480 u43 43) u107 107),(R Z7828 u116 116)⟩⟩,⟨⟨Z141,Z1592,(R u57 Z3020 57),(R Z6380 u37 37)⟩,⟨(R (R Z649 u69 69) u109 109),Z1822,Z3615,Z6795⟩,⟨(R (R Z967 u67 67) u84 84),(R u12 Z2262 12),Z5230,(R Z7491 u28 28)⟩,⟨(R u120 Z1223 120),Z2652,(R (R Z5678 u43 43) u107 107),(R u120 Z1223 120)⟩⟩,⟨⟨(R u71 Z331 71),Z1637,(R (R Z3119 u116 116) u128 128),Z6468⟩,⟨(R u7 Z723 7),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),Z3738,(R Z6847 u28 28)⟩,⟨(R Z1044 u5 5),(R u126 Z2390 126),(R (R (R (R Z5354 u26 26) u43 43) u90 90) u107 107),(R Z7590 u28 28)⟩,⟨Z1372,(R u20 Z2681 20),(R Z5930 u37 37),Z1372⟩⟩,⟨⟨(R u65 Z428 65),(R u65 Z1704 65),(R (R Z3232 u61 61) u64 64),(R Z6580 u37 37)⟩,⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R u71 Z2021 71),Z3830,Z6892⟩,⟨Z1119,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R Z5401 u26 26) u90 90),(R (R Z7695 u28 28) u116 116)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u120 Z2859 120),Z6052,(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1577,(R u121 Z2960 121),Z6260⟩,⟨(R u12 Z548 12),(R (R Z1790 u3 3) u43 43),Z3425,Z6737⟩,⟨Z897,Z2187,(R (R Z4921 u26 26) u90 90),Z7202⟩,⟨(R u71 Z1167 71),Z2605,Z5519,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z1598,(R u121 Z3045 121),Z6404⟩,⟨(R u80 Z682 80),Z1832,Z3620,(R Z6808 u28 28)⟩,⟨(R u20 Z973 20),Z2285,(R (R Z5268 u43 43) u107 107),(R Z7520 u116 116)⟩,⟨(R u121 Z1276 121),(R Z2660 u116 116),(R (R Z5754 u43 43) u107 107),(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z337 7),(R u80 Z1646 80),(R u126 (R u121 Z3157 121) 126),(R Z6496 u28 28)⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),Z3762,Z6865⟩,⟨(R (R Z1073 u69 69) u117 117),(R u45 Z2404 45),(R (R Z5362 u26 26) u90 90),(R (R Z7595 u28 28) u116 116)⟩,⟨Z1381,(R (R (R u53 (R Z2740 u37 37) 53) u54 54) u61 61),Z5988,Z1381⟩⟩,⟨⟨Z440,(R u38 Z1729 38),Z3257,Z6614⟩,⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R u120 (R u104 Z2064 104) 120),Z3859,(R Z6899 u116 116)⟩,⟨Z1125,(R u104 (R u80 Z2495 80) 104),(R (R Z5407 u26 26) u90 90),(R Z7737 u28 28)⟩,⟨Z1497,(R u120 (R u104 Z2920 104) 120),Z6114,Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1583,(R u121 Z2964 121),Z6284⟩,⟨Z599,(R (R Z1813 u67 67) u107 107),Z3519,Z6741⟩,⟨(R Z913 u84 84),Z2254,Z4953,(R Z7225 u116 116)⟩,⟨(R u71 Z1174 71),Z2611,(R (R Z5558 u43 43) u107 107),(R u71 Z1174 71)⟩⟩,⟨⟨(R u38 Z267 38),Z1603,(R u121 Z3057 121),Z6416⟩,⟨(R u80 Z692 80),(R u104 Z1845 104),Z3651,(R Z6819 u28 28)⟩,⟨(R u20 Z980 20),(R (R Z2292 u76 76) u107 107),(R (R Z5326 u26 26) u90 90),(R Z7544 u116 116)⟩,⟨(R Z1282 u90 90),(R Z2664 u116 116),Z5788,(R Z1282 u90 90)⟩⟩,⟨⟨(R u1 Z392 1),(R u1 Z1663 1),(R u126 Z3199 126),Z6532⟩,⟨(R u71 Z746 71),(R u7 Z1997 7),Z3782,(R Z6881 u116 116)⟩,⟨Z1077,(R (R Z2449 u107 107) u109 109),(R (R Z5380 u26 26) u90 90),Z7614⟩,⟨Z1390,(R u126 (R u120 Z2813 120) 126),Z6004,Z1390⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z1746,(R Z3261 u128 128),(R Z6632 u37 37)⟩,⟨(R u65 Z840 65),(R u121 Z2117 121),Z3864,Z7040⟩,⟨Z1129,(R u57 (R u53 Z2512 53) 57),Z5426,(R Z7753 u28 28)⟩,⟨(R u126 Z1535 126),(R u57 Z2945 57),Z6188,(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1588,(R u126 (R u121 Z2992 121) 126),Z6356⟩,⟨Z628,(R (R Z1817 u67 67) u107 107),Z3610,(R Z6754 u28 28)⟩,⟨Z958,(R u12 Z2258 12),(R (R (R (R Z5199 u26 26) u43 43) u90 90) u107 107),(R Z7288 u116 116)⟩,⟨(R u20 Z1193 20),Z2620,Z5652,(R u20 Z1193 20)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3094 u28 28) u64 64),Z6448⟩,⟨(R u7 Z716 7),(R u104 Z1855 104),Z3713,(R Z6837 u116 116)⟩,⟨(R u20 Z989 20),(R (R (R u45 (R Z2316 u37 37) 45) u46 46) u61 61),(R (R (R (R Z5343 u26 26) u43 43) u90 90) u107 107),Z7585⟩,⟨Z1358,Z2674,(R (R Z5809 u43 43) u107 107),Z1358⟩⟩,⟨⟨(R u65 Z421 65),(R u65 Z1695 65),(R u126 Z3208 126),(R (R Z6562 u28 28) u116 116)⟩,⟨(R u80 Z787 80),(R u104 (R u71 Z2013 71) 104),Z3806,Z6888⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z2453 u107 107) u109 109),(R (R (R (R Z5385 u26 26) u43 43) u90 90) u107 107),(R Z7630 u116 116)⟩,⟨Z1427,(R Z2850 u56 56),(R Z6024 u116 116),Z1427⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z1758,Z3337,(R Z6664 u37 37)⟩,⟨(R u65 Z849 65),(R Z2157 u46 46),Z3875,Z7103⟩,⟨(R u7 Z1145 7),(R u121 Z2542 121),Z5441,Z7799⟩,⟨(R u126 Z1546 126),(R u121 Z2951 121),(R Z6212 u37 37),(R u126 Z1546 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14205 ok14205)
