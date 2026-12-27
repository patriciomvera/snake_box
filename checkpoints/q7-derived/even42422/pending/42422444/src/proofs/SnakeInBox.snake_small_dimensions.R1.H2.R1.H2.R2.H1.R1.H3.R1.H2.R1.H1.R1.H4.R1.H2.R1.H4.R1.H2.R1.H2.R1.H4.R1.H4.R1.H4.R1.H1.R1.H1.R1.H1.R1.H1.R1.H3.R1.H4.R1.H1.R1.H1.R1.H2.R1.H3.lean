import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s39273 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7010456384819777716246) (lf 155653)) (node (lf 10625612834976808796176) (lf 94568469331996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 981886979388653626) (lf 15235326147) (lf 15235326147)) (node (lf 134155989721284) (lf 138001058578458) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 1400971) (lf 3506553) (lf 972878685722574886) (lf 1400971)) (node (lf 57727649128457) (lf 8634112140179386712092) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906183) (lf 8412724213885960978504) (lf 128107668906183) (lf 128107668906183)) (node (lf 1126030764498763978) (lf 138001058758704) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 14161240211) (lf 837764092583575563) (lf 8191246185913173721150) (lf 14161240211)) (node (lf 11879702701) (lf 1117015860944044072) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 8486529217773582450784) (lf 48933972369429) (lf 48933972369429)) (node (lf 136356019617974) (lf 16443572328) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 120407194837147) (lf 119855827861590) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 9150638997438796218412) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 16442818572) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3408215) (lf 7305766419586253045782) (lf 1597575)) (node (lf 15101075617) (lf 8412553052910864777244) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 136351925076026) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 138001058627616) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 85770966990876) (lf 855785095679164458) (lf 253969)) (node (lf 8633913991695816810634) (lf 900819985864507432) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12175256455500754599946) (lf 8265123246295321624660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411994831) (lf 134703329247300) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47832446984211) (lf 1026920777309929483) (lf 127557845188696) (lf 47832446984211)) (node (lf 12550824083) (lf 8264961094718503436332) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070629994644) (lf 16443179131) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007707) (lf 76974940848136) (lf 1007707) (lf 1007707))) (node (node (lf 15944730714125) (lf 1117012562409111563) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 8486367065097252634678) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195727) (lf 1130500273425743892) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 7969714092754625363980) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 6494019610548032061466) (lf 4630683653)) (node (lf 6778363945) (lf 8265042150715703230492) (lf 6778363945) (lf 6778363945)) (node (lf 56630151028807) (lf 981890277923536960) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 134702523793446) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433759) (lf 1026906483658555403) (lf 111062486171696) (lf 1433759)) (node (lf 103365905588394) (lf 954868679756480552) (lf 103365905588394) (lf 103365905588394)) (node (lf 13557596300) (lf 128657088397396) (lf 13557596300) (lf 13557596300)) (node (lf 811059) (lf 1130514569895690302) (lf 811059) (lf 811059))) (node (node (lf 12416458903) (lf 12482723851) (lf 12416458903) (lf 12416458903)) (node (lf 101717107957911) (lf 8633941012189639344172) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 134702523547656) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 6493974564656153624584) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 15435874315) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144299327662) (lf 116560447045686) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025179297) (lf 1130534358286712852) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260721) (lf 82473304375316) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3539307) (lf 104464342564896) (lf 1630343)) (node (lf 127005875298467) (lf 1116978477548617756) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 126456722931776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425608) (lf 1130500274902138922) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879587985) (lf 9060401192) (lf 999907981276201030) (lf 11879587985)) (node (lf 11879702699) (lf 1026937269984591912) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 15301640278) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1103500669249847366) (lf 1859763) (lf 1859763))) (node (node (lf 972865490509791368) (lf 1053952273028038728) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653868811560468630) (lf 1008900880974135340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 1130534357481406472) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 891813890416492552) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 1035913683047612444) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 128655075131446) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 16442900502) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 96766955749396) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 87970996813846) (lf 286731)) (node (lf 106113677910173) (lf 7822239228152575868956) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 8634058113476532584506) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1130512368456482842) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 107763280150566) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 136349911810076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 123158724870216) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742821) (lf 1103492971191943216) (lf 7315742821) (lf 7315742821))) (node (node (lf 5704425491) (lf 981879282806915083) (lf 8191327250706466537534) (lf 5704425491)) (node (lf 11879686289) (lf 1117018059967332392) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731908) (lf 9150621011627589025888) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 206716307161176) (lf 1103503968992739416) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120407194820755) (lf 125351037157387) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150619963546) (lf 7822257256844736544822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020317460381850) (lf 1130531059214909452) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162395) (lf 82472767504396) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3391835) (lf 108861718052886) (lf 1335443)) (node (lf 319523) (lf 7379562406379015110684) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 8265042170506912530496) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 1130512368859136032) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590002182) (lf 819740897712504839) (lf 972878685991010346) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 1026920777309929512) (lf 3288703019) (lf 3288703019)) (node (lf 13893198019) (lf 8412724220483030745172) (lf 13893198019) (lf 13893198019)) (node (lf 15973810352) (lf 2007224) (lf 15973810352) (lf 15973810352))) (node (node (lf 10256777044238822162438) (lf 900822184887795723) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 1103464381204840456) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056379) (lf 81372987424776) (lf 2056379) (lf 2056379))) (node (node (lf 10478164982626875818004) (lf 1026943869403299936) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 96111964126363120197550110) (lf 900819986804178998) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269373598) (lf 1130507970007253012) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162407) (lf 96766418878476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 12349292570) (lf 13221568645)) (node (lf 827437) (lf 954848888681562140) (lf 827437) (lf 827437)) (node (lf 98530627489893313900199942) (lf 12885606464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139051561) (lf 1130512369261789222) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187857) (lf 1116978477548142603) (lf 882809992917844030) (lf 1187857)) (node (lf 103365905588364) (lf 1035933474257109032) (lf 103365905588364) (lf 103365905588364)) (node (lf 6375989323) (lf 1035947767908483158) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1130525565012131902) (lf 2056437) (lf 2056437))) (node (node (lf 14564139159) (lf 105562176667712) (lf 14564139159) (lf 14564139159)) (node (lf 101717107859607) (lf 8043681230626878980140) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1103489669972656136) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 828753600028393480) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 15704612970) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 860289795624386718) (lf 1116992771199778870) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709958062240) (lf 1103473178237517846) (lf 123709958062240) (lf 123709958062240)) (node (lf 3424565) (lf 7453178241490100633620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 8560181050895361425440) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 8486484144393913319452) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 8265096218100487585864) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565173323) (lf 1130511270018580522) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1812111379) (lf 125353386082344) (lf 14497022040) (lf 1812111379)) (node (lf 11745452199) (lf 14227767336) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 16643981398) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 1130534361642156102) (lf 2007269) (lf 2007269))) (node (node (lf 972878685320413320) (lf 13422911560) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711688377) (lf 8265123224305089069100) (lf 16711688377) (lf 16711688377)) (node (lf 52233044189211) (lf 1130491476795719692) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260685) (lf 1071957875511640072) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 6715389547731715719196) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305118384) (lf 8265006138411358617658) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1103503964563554326) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 828759098526138390) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 8412535038512355262492) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530236715075) (lf 8634085135074296856634) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214755541699262988326) (lf 1103500666297057306) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95118293082253) (lf 3473789) (lf 111061815083046) (lf 95118293082253)) (node (lf 102816082665643) (lf 900814488306286632) (lf 102816082665643) (lf 102816082665643)) (node (lf 972888033719779464) (lf 128656283091016) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833871) (lf 1103500667773452336) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295408787) (lf 1053936877918584843) (lf 127556503011396) (lf 14295408787)) (node (lf 450611) (lf 15435874344) (lf 450611) (lf 450611)) (node (lf 12544200349672429617172) (lf 9150621013826612281444) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 136904835801273) (lf 1130531064717836382) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043492070650799079562) (lf 136348502523990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 8412553067204515938358) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 1103466581033435156) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 7305604284502109274124) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3178845) (lf 6125039693076896153626) (lf 1089541)) (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 954868679890862144) (lf 15369543813) (lf 15369543813)) (node (lf 9076843046387410583718) (lf 1103500666699710496) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433745) (lf 954848891969896476) (lf 855785096081817648) (lf 1433745)) (node (lf 3288702989) (lf 12214255656) (lf 3288702989) (lf 3288702989)) (node (lf 15772246211) (lf 123159530176596) (lf 15772246211) (lf 15772246211)) (node (lf 1007735) (lf 134705074077790) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 102260353220619) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 8412553061706957799468) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 1103469878763061256) (lf 65426780905495) (lf 65426780905495)) (node (lf 208915397443676) (lf 82472499068936) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 88521223397525) (lf 1117015861950873696) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405495) (lf 109963377180726) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 1130512368053829652) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 108861046964236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3408231) (lf 118757591285786) (lf 1105927)) (node (lf 56628540153895) (lf 8486457122796149047324) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 9150566950839874437184) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659657) (lf 16845684774) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731785) (lf 100064618266664) (lf 999903583229689918) (lf 2214731785)) (node (lf 4228259887) (lf 1008916274136809512) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1026943867054456918) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 16443277380) (lf 2056439) (lf 2056439))) (node (node (lf 12416360585) (lf 1116998269764829248) (lf 12416360585) (lf 12416360585)) (node (lf 105015642742935) (lf 109962706092076) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930389) (lf 16442785800) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 8560036922513145774088) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 837755296490520604) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 8412724203990356328502) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 134702523662358) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7010483405318030360596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900799099506311300) (lf 3506547) (lf 127554087092256) (lf 900799099506311300)) (node (lf 2751782921) (lf 8412724189696705167388) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 116561655005256) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 16443064362) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 136348502523944) (lf 999917876880851032) (lf 10134659219)) (node (lf 16040452263) (lf 126450683002920) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 123159932829786) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 1130525565817438282) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 1026937272333533268) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 8412724198492798189612) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 1130496974353940492) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 7969885227341442498568) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 7822194192156302082076) (lf 12819095703) (lf 12819095703)) (node (lf 869298094524989600) (lf 8486403096093294919738) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315726437) (lf 1130534358420930582) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 118757188632596) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 8191147084731138834454) (lf 1335429)) (node (lf 106113677893777) (lf 7084387479601361141788) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490495683) (lf 8634112156672061128762) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777095) (lf 1130494776672829472) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10537246853) (lf 9060024331) (lf 8191327237512327004198) (lf 10537246853)) (node (lf 129205167055019) (lf 1053936877918584872) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044953874296242312) (lf 1026937269984608340) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943823) (lf 1130531061630828592) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408773) (lf 900819990092513334) (lf 8191327255104513048646) (lf 14295408773)) (node (lf 12550856883) (lf 6863008545114027376684) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109380) (lf 136354743648356) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9187586568371679461560) (lf 5682227753418909384712) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1286173) (lf 1008926169741606923) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 7379562420672666271798) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1103473178103300116) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 6125039685380314759180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 87971265249306) (lf 4630585349)) (node (lf 1017911383730471075) (lf 9150449837458353291292) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 43435608825923) (lf 8486457142587358347328) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500755045) (lf 1130534359092019232) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695883) (lf 85771235803164) (lf 107763951239216) (lf 1695883)) (node (lf 103915728511147) (lf 1026922976333217832) (lf 103915728511147) (lf 103915728511147)) (node (lf 13624713357) (lf 125358553464916) (lf 13624713357) (lf 13624713357)) (node (lf 1007715) (lf 134706147819630) (lf 1007715) (lf 1007715))) (node (node (lf 10134659209) (lf 1053944574500093959) (lf 10134659209) (lf 10134659209)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1103475376321282056) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 6272586614173472079880) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 1117018059967332363) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691372703) (lf 8412670160794827784246) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348696) (lf 16845537300) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326251) (lf 122055186694156) (lf 3326251) (lf 3326251)))) (node (node (node (lf 581639) (lf 3391851) (lf 96767761055776) (lf 581639)) (node (lf 88859811084653856798556166) (lf 1008892084881113116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927851487757353094) (lf 9150593972437638709312) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712016101) (lf 1130525563401519142) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715085) (lf 105562176487464) (lf 13154844740) (lf 10805715085)) (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 15033172054) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 1130525565414785092) (lf 2056419) (lf 2056419))) (node (node (lf 14563942537) (lf 109960223178824) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651925158) (lf 8634031084182186917932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1103503963624030216) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 7305703361494888349704) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 85767678656540) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 8634103147273783115830) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 1130511268676403222) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 8560036929110215540756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 352267) (lf 3408249) (lf 96768163708966) (lf 352267)) (node (lf 57727112241161) (lf 123155772080156) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098123534404) (lf 1117002666804428872) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 109412288167125515646877738) (lf 1103509463463952426) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10403111059) (lf 327691) (lf 107764890763326) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 1026940568519524392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 8634112174264247173210) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 14496522328) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897477251082) (lf 1053958868151468043) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105016045559963) (lf 8634103141776224976940) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584816600607743361050) (lf 1130511268005314572) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 122054918258696) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8486457139288823463994) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 1130494776270176282) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342661) (lf 8560289130689348747284) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 84672461881366) (lf 286725)) (node (lf 10625756950164884652048) (lf 6863008536317934354460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 1053944574500323386) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1130507970409906202) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3539321) (lf 999900283486847014) (lf 1663115)) (node (lf 1400875) (lf 126454307012636) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 8486511190180933402696) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126030764498763946) (lf 1130507971886301232) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 7748434236364146507923) (lf 900814492534374444) (lf 8560181067388035842110) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 15033172008) (lf 12953460911) (lf 12953460911)) (node (lf 51132995625029) (lf 8634103170363527299168) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 16846225512) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 123154362794070) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 128654404042796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021967331868874) (lf 16845471756) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3424599) (lf 7969849206241004863510) (lf 1204363)) (node (lf 123708011454609) (lf 8633913981795782049820) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295834821) (lf 7822320312737077985344) (lf 14295834821) (lf 14295834821)) (node (lf 131407143526567) (lf 1103486373048336416) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 774704900767711239) (lf 882806693443436586) (lf 647185)) (node (lf 8633913990596238000266) (lf 954863182198259752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328513094792527882) (lf 8412697198885266473044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1076488969238724782) (lf 134703463465030) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 47832447049751) (lf 1035927978913873974) (lf 130856380121176) (lf 47832447049751)) (node (lf 837769598262853778) (lf 8412535047308448284716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775721031) (lf 1130480481410842632) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 5682263782215928414216) (lf 1007675) (lf 1007675))) (node (node (lf 51129237069845) (lf 14630838362) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738356244511) (lf 9150449851752004452406) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195679) (lf 134702523645972) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 91268860657676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3539297) (lf 828755800259641370) (lf 565253)) (node (lf 335877) (lf 8486403079600620503068) (lf 335877) (lf 335877)) (node (lf 56630687899719) (lf 1008911876090413120) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 138001058676774) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695903) (lf 1035913685262712860) (lf 118759067680816) (lf 1695903)) (node (lf 96768634470540) (lf 105558888153128) (lf 96768634470540) (lf 96768634470540)) (node (lf 1605772) (lf 136353669906516) (lf 1605772) (lf 1605772)) (node (lf 679987) (lf 16443228222) (lf 679987) (lf 679987))) (node (node (lf 14563942551) (lf 900825487650652224) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091751) (lf 9150449846254446313516) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 138001058430984) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 828750301493461000) (lf 3252619) (lf 3252619))) (node (node (lf 720662262378037388) (lf 1117021358502264843) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299327646) (lf 981884780365398070) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101313240) (lf 1130488178931875862) (lf 15101313240) (lf 15101313240)) (node (lf 3309873) (lf 6125012668180596998164) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3211631) (lf 107762877497376) (lf 1122313)) (node (lf 127005875364007) (lf 10469687324) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 128655746220096) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 138001058709546) (lf 1925227) (lf 1925227))) (node (node (lf 792721505079361672) (lf 9328836648) (lf 1044943977549987910) (lf 792721505079361672)) (node (lf 11879702695) (lf 1035944469373550632) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1117019159478976598) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1103503967784779846) (lf 1728691) (lf 1728691))) (node (node (lf 972878685320429716) (lf 1117002667811340360) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526455) (lf 1026915279752052780) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454554312) (lf 1130484879725854732) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 12349145096) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 1053928081825529884) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171361) (lf 136351656640566) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 16845553686) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 12349243412) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 91269531746326) (lf 286739)) (node (lf 123705863954589) (lf 819740899860201500) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 119859250413626) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130514567479771162) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 7969876236634862157862) (lf 9887652990688889487364)) (node (lf 90068884532267570048622602) (lf 819749693805658152) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128106595131529) (lf 8486529204579442917448) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742765) (lf 1130514568956166192) (lf 7315742765) (lf 7315742765))) (node (node (lf 5704491029) (lf 1008900880973791239) (lf 108864805060676) (lf 5704491029)) (node (lf 12953460881) (lf 15301640232) (lf 12953460881) (lf 12953460881)) (node (lf 12544200349672429731860) (lf 126458870415456) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 206716307046488) (lf 1130525566756962392) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 120409073901723) (lf 125353654517846) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224218816401005428890) (lf 837769592020877366) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321755) (lf 1130534357749841932) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 6125012663782550487052) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3440987) (lf 8191246163922941165590) (lf 1597587)) (node (lf 352291) (lf 7822284264148849655836) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 8412616123096857378880) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266394310) (lf 1130514567882424352) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187979) (lf 819740903148535836) (lf 8781505956480817807402) (lf 1187979)) (node (lf 26941055131661) (lf 1035927976698888232) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698537163) (lf 8486511196778003169364) (lf 14698537163) (lf 14698537163)) (node (lf 1949872) (lf 2056376) (lf 1949872) (lf 1949872))) (node (node (lf 10256777044239291965446) (lf 954865381221548039) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307680295) (lf 7084387488397454164012) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 1130485978969063432) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007725) (lf 8191020976244990836744) (lf 1007725) (lf 1007725))) (node (node (lf 10478164982626875817996) (lf 1026943867054456843) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11732417495893935505438) (lf 8265042165009354391606) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926708908190) (lf 1103489670777962516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 7969786150348663422988) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 999900282681540634) (lf 10000375941)) (node (lf 827397) (lf 8043735265026314502172) (lf 827397) (lf 827397)) (node (lf 98531217785703672605851654) (lf 8412697187890150195264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 1103492970520854566) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 891817192172601406) (lf 1140957193)) (node (lf 1433647) (lf 1053947873035026472) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1053962166686400598) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1103509464806129726) (lf 2007267) (lf 2007267))) (node (node (lf 10805747849) (lf 1026926277217255488) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669479) (lf 8265042159511796252716) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 1103490769484300296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 7305658325498614562824) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413179532) (lf 16643981323) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 12214517814) (lf 1581121) (lf 1581121)) (node (lf 15101264032) (lf 1130494776001740822) (lf 15101264032) (lf 15101264032)) (node (lf 3473717) (lf 84672327663636) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 111061412429856) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 8634058096983858167836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 8412670170690432434248) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930564976683) (lf 1103490771766001706) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5570207763) (lf 125351036780555) (lf 14899675230) (lf 5570207763)) (node (lf 12819226795) (lf 119852807929896) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 8412724223781565628506) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 16443326538) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 116557292945492) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 8412697176895033917484) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398278219) (lf 1103473177566429196) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293453) (lf 104462731952136) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 6862963500321660567580) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118368) (lf 8633941019886220738618) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930162520133) (lf 1130525562327777302) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375425) (lf 108861583835156) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 7305703369191469744150) (lf 1106053)) (node (lf 10805813393) (lf 8486322014807327686684) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021443) (lf 123157785346106) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118569510) (lf 1130525562596212762) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10537279629) (lf 3506557) (lf 118758396592166) (lf 10537279629)) (node (lf 102815948431523) (lf 954857684640038952) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044945627757707400) (lf 136352864600136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503516619794991923246) (lf 1130522265537675312) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670547) (lf 1116987274648551468) (lf 118760544075846) (lf 117108525670547)) (node (lf 483379) (lf 1117021358502264872) (lf 483379) (lf 483379)) (node (lf 119311307530389) (lf 126459138850916) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521933528) (lf 1130534363252768862) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8043618172539944263818) (lf 1106006) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 8486340043499488362550) (lf 12685107357) (lf 12685107357)) (node (lf 6510321693) (lf 1130488178797658132) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 84671790792716) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3277151) (lf 6272613645666841002010) (lf 872488965)) (node (lf 15235080355) (lf 8412580074508629049372) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 8043735284817523802176) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 1130522264463933472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695889) (lf 954848888546885643) (lf 891813893100847152) (lf 1695889)) (node (lf 7315267629) (lf 954865381221548072) (lf 7315267629) (lf 7315267629)) (node (lf 15772377291) (lf 8486529211176512684116) (lf 15772377291) (lf 15772377291)) (node (lf 974947) (lf 138003608961118) (lf 974947) (lf 974947))) (node (node (lf 12282224791) (lf 981886979388424203) (lf 12282224791) (lf 12282224791)) (node (lf 65425170161703) (lf 8633913990591875072044) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 1130491476527284232) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056381) (lf 7969669054559328321544) (lf 2056381) (lf 2056381))) (node (node (lf 88521223397517) (lf 15033491552) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405487) (lf 954863182332723254) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690051161) (lf 1130514567077117972) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195179) (lf 8191246158425383026700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3457383) (lf 6494001599448057430048) (lf 73735)) (node (lf 30239724199971) (lf 8634031075386093895708) (lf 30239724199971) (lf 30239724199971)) (node (lf 113812943986883) (lf 119859653066816) (lf 113812943986883) (lf 113812943986883)) (node (lf 16712016103) (lf 1103500667102363686) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 100059182333963) (lf 1044939579503476798) (lf 3288473609)) (node (lf 7449485359) (lf 1026930672914726952) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1035951066443415638) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 16845930564) (lf 2023651) (lf 2023651))) (node (node (lf 14563844233) (lf 12885426187) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322663) (lf 8043735273822407524396) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 16845438984) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 828755799051681800) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 864776894657396764) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 8486511180285328752694) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806339) (lf 138001058545686) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 7305631310497920057364) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3539315) (lf 7969759143044550311974) (lf 1138699)) (node (lf 7046766631) (lf 8486511165991677591580) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 1008916274136924232) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 16845717546) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 136347495235595) (lf 1044953873154637912) (lf 10403094675)) (node (lf 16040583343) (lf 136347495612456) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 8634103167064992415834) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 1130531063375659082) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 1026937269984591883) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 8634085127377715462188) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 1103478675124649996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 8191246156226359771144) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 774704903586414620) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8633977048683239768122) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1103469879971020826) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 122055723565076) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 12349259798) (lf 1597573)) (node (lf 123705863938193) (lf 7822257242551085383708) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853827) (lf 126456320278586) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 1130496975696117792) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11610988677) (lf 102263909990407) (lf 8560262118987189125158) (lf 11610988677)) (node (lf 129205167022243) (lf 11543085096) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 1053958868151484500) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1130534360165761072) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670533) (lf 954863185621057590) (lf 8560262136579375169606) (lf 117108525670533)) (node (lf 12282388643) (lf 7379517379178834346028) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070630109332) (lf 128658296356966) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1121530463204868280) (lf 5903588682303826657288) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888236565) (lf 1026940568519524363) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 7822284278442500816950) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034775) (lf 1130494775867523092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 7010483400919983849484) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 7969714100451206758426) (lf 1409392645)) (node (lf 335907) (lf 105563585773596) (lf 335907) (lf 335907)) (node (lf 47833655337027) (lf 8634031095177303195712) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498697) (lf 1130496976098770982) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302663) (lf 981870486713761803) (lf 108863462883376) (lf 1302663)) (node (lf 97318390292621) (lf 1053944574500093992) (lf 97318390292621) (lf 97318390292621)) (node (lf 1654980) (lf 9150621005030519259220) (lf 1654980) (lf 1654980)) (node (lf 1007699) (lf 138004682702958) (lf 1007699) (lf 1007699))) (node (node (lf 12416376981) (lf 1053944574500093963) (lf 12416376981) (lf 12416376981)) (node (lf 11437512780695877238806) (lf 7822284272944942678060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 1130496974085505032) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 828747002958528520) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 15301927012) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 8486457137089800208438) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517664) (lf 1103500665894404116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178801) (lf 127552744914956) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3441003) (lf 855785095008075808) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 1026906483659030556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 123158187999296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 1130531060959739942) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879456909) (lf 109960223064104) (lf 1044942878038360132) (lf 11879456909)) (node (lf 4228243495) (lf 116554004594728) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1035953265466703958) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 1130514570432561222) (lf 2056403) (lf 2056403))) (node (node (lf 14564139169) (lf 1008916276754251848) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651925142) (lf 9150539918246993887276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 1130525561388253192) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 96766150443016) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 981870486713860124) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 125356540198966) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1103490770423824406) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 7453250299084138692628) (lf 3391803) (lf 3391803)))) (node (node (node (lf 614411) (lf 3424633) (lf 7969786164642314584102) (lf 614411)) (node (lf 3288670217) (lf 8634103132980131954716) (lf 3288670217) (lf 3288670217)) (node (lf 12101532535098123534344) (lf 13422477384) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 109412288176132714901618730) (lf 1130531061228175402) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 12013723795) (lf 1138728) (lf 8191237178713918963774) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 14630469672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 126458467762266) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 16846094424) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 1117009263874179083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399648939) (lf 9150611975841031946284) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066955) (lf 1130512367516958732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 127552476479496) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293663) (lf 8486276978811053899804) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 8634031091878768312378) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867797004484) (lf 1130496975293464602) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162439) (lf 5903651740395191353366) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 828750302432985110) (lf 548869)) (node (lf 10625756967207516225552) (lf 7084369465202851627036) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 1116994970223034426) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 1103489671180615706) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3187075) (lf 1071957877524906022) (lf 1155085)) (node (lf 58827831877675) (lf 9150638988642703196188) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595147913) (lf 8634085142770878251080) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498567338) (lf 1103490772168654896) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1220629) (lf 954857684640038923) (lf 118760007204926) (lf 1220629)) (node (lf 106114751766673) (lf 1035953265466703912) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 9150612004428334268512) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264484952) (lf 16443621486) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120407060603027) (lf 123154631229526) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227824150620029098) (lf 136350985551916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868826) (lf 1103500665357533196) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277079) (lf 7305577262904345001996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3490135) (lf 8191210135125922136086) (lf 1335435)) (node (lf 8265006124671624773776) (lf 9150422815860589019164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369576645) (lf 900825484362317888) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941383) (lf 1130507970812559392) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385055) (lf 774704906874748956) (lf 891813892698193962) (lf 385055)) (node (lf 8633913991695749628042) (lf 100061329932328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175328519692063694858) (lf 9150566961834990714964) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040927409) (lf 138001998348358) (lf 16040927409) (lf 16040927409))) (node (node (lf 10256632915856606773254) (lf 12214919222) (lf 127558247841886) (lf 10256632915856606773254)) (node (lf 417813) (lf 8486322023603420708908) (lf 417813) (lf 417813)) (node (lf 52232775720983) (lf 1103463281693196296) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056427) (lf 5903624711100845686792) (lf 2056427) (lf 2056427))) (node (node (lf 18143888187405) (lf 14630469643) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 105565330604086) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269373646) (lf 138001058529300) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195173) (lf 8191102043237306908684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 7453250302382673575962) (lf 9463472261)) (node (lf 827433) (lf 9150485866255372320796) (lf 827433) (lf 827433)) (node (lf 56630687883331) (lf 1026926274868330560) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 1130507971215212582) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695919) (lf 1053928083772227612) (lf 8191327243009885143088) (lf 1695919)) (node (lf 846773498580123788) (lf 981890277923356712) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1008926169741606998) (lf 1695823) (lf 1695823)) (node (lf 13651140118577370775602) (lf 16845881406) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12416376969) (lf 954868683179196480) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1103486371437723656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 7305631303900850290696) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228692) (lf 15704580202) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144299262110) (lf 1008906378532274230) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709958062240) (lf 1103469879702585366) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375413) (lf 7010456383720266088468) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 108862389141536) (lf 40134926016521)) (node (lf 819750800901554310) (lf 8265123215508996046876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 136352327729216) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084363) (lf 1130507971483648042) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1204243) (lf 123154362794024) (lf 1071965575314260038) (lf 1204243)) (node (lf 12819243183) (lf 1053958868151468072) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 15435874390) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1130525565549002822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972878684649324680) (lf 13422878792) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 136902151184567) (lf 1116987273641639980) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1130485979237498892) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 972878683709308936) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 1116978477548240924) (lf 10805829783) (lf 10805829783)) (node (lf 106115557105825) (lf 7379562422871689527354) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772442819) (lf 1103500666028621846) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 972878684514615316) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 8191102048734865047574) (lf 548883)) (node (lf 12953329823) (lf 8043600157037493141532) (lf 12953329823) (lf 12953329823)) (node (lf 8338874188302428700867) (lf 8412724206189379584058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 16442933274) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 108862791794726) (lf 9887652997285959254020)) (node (lf 90068884532267569981440010) (lf 837764092583575592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906121) (lf 125357748158536) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693613) (lf 16443113520) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981046450943836164) (lf 1008900880973791243) (lf 118760409858116) (lf 10182981046450943836164)) (node (lf 864788446912544912) (lf 1053968763756265512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544182333624451366932) (lf 128657893703776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905775456441) (lf 1103509466550960216) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073868947) (lf 126452897726550) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 8043618185729653817398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869909) (lf 1103464382010146836) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 6272586616372495335436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3490139) (lf 118757322850326) (lf 1597603)) (node (lf 2886000675) (lf 864776896133988380) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 9150485886046581620800) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266394278) (lf 16442982432) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187975) (lf 837755296490422283) (lf 108863060230186) (lf 1187975)) (node (lf 3020251149) (lf 1053942375476805672) (lf 3020251149) (lf 3020251149)) (node (lf 15772278987) (lf 8634085149367948017748) (lf 15772278987) (lf 15772278987)) (node (lf 15973810352) (lf 134704671424600) (lf 15973810352) (lf 15973810352))) (node (node (lf 84023517546408279781031942) (lf 954865381221548043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307680279) (lf 7822257251347178405932) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641372183) (lf 1103466580228128776) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007709) (lf 828744803935240200) (lf 1007709) (lf 1007709))) (node (node (lf 10478164980977407000588) (lf 1035951068658057312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11732417495893667069982) (lf 8486403093894271664182) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269275294) (lf 1130511268542185492) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 12349177868) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 7969849208440028119066) (lf 13221601413)) (node (lf 10773348923201055637508) (lf 8265096193911231774748) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 98531217821732469624815622) (lf 8486484164185122619456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 1130514568285077542) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731789) (lf 10469212171) (lf 12752191550) (lf 2214731789)) (node (lf 3288719403) (lf 1116998268757737512) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1117012562409111638) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1130531062570352702) (lf 2007251) (lf 2007251))) (node (node (lf 12416458901) (lf 1035933476472012864) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669463) (lf 8633977040986658373676) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 1130512367248523272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 91268592222216) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 774704900767809564) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 8265123229802647207990) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1130496975025029142) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 6125039689778361270292) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490004101) (lf 3391859) (lf 118757993938976) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 9150566931048665137180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 8486457146985404858440) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801099) (lf 1130512369530224682) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812127763) (lf 126452897726504) (lf 15570763880) (lf 1812127763)) (node (lf 16040452267) (lf 123151745466408) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 8634085152666482901082) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 16845979722) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397651) (lf 116554004594699) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 8634058105779951190060) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 1130494775330652172) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162383) (lf 107761266884616) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 7084324429206577840156) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305052832) (lf 105565599039546) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693667) (lf 1103509462121775126) (lf 7315693667) (lf 7315693667)) (node (lf 3408193) (lf 8191246162823429537812) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 96767089967126) (lf 1138821)) (node (lf 12953329821) (lf 9150404801462079504412) (lf 12953329821) (lf 12953329821)) (node (lf 55531042054213) (lf 8634103149472806371386) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 1130531060154433562) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11611021453) (lf 3539325) (lf 122056931524646) (lf 11611021453)) (node (lf 129204227498147) (lf 1008900880973791272) (lf 129204227498147) (lf 129204227498147)) (node (lf 8560262138234951729288) (lf 981901273039814740) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1648378493358686254) (lf 1130525564072607792) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10537312389) (lf 1116987273641295883) (lf 122059079008326) (lf 10537312389)) (node (lf 417811) (lf 15704342568) (lf 417811) (lf 417811)) (node (lf 117112149942421) (lf 9150639028225121796196) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521933496) (lf 1130534363923857512) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 704523) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 8633913996089433210934) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 1103469879568367636) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 7969687071156861091852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 7010483408616565243930) (lf 1409359877)) (node (lf 12013887651) (lf 8486367050803601473564) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 1130525562998865952) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 85770967367708) (lf 12349472816) (lf 1302667)) (node (lf 59926672416781) (lf 102260353220648) (lf 59926672416781) (lf 59926672416781)) (node (lf 129207314768067) (lf 8634103163766457532500) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 134705745166440) (lf 974931) (lf 974931))) (node (node (lf 819742003734659206) (lf 1026922976333217799) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65425170161687) (lf 9150422824656682041388) (lf 65425170161687) (lf 65425170161687)) (node (lf 103367511432038939215151126) (lf 1103473177297993736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007229) (lf 8191029983444245594120) (lf 2007229) (lf 2007229))) (node (node (lf 86322065875085) (lf 15033171979) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 8043735279319965663286) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018337) (lf 16442884116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 8191264172823892541452) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3539303) (lf 91270202834976) (lf 188423)) (node (lf 56628540203047) (lf 116558702215196) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007083520195) (lf 8412724209487914467392) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257865) (lf 1130522264866586662) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288604689) (lf 102258474024967) (lf 1071961177267748926) (lf 3288604689)) (node (lf 3154468903) (lf 1035937872303685672) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1053965465221333078) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 1103500669115629636) (lf 2023635) (lf 2023635))) (node (node (lf 14564139157) (lf 954873081225707592) (lf 14564139157) (lf 14564139157)) (node (lf 135801968320663) (lf 8265096202707324796972) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026697) (lf 1103500665089097736) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 93467615510536) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 900805692213231644) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 9150593966940080570422) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 1130507970141470742) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 87970862596116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106507) (lf 3252619) (lf 828759099599880230) (lf 106507)) (node (lf 26940786663433) (lf 8634085118581622439964) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 1026930672914841672) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609034) (lf 1103500667370799146) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12013707411) (lf 136348770959400) (lf 1071975470918910040) (lf 12013707411)) (node (lf 1450033) (lf 704552) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 9150612001129799385178) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1130534361910591562) (lf 7986798679) (lf 7986798679))) (node (node (lf 85231410240267290920763402) (lf 1035944471588290644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 9150593961442522431532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961290) (lf 1130500272888872972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 111059801817096) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 8043555121041219354652) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 109963645616186) (lf 4765294659) (lf 4765294659)) (node (lf 7315693637) (lf 1130491477735243802) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 127553281785876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 972878684648833046) (lf 1204359)) (node (lf 123708011454621) (lf 8043618171436002656284) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295802051) (lf 9150639005135377612858) (lf 14295802051) (lf 14295802051)) (node (lf 135805324288199) (lf 1130500274231050272) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611119757) (lf 105562176487435) (lf 828759099868315690) (lf 11611119757)) (node (lf 6862972516324592599178) (lf 837769590141796392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 1117009263874195540) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 134702926594110) (lf 16040911055) (lf 16040911055))) (node (node (lf 954848892909928580) (lf 100064618528822) (lf 127556905664586) (lf 954848892909928580)) (node (lf 12282388627) (lf 7822239236948668891180) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 136354877866086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 6272523563778688778248) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236557) (lf 1053962166686400523) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 1103475377126588436) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 7305631306099873546252) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3440993) (lf 6272640667264605274138) (lf 106501)) (node (lf 827427) (lf 7822320292945868685340) (lf 827427) (lf 827427)) (node (lf 56629748359235) (lf 9150539929242110165056) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498665) (lf 1103478676869480486) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433735) (lf 1008892087498440732) (lf 7969885249331675054128) (lf 1433735)) (node (lf 103915460059277) (lf 1116994970222805032) (lf 103915460059277) (lf 103915460059277)) (node (lf 13557596300) (lf 126458065109076) (lf 13557596300) (lf 13557596300)) (node (lf 1007667) (lf 1130511271360757822) (lf 1007667) (lf 1007667))) (node (node (lf 14563860629) (lf 1053944576715079738) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091763) (lf 8412580083304722071596) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603593) (lf 1103478674856214536) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 84671522357256) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638229) (lf 15301640203) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911309471) (lf 8634031089679745056822) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315872) (lf 1130525562193559572) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211569) (lf 8560262104693537964044) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3457387) (lf 12349341728) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 1035913683047989276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035937878814244998) (lf 8634103152771341254720) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 1130534359494672422) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715081) (lf 116557292929064) (lf 13289062470) (lf 10805715081)) (node (lf 7449468967) (lf 981901273039798312) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1053967664244621398) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 16443293766) (lf 2056371) (lf 2056371))) (node (node (lf 14564139145) (lf 1026930675263766600) (lf 14564139145) (lf 14564139145)) (node (lf 9076626847213796245654) (lf 116559775957036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 1103509461182251016) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 7969786148149640167432) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 1008892084880736284) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 9150620988537844842550) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 1130512368188047382) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 93468420816916) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155211) (lf 3449251) (lf 855785095410728998) (lf 1155211)) (node (lf 7046832169) (lf 9150611967044938924060) (lf 7046832169) (lf 7046832169)) (node (lf 128106595147973) (lf 8265123239698251857992) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407411765419) (lf 1103512761998884906) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 819749693805658123) (lf 108864402407486) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 1026943867054456872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981901281160872082) (lf 128657491050586) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130743) (lf 16443490398) (lf 16712130743) (lf 16712130743))) (node (node (lf 87421711769747) (lf 14228185172) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399648923) (lf 125355869110316) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 1103492968776024076) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 8191327221019652587528) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293661) (lf 8633850931400998748188) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 9150539925943575281722) (lf 13624713411) (lf 13624713411)) (node (lf 134155989721314) (lf 1130500273828397082) (lf 134155989721314) (lf 134155989721314)) (node (lf 3211591) (lf 6272586621870053474326) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3408201) (lf 7010483406417541988374) (lf 155659)) (node (lf 10805829789) (lf 7379517370382741323804) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 12482953274) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 1130511268944838682) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 8560145025396877279270) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 128653330300956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906181) (lf 9150593976835685220424) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126029114627145898) (lf 1130512369932877872) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1946329107) (lf 94563771711499) (lf 122058542137406) (lf 1946329107)) (node (lf 12953460909) (lf 1053967664244621352) (lf 12953460909) (lf 12953460909)) (node (lf 51132995510293) (lf 125359358771296) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716307161192) (lf 16846274670) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073885339) (lf 125353386082390) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029082) (lf 7084387493895012302902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331803290) (lf 1130525561656688652) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293463) (lf 81373255860236) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3359067) (lf 107762206408726) (lf 1597579)) (node (lf 1335331) (lf 102265050841116) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 8043681241621995257920) (lf 13490495621) (lf 13490495621)) (node (lf 135805726941351) (lf 1130511269347491872) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647215) (lf 774704900767711243) (lf 12349423658) (lf 647215)) (node (lf 1417261) (lf 1008906378532012072) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 119860995244116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1949928) (lf 138002266783818) (lf 1949928) (lf 1949928))) (node (node (lf 10256777031044682629126) (lf 12214255627) (lf 8560289168072744091736) (lf 10256777031044682629126)) (node (lf 20669939732) (lf 8633895976193365557292) (lf 20669939732) (lf 20669939732)) (node (lf 48934106488855) (lf 1130484879457419272) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 828743704423596040) (lf 2056411) (lf 2056411))) (node (node (lf 51129505521685) (lf 14630871130) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576148527) (lf 7822320307239519846454) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 1103486372243030036) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 7969759128750899150860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 855785094605422618) (lf 10000343173)) (node (lf 368645) (lf 109961632350236) (lf 368645) (lf 368645)) (node (lf 56630687948871) (lf 1053947873035206720) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 1103490771497566246) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7600842271574581133446) (lf 1053928081825431563) (lf 8560262124484747264048) (lf 7600842271574581133446)) (node (lf 103365704237196) (lf 1026926274868150312) (lf 103365704237196) (lf 103365704237196)) (node (lf 5302214727) (lf 1026940568519524438) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1103500668712976446) (lf 2023669) (lf 2023669))) (node (node (lf 14563860617) (lf 954868679756480523) (lf 14563860617) (lf 14563860617)) (node (lf 135802505339063) (lf 7822320301741961707564) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1130507969201946632) (lf 53332287332425) (lf 53332287332425)) (node (lf 3285391) (lf 87970057289736) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228684) (lf 15704342539) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864796144030826654) (lf 1026920777310191670) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101313184) (lf 1130491477466808342) (lf 15101313184) (lf 15101313184)) (node (lf 3391797) (lf 7305604288900155785236) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 7969885240535582031904) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 8412697168098940895260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 954873077937373256) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084331) (lf 1103489672254357546) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1543675923) (lf 123151745089547) (lf 13557497930) (lf 1543675923)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 15704342614) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 1130531063107223622) (lf 2040053) (lf 2040053))) (node (node (lf 972878685320429704) (lf 13422362635) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711622839) (lf 11543429164) (lf 16711622839) (lf 16711622839)) (node (lf 52233044189259) (lf 1130488178260787212) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 999900281473581064) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 10469310492) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 8043645209526441345082) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442787) (lf 1130522263792844822) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 104463537258516) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 8560036930209727168534) (lf 548899)) (node (lf 15100813471) (lf 8264961085922410414108) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 8486511182484352008250) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 16845586458) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940485) (lf 3441021) (lf 8560181054193896308774) (lf 9731940485)) (node (lf 96218878664867) (lf 864785690750451752) (lf 96218878664867) (lf 96218878664867)) (node (lf 1044953874296258756) (lf 126457259802696) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 16845766704) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 1026915279751708683) (lf 122058944790596) (lf 10537312403)) (node (lf 1466419) (lf 1117019159478976552) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 136354475212896) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775325369) (lf 1103509466953613406) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6862900449933387776138) (lf 126450683002891) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 8264979114614571089974) (lf 12953559227) (lf 12953559227)) (node (lf 6241869853) (lf 1130485979774369812) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 7010456379322219577356) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 8560289131788860375062) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8043645193033766928412) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 109964048269376) (lf 14295801989) (lf 14295801989)) (node (lf 8781695141208057757862) (lf 16845635616) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302673) (lf 900805696441352220) (lf 127554758180906) (lf 1302673)) (node (lf 7315234859) (lf 1116992771199516712) (lf 7315234859) (lf 7315234859)) (node (lf 14698504387) (lf 9150593983432754987092) (lf 14698504387) (lf 14698504387)) (node (lf 1900720) (lf 138003206307928) (lf 1900720) (lf 1900720))) (node (node (lf 10671546515) (lf 102260353220615) (lf 10671546515) (lf 10671546515)) (node (lf 30239992635415) (lf 8043618180232095678508) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907479) (lf 1130488177992351752) (lf 65427317907479) (lf 65427317907479)) (node (lf 893021) (lf 7305586267904576503816) (lf 893021) (lf 893021))) (node (node (lf 10478164982626875768844) (lf 1053965467167572064) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11732412989545260630046) (lf 9150485880549023481910) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610177917086) (lf 1103490770289606676) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260711) (lf 107761535320076) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 108861986488346) (lf 13221666949)) (node (lf 1368103) (lf 8412670146501176623132) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 8634058116775067467840) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 16443031590) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473613) (lf 94560953106443) (lf 972881985465417790) (lf 3288473613)) (node (lf 3288719399) (lf 12885426216) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 14630469718) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1130534361105285182) (lf 2007219) (lf 2007219))) (node (node (lf 14563942549) (lf 1053947873035026439) (lf 14563942549) (lf 14563942549)) (node (lf 105015642841239) (lf 9150485875051465343020) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622493385) (lf 1130514566271811592) (lf 123709622493385) (lf 123709622493385)) (node (lf 3416479) (lf 7969741112153366380552) (lf 3416479) (lf 3416479))) (node (node (lf 2214846491) (lf 819740897712603164) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 119858981978166) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1130500273559961622) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 828750302298767380) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490069641) (lf 3473779) (lf 122056528871456) (lf 13490069641)) (node (lf 3288670247) (lf 119857237147676) (lf 3288670247) (lf 3288670247)) (node (lf 57729259986953) (lf 9150539933640156676168) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 1130514568553513002) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3422740499) (lf 126450682626059) (lf 15973417070) (lf 3422740499)) (node (lf 12819226791) (lf 125351037157416) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 9150593986731289870426) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 1130522267282505802) (lf 8121147495) (lf 8121147495))) (node (node (lf 50029725442067) (lf 1008922873824018516) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576115739) (lf 119858310889516) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905995) (lf 1103475376589717516) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 108860778528776) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 7379472334386467536924) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 8412616119798322495546) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 59930430971973) (lf 1130531059885998102) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 111060607123476) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 7969786155846221561878) (lf 1204357)) (node (lf 15100813469) (lf 100066027552796) (lf 15100813469) (lf 15100813469)) (node (lf 11953868501719538221060) (lf 125356808634426) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608643239) (lf 1130534358689366042) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95118293049477) (lf 3383707) (lf 127554489745446) (lf 95118293049477)) (node (lf 129205167038635) (lf 1026915279751708712) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044953874296258696) (lf 1008922871206690900) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943847) (lf 1103509463866605616) (lf 16040943847) (lf 16040943847))) (node (node (lf 14295474325) (lf 11543085067) (lf 127556637229126) (lf 14295474325)) (node (lf 3959873587) (lf 16643981352) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 128658162139236) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 5460866824533992112136) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8043618172539877081226) (lf 1138774) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 102266795671606) (lf 12953559197) (lf 12953559197)) (node (lf 12839366271999406669852) (lf 1130491477332590612) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3490077) (lf 8191048000041778364428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73733) (lf 3342687) (lf 7305631313796454940698) (lf 73733)) (node (lf 15235113123) (lf 8633941003393546321948) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8412670166292385923136) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1130531060557086752) (lf 1908841) (lf 1908841))) (node (node (lf 1433739) (lf 85767678558219) (lf 972878686393663536) (lf 1433739)) (node (lf 7315234829) (lf 981886979388424232) (lf 7315234829) (lf 7315234829)) (node (lf 8634058124478159274122) (lf 9150611997831264501844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 138004280049768) (lf 974899) (lf 974899))) (node (node (lf 10805764245) (lf 1026922976333217803) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503578662) (lf 102266124582956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511405016791359471638) (lf 1130494775062216712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16779215036) (lf 5903651732698609958920) (lf 16779215036) (lf 16779215036))) (node (node (lf 103914386186389) (lf 1117018060974129252) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372719) (lf 8265096208204882935862) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332555800609) (lf 9933119508) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309867) (lf 118756651761676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3359083) (lf 8560036935707285307424) (lf 319495)) (node (lf 88858040197222780681601030) (lf 981870486714236956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486189767) (lf 8634085138372831739968) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 1103503965637296166) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940489) (lf 102258474024971) (lf 891820490707484740) (lf 9731940489)) (node (lf 4228243499) (lf 1117002666804314152) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1117015860944044118) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130522266879852612) (lf 2023603) (lf 2023603))) (node (node (lf 12416458889) (lf 954873077803057163) (lf 12416458889) (lf 12416458889)) (node (lf 7010591510958326464662) (lf 8412670155297269645356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 1130522262853320712) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 828759097586614280) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 954848888546983964) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421881) (lf 123157516910646) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 1103489670912180246) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 91269397528596) (lf 3522871) (lf 3522871)))) (node (node (node (lf 221195) (lf 3375481) (lf 7305703377987562766374) (lf 221195)) (node (lf 57727649128487) (lf 9150593952646429409308) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 1053952271081717832) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609002) (lf 1130525563669954602) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14161191059) (lf 1105960) (lf 1071984267011932264) (lf 14161191059)) (node (lf 35737416605737) (lf 1008926169741606952) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 125358956118106) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 16443441240) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 1053958870097805396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 123156845821996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 1130507969470382092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 118756383326216) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843104918) (lf 8264916049926136627228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570601027) (lf 8265096210403906191418) (lf 5570601027) (lf 5570601027)) (node (lf 13134568226422340206660) (lf 1103473178505953306) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178821) (lf 130851816718356) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 999900282413105174) (lf 1335431)) (node (lf 15100813457) (lf 8264979100320919928860) (lf 15100813457) (lf 15100813457)) (node (lf 15369543875) (lf 128655343566906) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 134702523744288) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 9060401163) (lf 7969786166841337839658) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 864791188308672552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979607107) (lf 14227783764) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911023) (lf 138001461477438) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1008906381149601846) (lf 122060286967896) (lf 1237015)) (node (lf 12550824099) (lf 819749695953223724) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 136355146301546) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007723) (lf 828739306377019400) (lf 1007723) (lf 1007723))) (node (node (lf 51129505521691) (lf 1053962168901124186) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356244535) (lf 8412580088802280210486) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913148743045081579550) (lf 1130496974890811412) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244321) (lf 87970325725196) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3490145) (lf 91269800181786) (lf 172037)) (node (lf 368681) (lf 900805693153017884) (lf 368681) (lf 368681)) (node (lf 47834058006599) (lf 116561118134336) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 1130500274633703462) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695879) (lf 1026906486007955484) (lf 8191246178216592326704) (lf 1695879)) (node (lf 103915728511117) (lf 12482723880) (lf 103915728511117) (lf 103915728511117)) (node (lf 1654924) (lf 9150639019429028773972) (lf 1654924) (lf 1654924)) (node (lf 811091) (lf 1130512370872401982) (lf 811091) (lf 811091))) (node (node (lf 10805764233) (lf 1116994970222805003) (lf 10805764233) (lf 10805764233)) (node (lf 101717107957927) (lf 8486367059599694495788) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 1130500272620437512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 6125039683181291503624) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 15436144742) (lf 103914654638221) (lf 103914654638221)) (node (lf 7084410014100092207262) (lf 9150539923744552026166) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401323098144) (lf 1103509461987557396) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244337) (lf 8781650055176219508748) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3506539) (lf 972878685319921696) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1053928081825906716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177416278150) (lf 125357211287616) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712016073) (lf 1103478677137915946) (lf 16712016073) (lf 16712016073))) (node (node (lf 11879456905) (lf 116553870016523) (lf 972886383511928902) (lf 11879456905)) (node (lf 7449600047) (lf 1008922871206674472) (lf 7449600047) (lf 7449600047)) (node (lf 1071978770998051014) (lf 1117018059967332438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859795) (lf 16845946950) (lf 1859795) (lf 1859795))) (node (node (lf 828750302433935496) (lf 1035937874518523976) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651826838) (lf 981879282807259180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 1130531058946473992) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 855785093397463048) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 1026906483658653724) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 126456051843126) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 1130514567211335702) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 828759098391920660) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1269899) (lf 3473785) (lf 12349390886) (lf 1269899)) (node (lf 7046766601) (lf 125354795368476) (lf 7046766601) (lf 7046766601)) (node (lf 110514274869385) (lf 119860189937736) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207851638955) (lf 1130534359763107882) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 837764092583575559) (lf 7969885257028256448574) (lf 12013756563)) (node (lf 11215908654132681310224) (lf 1035951066443415592) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 136354072559706) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 16846143582) (lf 16577781943) (lf 16577781943))) (node (node (lf 102815008792731) (lf 14227767307) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 126455380754476) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 1130514566540247052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 8781623031379431981064) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293649) (lf 9150359765465805717532) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 116560715481146) (lf 14161584323) (lf 14161584323)) (node (lf 134155788370116) (lf 134702523695130) (lf 134155788370116) (lf 134155788370116)) (node (lf 3227975) (lf 828747003898052630) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p39273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3732962c12501da039c6c952c384de2a6a960c8830e0d4ade15882a91ae11d0e39387251cde4604736473b80ae0b4c05487710e861eb43b6873b0f764ada921c08105d61ca439282a1054a0a9c1139242a56f1ca495b9206a57f21d43d652bd824a373295dc79f257321d43ae529d80ae09d494e52b181aa4ac470c52b786520f041e582fea56b39348c08e48a567015405487c302594ac606981571a6d4abe393852d0b5e3962956c8970fb14aae1fe84c2a553030c1e452a78e4e1c94952d1811dbd4a8e06a80d31a654a868ed8706a53f07440eb8df48f7b1ecc3de82faa53b00d4033529b8e521b7436881e7243e0d741e452999c9a182c76d5297910e1d928ffd1ff05f54a5639387251bf2382c30591811c1145163628731228a21aa949cedf251e3bfa948c8870f654a3e26c926ea51b39346a7927301a645f2945c76d110a1d8a944c0cf05620bea943c07d008a027a942c733027e4a0e09c81c4a5031ccc0228047039149fe26584cf1db549f63b880a8a4af02a43b687710e761d0c3ac87ff24ae01aa93dc7b1106a200a93cc74b05f549de02b80591c9149d611382a4a4e708b412c527187f214b4228526f8e4e16ba936c029054949ae17582a4a4d348fc70e52678ce20fe42b984a6a40701fc9015265a3023b92931ce092302382a930c0670002049292fc7650f7b221c3de525d8f8602a23a3c7470151496e43a87828f871e0c43a87708e8f1d1c3b942fd81521dd417e874b8e961f0a92cd2591c26077c6e1525983ae076c6f55257800a112a92ac6711bbd494e03b80791bf549460698d52837701f40dd91f8a49f22143bf473f80aa1cfa926c055006e0344925c067015247f68fe8758a3db1ccc39480af01b247b2924c60308a1491e39483db06860f02922c329079648f23a3c7470f0a0492921c2cf00ae1ca405492010ee20f2c3a183c10f5a0ca412b521187960ca41e047a9a4221ea2920c1d7024948fe0d99228a47b0be48bd8256a47722143d45239910e1e2a91bc733059148d626a85aea46722143fd523183ce1ca4172922f87be0f12916c729078a031c1e584c52457080405491fd0f3548a63948727244f01fc0c951fba3f6067403e8d8aa44b0f2417283f0a3e71b74368805d00be0d748f95223815e0c32910c73b0eb2019a90fc72903ce0f741e2521b845a486a39fc0ed01521db43b787710e761cfc3a1879b0f161e0c10181770b36049a90ec1ed23d1486e02b8275024a095c90cc785242f21943d75215824a019c909c77f242322143ac4779910e1de2907c7290e4a48260409208a2cf020c8b3520d8e961ec242cc88d10b1482e3d880a90e961dd2901c7290e4e480a904c2eb0541481e1168256a40b16bc789520381f2065a900c2f923ff02a43dd91fd910a1db28fdc199033606746e08d8b23f3012c04f51f78e4e1c9426684c923eb3ba48c08ef4a3e71ca405d80bd079147c605780b1079147be02d87330e5201c40ae8159015e02c406f91ed87e20f128f5c06107f61172444c8890e6147a6394872723cf01fc0cb43c389b216ba1e0c3c301820f023ebc7290e4a0bcc35180c307891d5e37584230a311d563aa87d68e9f0dd43ec87db0eae1d3c43b87d30e0e09cc19b51b7a36e1f62119c23104661b923a9c753110147961cb91e38dd61cda8f0c0930985477e20784c2a3bb1bbc31f8704a35746ac3ec51db90f21f1e44687c68ea321ec3a887ef079d476617a83cea3af1bd48eac4430a65474e37383670e2d471e0fa91c70789474637e86e706ca1c5a8e7c83f0ea61fc41e851a98dce46a28e6c7570fd5472e3ab87eb07a147261e883390fd61f4644b87d0a38f03142d651bf872646fa8e2c5612349470e1c991c18dce46fe3948736a37b197c35351bb83fa0f428dcc54316c546de44b87c4a2d70c9c398916b0f9146d63ca881990fa2062413c827112e1e428d9c82d10821f828d8c815235f225c41351ad904e46ae44b8876a353194c38951a781c20c328d2c6e70cbe1c4a8d1c533102a207e44b881ea3431ca41c38389063e0a7a8cfc795233b21f43e4519b86160c0c06351998d4a1c4a8cbc0930436071a8cac23705da0a7a8c9c6d90d9645228c8c2e9053d463e21684baa31b105c00887f7110a1ce28c5c4b30975462643d887d1079461e37485faa30b14f48c1c4e30a11460604184d3080612da8bfcf771ef611ac7b7517d85f645ee3d488850f750e2e3948391071545e6394838aa2ef0e5439b517580c211628b9c12722e3200430ec8650f09185622d86150c3a1b928b7c0b9017e00ba8b6c731108e45ae43e888ea2d301842698458a2cf135425b516580c21c4c37d8460a2c71a9c35782e722c31374063515f81ee13f28aec0ad0176089238dc6e70e35456e0608224a2b31c943948c1ea2af016c06f8070a2ab016c8a9c48b00e116a66a785731ab516962d480c30b49454639883cf111622343f6514f8db61b348a6c3990e6d452e36d86cd22930e5c39b51478aea1cc44139145912e22228a1c2ed05414506117829ca27f21e4422c88d108944f636d913b8d9a1cda89cc101032144de325854d0e1544d63798708a26713d427b802ea2631c8c18b839f06e544be11782e904d944b62c587210b3613ac2ba512ba256150c2a28c28a25730942a68c42a25344a45d4854d178944a62a185451755) (ReplayFast.packedGroup 6 0x14c3938729024a04ac072859b032a0664101535181a238ba9a3c1ed268e4d261988ec4a68f078c0f6920300a61ccc6e38dd501a20b6c9a483ed267e09d41e689532406078c6e381ed1baa0f340f78deb268e07349a6c0a926971db444287bb05fd4d26901934b1aca00cc0f78deb268e07b46ea82db03c6371c06881cd00a603049a480a90eda22143cd8763015e02d43938729269a06540cc8201010e4d3e1e582a706194d3690181e31b8e03cc6c781a501114d2e90181ef1bd64d1c0f68dd505b6078c6e380d1039a014c060934901521db4442875925ba363c01a827100cd4d2603c80751b9a4cc46b253478e4e1c9426484cd1bbe46046ee534383da078c71280d103de3b240e680530e4e1c949a18da901ce049c2968ebf23023b0403d9345899202a29a1c1ed03c6389406881ef1d92073402992dd1aee01d40549341899213349538ec0a67f3a0c1988dcea67b1ca417292e2a677496c3c65339a5d22faa99bc8350f6d4cd61a28828a6670b9c35148058fd22012998c07d0e4a1ca415d82a0a5174a2c054532f8ede02a2996c2e70d4d4b163938729258a049403f80e503294cae0408612a6534bbc1ea532781b60c32992c19904014c8e95d8200a6430c1c162531f86e205d298ec0530196021c034931ba5721d9a98cc0ed02494c5e1b88286a62b162c275859b0aed4c4e2cd8d06a61f038498753118e5207b417283c4a61f078c8f4801d0052480c03f86dd0da248c41b082e304ce1f64063530d813a0b1a97cc079050d064e03f87330e4e1ca4171830d015e036c0c991e901e6072a976c2f707a94b9e31b87d98d3a1a9a1d0ce0f00fe4be439283a103c647a491f80290f9208fc5c147c98e661c9439482c9058e0b8415246138e4a1ca497343a18e9e383c031930b06ce0d8c90192f90e4a1ca460f8c631a3e0c4c1d08613064e041413d827f02c20f5429c87f30e161fd4441461387421c7497c874f1c1e018c98587250e52307c1b18c6306ce347c18992030e661f3c3e287c90fea225c43e88830fb21fbc1bb83d505060bd414082f70e164bb429c82c525ba05821d0c71d25f21d3c707806326161c943948c1f06c6318c1b38d1f261e074c06883a124061b74368930d06c2093c18989c5138e014c03f87330d921c9c36c824304fe08ec11f824525da345c2fe9311112e1f64427837705060a2416087b50f660b8c43a88870eba1dbc326865b00d202a41338d1b098a00b422086ef08b612dc93f8612a6231f1443b83270e16041429c8160a61f0c4c1ba827b23994c361a181ed259609ec13882e51c7d4c2e90186dd0da2057c70a835a8fb722343ed530980a603440e88201024a496c3cf53078e4e4c0e2e585a4a5fb48c46fe52ef90f61fba973c22f05d20a92960c5b10b49364e17182649ac71c1c4e4c73110f22234445474f8e9e4ba4977839d25f21ccc39292e713920fb411f830717052726960874f26064ba497787331392364c90181e323d248fc6c780291ac60cc46d28d9b07ce09941748da12612367a4e4c7250e9e272497492ef0e4e1ca497e9306a6130b1415592eca60f1d3c96092e925de380436487250db60854543815b0a36042c66051fd815247f40345305802e01140e58194a5831d3c3938729258201fc079819523d206c40f7873325d24bbc1ce83eb0e4e1c9408b836902aa171467e8cc11a3e339c686853f0b363c2a960c74f073a4ba497793011a5e46246e181051c020da496053038e4a2712960c72517c245643a792f90e4a0c5c19a8d1f064e1f3c3fa827f25814c06399814b02a20faa8c4c733027604dc1f547538ea6206a740d1890b751d3e3a7915890531ca41ed83c08e9f1c943a78be08fd72234414474f862e4be438e87250fd6347c379874e8fd71c943f58c6325f21ca41b48e9f1c0207b41e482ef05ca390c1378e808fd74be436486d90e3a1c94973831706ea1f643ee889710fa1fac43b87d525fe4c041228d170cb217f2980c7251a3d4bfe3798707066e09dc1e751cba3961f6297ec1e3042a064a43dc87d10f54bee70192031ba94be63928b14a5ef480c7004817911a205a97ac313064d4bce25b8ec0a5e30a9473252e987964ba48ac52ef8e4a1ca49748beaa5db1c945c152eb87b63802974c72525ce0e7c63152e78e4a2f828e6c3cf239a1f62972cec109963b3a970c07f0e4a1ca497052e383da0f22970c2a3054200a406091e8a40707ac90152dd80fe1c9c39492dca5bf01fc3938729006600d46bb8da925bb03cc0da8194837703640dd52db86260dd43ec889710ee1c1a96ccdfb0ce2382a96bc2f50d5516a62d48d2e9b13362475552d58c361aba969c2cd059e38ea968c4dd0b554ad626684c925694b0e39481f1068a0f2271bc0d7250d3856079921c9b130bd496186ab05e6487c39987252596030c0f686a31b12071454d815105ea1aac17987252596030c351827d04f6357c30d8d369b13280406180af016a4b440a891f91b1238540ce8e191a66186c54d82811c6d38566fc8d2f0c362a6c1408e149b1335b4691861b15360a046c451f9815e02d48fc52d18e4e1c9496692cf813e006c02684b709754b3696692cf1ac6066c6b352cf834a06746c952cd9b2e37d40d08d68a5971ca41e4836307894b2671581d11bbd4a7e94f8dc3039e371a963c1cd1c36073c0e88dfb2406)) (q (ReplayFast.packedGroup 6 0x4c643c288650f5e09c49ad535f854e0a1a9abce1303d237d28fbc33126be0e7408f80ef0b3207dc9ab91f702e2285c1058bd70b362f2a8fbc729172d0e9e17c811f01de030c06080b50e4e1b7436887250e5237e470c929b03d20d847228e59074e1e342b98e4d230212dc724802d0a5a0a9471d8371180d1e36393872926ae0e7c60543a785f238640f48e59256a030408f929b1c8a03bc6fc8077039a030c05a80530e4e1c9439483a71c760a94150802d054e12dc72685730efe0c1c71f80d305a20bf23bfc72718a50e9e17c8e190182047c94d8e4501de37e4394837117da030408f82f91c324a6c72282d703d2396495a83a71c7e0f9c72143a781de37e403b81cd00a6034c15482fc85f30e9c3c682f91ca11da69538e8a85f31ca43b480d101de073406080b500a61c94138844d0eb21d7444288750efe1e7c3df8205040247dc6fe82cf05f20a9c15482a11bf547de0cc81f5039a03b40cd819d024e47dc74a8d871b7a0b3c17c82a723f147de393859b15f51da68fb832910523aaa226c05308990e9e76281cd074e1da406882db04e248529afc0ef1c1d366e18383ec8ed30e9c0fc811f01de07dc3c680d1039a03040298df91c8a03b498c876926121e0c6b68199033621d46cd87e523f24d7c71d82d726930dc41d443a783f2047c07781f70f1a03440e680c100a64d246fc8e4500ee03b472187691ada0e9c0cc819b1b3647e4153935f1c760b5c1b88155006e08ac72a82870f6a1ecc43a88870eba1e0c3ce8069024e1504102536b8e522fb29afc2a700a64cc471f82d104f600dc17c80670f834ae43df43a78ed235b40778df90f1a03440e680c1016a1c94394820126861e841d3837110ca38ec3e082a126620a9c71f827b05f11da60778df900ee1e3406881cd018202d43928729033a08049a187a106e2219471d876905420a9c0198086a68703b403b935302e91e3639483cb26860ca41e093490f194bc606080b50e4a1ca4113822d25e14d4e393878b110e1e74960d2c104051e361e5872926860ca41e080d103f203bc0e680530e6637e4722807701da0e7c7219353033207140ba811702aa1e343c58bff1caa21d444387830f3a049c29d8202a6a703bc6fc81f90e52289c0cd81fd1b36304c0aa85caa68739448fbd1f701a203bc0e680c30182014c39282710452485493082dd106a385c3d89342a68f034413a82cf242947de02981cd23ed1136138844ca687096c30186a2a3ef4c643bf88850eb209c40688053089b00dc03340efa6d6030c0608725265611349a191f701dd4d0e03c8e7281df03bc090d32b1ce503be9a1812126be07b40e6805301de000496f812505ae4972077d343089a04849af81ed039a030c06080bb016a014c39387250e5203bc0ca80290056039425b81250f0a21943b9880101520b5c16c82671d823b3c301862924e23afa3fdc2d7059a3a0a077c199089a07b40e680530ff64d0c07780a905ae3b12077c12126be078c0f69203039a014c39386dd0da21db43b88773110a21d443287590f361e0c0338069024a039c077934726a6080c5e7835b06ce33fc19391db226d4d1e6b492dd1b2d4d0e0f193508ff7066415680cb089a04849af81ed039a030c05d8053010e4c743b3876508c621d444387830ede04ac054852d05ae0b6475f8ecf0c52117a226c1ef1dfd04869af934703c607bc0f681cd0186030405d80b500a61c9c3928329268639647648e352656034473b807905ae00dc115936f249a019c3ac88850ff61ce49ba8ef1230212dc772802d07e60ff413680111db2180c090846908994dd606180c10e4a131c2658ee51e264dce31486a2a6df4d0c0f78329268e39649958e7702d60e8406180c1017602d4393872504fe0994788802d26ba12dc78986711de14d0e9a1936ba68e39429b3c033006a35b496e8d9aa56b1c9c39292b4a687030c0608725268647de26884cd23ee1a8c3148edea6874cac9af81e303da014c9b387fb0ffe2004442887510ca1d643b88785006e4dac7128e652686034416c80671d9e09fc9ae8ecca6d700dc9b387ff10ea1dc43fd88850eb24cac0f181cd00a64dbc70d80d100ce09fc9b58e7b00f64d74054937185be39fa9b7d3670ffe21d43b881e3039a014c03c82d726a202a29b6c3cd05fd4d9e9b3936aa493030c06080bb016a1c9c3928ec1230212dc75f802d07e614b4924826ca6d74cac194935f03c607b40e680c3018202ec05a80530e4e1c94394826504d600a40168195096e06647158ec11cde034403c82d7015249343b6827f110a3bcc3cd861f04023b6c1cf93698a5a301a9b3d32b06524d7c0b583a103c607b40e680c10176014c03d93670ce2399470d82df249a09fc1358e7b0c06187c9388e6ca6cf0ca49af936700f64cac9af81e303da073406180c10e4a4dac351807b2656014c30192710c523afc71493691cd94dae7678e391cfe4da616b924ca6cf030405d805304d6180c93893651dd2187c13f8f14a6cb18a49ae827f1dcd4d8e234844aa6c3180c133535fa406378a9aec0c301821c9430d86a2a6b7030405a87250e52481c12b9275a4ea386a90ac05324c220d43d882570016000c90a526180a61d843c39260a6b313448fb534784e24d1c90181ed0dba1b44127836115614d5e3938bcea6ab38ac8c08e28a6a71e843c281cd016a) (q (ReplayFast.packedGroup 6 0x167c1b785930a5e14a48a25265899e07a49325341a3023bc2924c1cd268202a43b888750ffe1c9c3928ec1249246041948ebf269714b495952f380064cac73280ef24a6030c05a80530e4e1c9401b822b00220a241f9867125e5313e62786aaa4ff49fc77484c71de9498e76481f31ba9313e62780029db31db40544b2b879a0dc45954c4fa6ba1aba1d3c7fb05a23992199c0a923fe1db444287bb26da4dda001ce51074e3bfc76c80c301821c9419986a30c06313c0f280ef039a02d402987270e524d340018df501a204b492582a5005a089c25b91f700f6382a925d2531bf608b48fb412d8e4e1c9426484cd24c5000e62781e51c5e01dc9a68ed90186030439283330d46180c0e680b500a61c9c36c86d10e52034409686370c6210dc8c0934b044e000c11682a50e861324925534ba3ee485e2648eec825b034403b934d025a3b6419981cd00a63b349aa921701520f349a553558186030439286a3016a1ca426484cd1d320f348bd8227045a0a943a14e999d321864743534d84ea09e490bc3331d1e3b363528f02825b3b6406180c10e4a0ccc3518603189e07940f883a7025a073402992fb1c4a4bc4764807701a24d048fb827504f23a0c3528ecc9db3313c0f88e5105b63b12199cc4f03e20ccc6b3cd6705ba0b7c7224d679cba0b6c76743339e0e485c62781f1074e03bc3938725066639647648e131ace39dc1b88ed90996133c932d2651de13b666b38e77045a03bc7098077039a030c05a80530e4e1c94054876f0ee2221c43a87b30ffe0a343388ef1230212dc77283f307fa182c9b18ed89acf03bc7098077039a030c06080bb016a014c39387250e520a940168227096e3bc41388037099647dc05486030c161db4772888526dd0cce90b8c4f03ca07c40e680530e661c9c2688d6707da0ccc9ad807701521dc443a87ff26aa4d3470c8e451c9a4dec71f534d845209c49a6537b879a15cc629534d89a20734029807701521dc443a87ad0e6607c40f283ed23ee095c305832926fa4dec9a68e2b0ae61e329bec6030186030405d80b50e4a1ca475f8e65054a00b4230537ba69a0f349bd878ca69b01dc268872718a64d349bdc5731d154d6e3998c4f03e207941f684d101de07346fc8e031bea37f413a83cd12a64d32199cc4f03e207946b384d101de073403c83331bf2380c6fa8dfd04ea0f349a64d6789a2485c07781cd018602d402987270e4a4d6c1d08df91ace494c6fd92d9015219c48c084b70ee24a5470483f307fa21d470387ff26c5359e07781cd0186030405d80b500a61c9439482a5266200b41138d6700ea00cc13880a923ee1db4301860b110a38249b7c75926dd4d6e2689217189e07940e6805300ee02a43b688850eb24d6c2268e18a6b7134490b81cd00a601dc054877110ea1ffc19993550eda22143ac8c4f03ca03bc060935b242e11329adc7330e4e393471d85732662071c6b6819d14dd4d5606180c1016a014c39387250e52126c25b802d07e60ff41528e691c764d5c3a1433389a2485c0e6805300ee02a43b988650fce1dbc443880d189e07c439386d90da21c9419991810c6a4d529abc60b26c54d5662781f109a20734029807701521dbc443880d0ee621943f383330e523b141b88c1b254e15a63058e50866701dc26881cd06663b042b984a58ce21292199c7270e3a1c94394837118160ebc60f85730ae215a433786671c9a0ccc1959144a4171c9c39287292416389290bcc4f03ca4d42905ce2b06e219c42b98c08a3ef482c12c4c4f825a378a1d3c12d03e6378a096c3a723ee04b4138833105b6014c1d6822904ad0eb60e683ac958b1c9c39284cb099e4d52401c7bf04b90eb63d688750fca0eb217cc371172d04b61d3827101de04b470182f91c4a0e9c978811f01824de49ab91f700a6485c74f937b10063b3c562933f01a645ea562c0c30e4a030435187270db21b443528ac50c61200e0778e0300ee4bc408f81cd0182014c393872505ba13449a6933f26fa09643d888350eea200c054935b01963b046bb85732662313c3388e64a6fb1c9c392860b1d7e2b168c08ec10ae62b129a6c2dd00a6034c9a6537b81de380c03b92f1039a030405a80530e4a1ca41f3933f01a60b3c8bd8ecf09a2480415382a126ef0aa4732517b859e030c06087250d46180c12c87bfa2f60bfa096c0c1023e0be49bc935723ee0e9c077929b1bea09c409687bf059e0b5470e8e1b24eb0c1c90747bf81de37d403b81cd0186030405a80530e4a1ca471083db1c3a034c9bb8e390d46180c17f87bf10ea1eb412c927324e94dde70e84d124861cec70d51f785f2047c07780c123ee4de49bb8e03253637d29bcc1e903ea38929bbc3a704e2030408f82f923ee4d5c1e5812d1d894dbe22d846300d54d6e06180b50e4e1c948c084b71d7e0fcc29684cd08a121b6446886d0d89485e97881cd00a64d6c90b8256a6b7030c06080b50e4e1c9439482cf05aa3a0c73282a5266200b425b84be825b03b41d382f9023e0304029872925360f04194812d26b60b3c16a8e1d1c364cc425f535b80a607349ad92178f6220d43c39318825b073406180c1016a1c9c3928729230212dc714802d0a5a0a940968e1b0f0a0b5490b9206a6af3b2494d8e34a3ef0e9c17c811f01de1b74368839d06c247dc9ab8eff06620b6c0e6805303d2) (ReplayFast.packedGroup 6 0x499c29585fb089e03bc001932b24a607340298173259e02a4734934f83ea4bce73282d91d9d39a6001932b039a030c05a80530e4e1c9478382d91b9a39dc2968573271639bc3c284b710ca0fcc1fe8801089211a473452cf8a560734393876d110a1e6c6ec92c126f137663b888750f061db4442879b24ce313c00180ef039a014c39481f7248e38846ec92118402484498c4dd9a4ce17ec00180c3018202ec05a87270e4a37ac2b98ddf096e4d741fe8dd8a4cf14ac2fd844f01de000c9959253039a014c08f81f124c6399476782d901521dbc443880d2492499c760524981de000c99592530bf60734029852b089e3b3c73282d90152030c06080bb016a1c9c39284b726ba0ff475e416d8a56113c07780032656494c02987270e4a05c40b692cf03f207940f393551baa3994767852d05b2332c3389248a59f35940fa844f1aca3c1c0f8800326561c9c6bc92cd85b2373473b91fd8a5a333a6bccd6503e2313c00192470bf603bc9959253039a014c054877110ea1e0c6e9938b0a5a3aca6b2c1990a5617ec22780ef00064cac92981cd00a639947678e2505b2066c0ce80a91b5235dc3b791f9110e0a9c39e87b325e514ae2fd844f01de000c9959253039a014c9b080a90ede1dcc44388650f161ecc4198dad0a5607940f491fd1af24b3c0ba92cd001603a407682871b1e0a9c0dd82ad1ac94b3e001932b06e239ca8fec7270e52302c1b88dcd1cee14b42cf4d79833203bc001932b24a617ec0e68053089e4d840548dad0a5607a40f2876f110e1ecc3c58171259a35e48fe934f26be030c05780b50e4e1c94967534f8e524df49b48d64a3fb1ca404281a126fa4da46c74d798176030405781cd000603bc9959253189e17ec227936100a602a46d6852b03ca07a4966934f0ede221c3d980c3016a1c9c39291fd27060a9c8fc8d79270a12fa9c1c0ef00064cac929822b050d47f6001844f01de4cac92985fb039a014c9b080a91b5a14ac01991fd08da053c77d51fd81de000c99592530bf60734029844f26c247f2966c7291b9a4da473b4dad8bf6113c00180ef0186030405d80b50e4e1c949bb84b726ba0ff4703452b9c4e14ac07780032656494c2fd81cd00a6113c9b080a90ede221c3d9878b06e205d4006800b01da0a1c153938308da3bec6f1813d01d236e2295c0ef00064cac92985fb039a014c227936101521dbc44387b30f16313c05780c1017602d40cc852b270e4b349c48371269e05ec00580e9050e36b4153804d013d4e2670d819b1b3d4e1e295819901de000c99592530bf60734029844f26c202a43b788870f661e2c05780b51c4e0dc40bd938900164e1c14382a7013e360a713c121000514ae01b8e270b62171c0f9852b1c5e163c0b780ef00064cac92985fb039a014c227936101521dc443a878303364e4c6c784eb272d14ae71385c703e616c4001932b01de494c22793610bf6073402980a90ede221c3d981710ee221d49c4858f02de06643c1938f272214ac717939781de000c99592530bf60734029844f26c202a43b888750f061db4442879b0e3a4c64102832925d23c1c73993958cce19bc1964e278e4e1694713539383364e2c6c7539181de000c9959253039a4e2c9c7cdcd1aca4e368fc935f84564d7a9c5c053024d4e260ce8e1b04560ab41434e27889e17ec07780032656494c0e6805326c202a40b8816f03321dbc44387b30e7a0e7406180bb016a1b2439387250db607dc713819b033a36e40789387027a4e2428c841d096e00bc25f822723f2004415383f9050e39ba9c4c0f102394e1e001932b089e4d842fd8c4f01de494c0e680af018202ec027804b1ae24d3c6bc4e2780064cac2279361073a17ec62780ef24a6073406180af018202ec05a87270e4a38e470d8e35269e482c713938587fa12da9c1c0ef00064cac92985fb039a014c227936101521dcc43287e70ee221d43ff8c4f015e030405d844b0c064e06135830d06520f2c1d4534f80a602a43b988650fce1dc443a87ff0ede221c3d9846907ea112c301826704d6089c1948287269e0ea29bfc3cb06194df66f58dbd1b0e03b40d08174a6f71c9c3948c0b180e15cc2968ddea6ef000c99580ef25b30e8496c8e16a6e719c4253537181de000c9958dfb039a014c0f98dcd26324d0c1cf8200a6c71c9c2b98a6ea6c30b5c9b8535d8ee221d43ff83f3005a014c234936108952fbe19482648bf7113c2678f06889f10dc001932b01de030c05a80630d921c9c36c87250e524d7422784cd098e3bfc7398e0f1e063bb40fa846f096e3b141fe8371092617ec76985f317dd113e001935d089e3c0a9adc1e91dfd113e06181cd00064cac077925301821c943518603089e11bc73982d704fe19b2227cc4f000603bc2278e03248e3802227c00326ba3c0c2278ec5189e000c92381e71c414d569bc8ec903ce38d2227c44f03ea3b12227cc4f0006113c76492471d65113e23780c30e4a03043518603039a3b140f8935501da113a9aac1f9189e000c07781f722e3491c6e9444f80a614b40939171089d4d3633884a2a4cb1c949b9400f85ae0dc4006800f02f6127c1465257805a0992562c28108de19b602992568ccb0dc45f6433589960cd2297c0370a5309ec03343358e4e1c9456284d124c90cb619a832d22890dbe07685730cda19940bd81770b3a)))) (q (q (ReplayFast.packedGroup 6 0x1d748c0828d07561e2c443876f1cd202a21d5c17702f203b41b88dd4851b0304061800302da07d46ec80ef2656494c0e68053075636f4054400b9aca00140fa813d02da1c9c3928729051a002c6d291811cd30cb49724da5a54e49fa005c28d1aca0304061800302da00140fa8dd903e604f4077932b24a6073405780530e4e1c94054876f110e1e2c3d9880d001612948c0873f8e7e03b40bd8c4f86e23b1239fcdd51bbe003c9b944a59d7e0dc46d2428d9aca0304061800302da00140fa8dd903e64cac1d5873e800b000c99580051aca0304061816d1bb23c1c16c8c4f248e398a002cd650006313c0b68dad027a03bc9959253039a014c054828d248e3c1c73484a50e4a1c9c8c080ef00064cac92981cd00a602a43b78887101a1db44428759027a00149b98ea6800b030c05d805307e6001422c846300d139a60b68ea4894b000c9958e62851b1dcc43288330ede221c40687b30f16494c0e687270e4a07dc146817902ee003425283711d7e3b3c8c093731d8112963b78887101a12843a1428d839a02bc3938725051a002c2ce8ebf23021294760459d8e4e1ca4196c3711815002e71c8ecf23f60dc4153817b00160a1a146c7271c364e2473b859d03fa4624629413d82da03bc001932b24a6073406180c1017602d402987270e4a04f40f281e703d214ac6ec844f1b5a0dc4054876f0ee6221c432878b0f6620343f38d65051a460419683351cd203b40ba4e6986e21c742c786671de215c48ac9395075d0cd66f585731bbd0cb678985731af10a36995844f06e21c9c3928ee50ae63b6c1d784b70652495a09ec16d0006073406180c10e4e1c9409e81f503e60cb46ec828d1cd21d748c0926525ca0dc47149343066938a66f884cb1bbd1d760f981f502da03bc001932b24a6073471493530eb939a69958e6d24ca0eaa6eccdd905ae0b6475f92651d9d37669958e651cda49949b0428d865a04f40f981f502da03bc001932b24a6073406180c100a61c9c39280a90ede221c3c587b30eba46049328dbd1bb205d400580ed051a49546f84dd9827a0cb46de876d110a1e6c0fa81cd0e4e0dc49608e249b7b1dc443a87830eda22143cd81f500064cac73293711c351d766ee8e6d1d7e03b498f432d865a35943ae8335866a38e23aec003265605b41d580a702de05c40cc80ef24a6030c05d80530336067478384cb254e36cc6bf8edb23f20a9c01b822b050e1ed443a87410eba004403483f308c611621d5c743099639fa196c13d03e607d4001932b07560cb4337d36125e50cb609e81f503e60eac0b8816d01de000c9959253039a014c393872501521db43b78771110a221c43a879b0f161ecc40687830e7e36948c0832d1c724de47158667801e4d32196c16f0b1e05c40cc81f303ea05b407780032656494c0e680530e4e1c740cd819d1b7a4e2c98c84eb065216942d882051bb239a4333866f0ce20cb47604e69a5d23b126ecc3290e3a3b3c6bc92e90ce619ac1964dbda71e363a6d2c1991c52066c0ce8db1271a35ea39fc0ef00064cac92981cd00a602a43b888750f0605b406080bb1cda386c6e693190652493413f826b0c3e39ea1d5c16d01de000c9959253039a030c06087250d4649947148ddd1cda3afc16b9365249904f60b680ef00064cac92981cd00a61ca42278dad027a07dc1d58f0705b202a43b68771110a21d43cd87831b4a1cfc6f592111c691cfe6d28003265605b422780ef027a0eac78382d91b5a494c0e687270e4a15cc6de91811c561cfc6ef4dbd82da03bc001932b24a60734714873f1bb9369607780032656494c0b68dad039a014c227813d07563c1c16c80a90ede221c3d987270e4a06640b88dbd1b4a3b926dec171033203bc001932b24a605b46d681cd00a6113c09e83ab1e0e0b64054877110ea1e0c3b788870f661c9c39285731b7a4604715819b033a36cc6bf91f9054e4e0a6dec16f02e207343948ddd2716166c2e38c128757313c00180ef03ee491c0b680c301824994752413d800605b46d6932b089e03bc92981cd00a607c4295837105ae02a409e876f110e1e2c3d9817500160a1c15380ef00064cac92981cd00a602a43b988650fce313c05780c126fe0eaa6d6c0c301821c9c39285fb26b23b949ba9340827b0664001932b02da113c0f8852b05ae0dc40779253039a014c393872501521dbc3b9888710ca1ecc3f38d65027a3b947898da59c6a46040cd819d1de236f46c3867123f20a9c145413d8a560b5c1b887270e4a15cc6bc83ab027a38a48c0920a827b1ca40cd81fd182617140a4813d1b4935e6393872523e935960b68003018603042fdd2651dbd14ae39387251d7e3b248c085731d81113e3a185731ced05b607780032656494c0e68053089e17ec0b68e171bf636b416c80a882db1c9c8b8816d0e52302c8b8816d24ce14ac0e68d651af207d49bc93431ba935e693385fb089e03bc001932b24a607340298f071af202a416c8e6901da37326bccd6522e237626b2d17124ce17ec227816f1aca07d47348d78a2e3499c295844f00064cac393872503f2079c9aa8e651d9e49246ea852d1d8219c42b98cca82db05b4933852b0bf6113c07780032656494c0e68053259e45c4054934f0e4e4b347835171a4ce14ac62780ef00064cac92981cd0ede221c3c5817701da45c46ea52cf82da) (q (ReplayFast.packedGroup 6 0x3b5a769c07700a639447478ed3045a09d401c846900d61d644428739002203a40768db91bc604ec755416f8e4e0014001923502dd369625b83fd00420b8c6d280c682df0014001872702de13142d7518985e249925f5c3cd17d535ee36c86d10e4a0b9c351928f1af545668ac85aea2e3014c30191f704ea09e474c473f80a61c9435186a50c061cfc781515989b21374774416f82de0b5c03b81d900a602a43b788870f161ecc40691591dda199e0ec80770ccd3b3e96a86a29b7b0b9c3518d7b8d4a18c26b6c4dd1e0d05be002816f0e4e000c91a416f800a000c6de8ecf024205ba16fc00324dd05be8ac82df03b20014739816f1ada00140ec80771af6000c39383c31c9135ee16f80530152000c39391710102000c39387250e520a8415383c30eda22143dd82df1d0e09d417d4d6d85be076403b8053015235b46bd8e3ea2e303142d74d7b8eda22143ac852f80a614ba6b6c08100a6000c39387250e52182c2d780c5054a3a3c113813c82df020403b80530152001400187250e520b8412f82a1054a0a9c113816f251e1db4442876300ee36b46bd416f80ee014c054876f110e1cf43b688850ec600dc8b88e4d1ada0fe40b7517180a6182c13891f682df05bc0435159800a36f47834ecfa51e49fa75ec76d110a1d6473f80810c26113472e4ea586624852734cedf098e3bb2713c2d105b638fa6ecc72505da1a8c30c86ae9b7b1c9c00185688eeb1c9c2b4c4dd0b5d00160028efe875f18d4199c60b1831097e170933082df05bc0084005800a1aac002833302e6097c1d78ec50a57491c75543af83b601dc1b88c4f075e032c6c180d11c5e1c94393918100c61ca455f806517ea12e4248815b1d550ebe16b935900a602a43ba883510ce1dcc43287e700be3c1c1d783290d2a180c135425f866605cc002825f0ad214ac0698ec505ca3a3a295c00502e60ccc12f856901061c9c39280c5096e0ff41f982cb26b2076c03b805301521dc443a87ff0a560b94355452b800a3c1c029852b1c8a4d5c75e45698e4e1c9436891810db218d43948371254e3c1c2b48c1a84bf36f412f80d101a63b1474792311c5d097e002935900ee076c1998dbd1e0e0b6402980a90ee221d43d687250e4e05cc8c08edf05b2000c02987291ca23b14116860b07920ca412f4dbd800a1b44392872702e6460436c863506661ca41b88f071c4e306a6d2c0db09850cce00280030e523694199932b089e399417783c9078a1aac1948351079648c46e68e1b01da14b49848171180d0cce0028da51e0e05cc041935903b601dc39387251ce636f406282cb05d60b8425b852b1c8a3a0c1fe860b01a609d41998ebc9b7b39cc0028f0702e6000c3948dd91b7a359c16982dd078a38fc1ed8e429b7b1c94041872905420a9c9ac81db00ee014c054876d110a1d8c6de4e279ca2182c76f4da59b4a39cc17080050d5536966ec81211b49376606980cb1ce63a3c9988d829b4b00141ce8d670e4a05cc041935903b601dc029872901521db444287631e0e369415082a71b7b1aac9988d831b5b00cc0454da5800a4d6403b81db073a359c02980a90eea20d4433844f1c76182c34a4d6586c205041ac473b84ea1cea627c2e30d552cae17086aa958b014c39287290102184c1528e4d003e00b411382dd015209c401b876d23ee2214301936f25311efe06984c7158900160028efe8cdb09d4336473f84f247da336c7bf240d03be06980cb1ae9001607782f105ce0b2c06280b70ae6076c03b80530e4e1c947769181096e0ff47288e8f1dbe3b4c13a80d3099a00e4234800501510cce234866c851b08b409ec27523ed03be199813d00061c9c39280ef051a1a8c0b98083230212dc01083fd018e130c04a80db0d5e195439f8b2b08d23b4a595c72917e920ce001872907920ca43578e8b0c360b3490d8e4c851b04f4199857309b6135c76d828d26f50cce1ce80030e4e1c94077828305ae05cc041918109ae12dc351802107fa0ccc063475d9afe0b141d5c2ab16550cce06484c301b2036c357861b1dbe076c03b8053099a39447178e8f04e20cca0b9c5731dd904f677f813d07561c940b980830e4e135c25b83fd098600840b6813d0006031c04a80db1ce63b141b78e8e8e7f14ac743836f855236220b9c13d0ae60dbc0b9817100061ca419a8ec105e60f241e2832907964c24715921f1d4d0dbe77f813d06de0eae1798ec486df1c942b9828d01061c9c26b84b707fa130c02e8003018e036c76292c323d90a3676082f325863a9a0b6c72901021c9417682a5005a1c9c26b84b6827b0dc4077c5730e4e1c943948eed0106135c25b802d1ce60bb415240058ee24ae4035400381de383c00187270e52302c00281e7189e389a001c003254e3bb4002857326b5002e789852d1be1000e00281e903ca079c001932b1ce6378c76283711dfe1ca49b44005a6a2000c07780c301821c9c392816d000a38248c0926526ed00160b680ef00064cac92981cd01860304029813d000a07940f381e91bb236b4054876f0ee6221c432878b0f662034419817b24ca1c94393817b23020a3439f8df100163b3a146c7270e3a1c9473287431b9a39dc73f836f19f905ee6ee8e6d1d7e002e076837102f5001609e816d01de000c9959253039a030c06080530e4e1c94394800503ea07cc6ec8d650016) (ReplayFast.packedGroup 6 0x1ca46b392cf1c1e480c0cb802901ca0a94952849f25854b4e06280b9000a0e8400187270e4a1ca46b684d51c1e3bb40cb867100520a9473952cf8da2112436c84370c6a00147838e0f1ca23bfc30592031bc64b362968ce4a3fb1b4436c84370c6a499c8fe52c3898a00141d080530f8601e4054877110ea1e0c4d186711c9a38e46ef49a380a637c471c8e5c8f87131406280b900a6268c71d8dcd00f60cc405487c325794a9e0ee8df11bbe49b63388dcc9c730cc40924d8b9c7248fc6c552679cfe182c71d51fd9c7637341988bde88933b14173800500061ccc3938729254e1124002872724ce383c8fa920323fa378a933c00509ba05bc26d84c5017e02e424f82e70006014c393872924ce382403c82d72406065c0548ddd01ca1dc443a8783024a49b41988e48a5830b6c71d44499d8a127c173800500061ccc393872908924a9e707920b80fe48a40cb801d01e6482c063521f80fa12fa24fc005000603440658e2f1b0648fc7074449800a13740b784db098a02fc05c844905ae01e400180530e4e1ca4054877110ea1e0c24f926d1c1e47d49018197243e378a936c0050006014c39387291c12480c0cb8ddd0052039409283291b25487e0728dbc893f112403c82d7000a13740b784c500a602a43b788870e7a136c26b80b9093e394490f8eec893f01e400283a10006014c39387291c12392476d8197045a127c07280f3002200d46d8444982421122905c0db01c2072a67cd2330eb1078600280030e4e1c943948e031cca01fc0f0444985ce000c224813700c2482c739444988920b9c00280b909ae137426d8cf924ce268c0b782db243d11260658448a43f01ec262800500a602a43b888750ffe383c8fa921f240649c46f15267800a000c39387250e5238240f08e6c99f3001400187270e4a1ca46fc81e11c75268e00280030e4e1c943948e0b1cde0786936819682df07740f08deb2406384a002c00501a63a3c0b7800501a2268a562ce451e0e1c9c36c86d10e4a18d475f860b19f105be00280cb01a63a3c7628ac5089100160b780050d55499674584c91d2935ee1e68be6865b16bc7644005800a0cb400187270e4a35ec76f91811dda13249494d7b82de0cb42628ecf098e13347768d7b1dfd1dfe3c6877ea47b3b7c8c08eec9cd313140b68dd91cd10cb60b7832d0d55184e8c08634865b499c932816f00061ca417983c90c260b3491e832900ee39441a88ecf1bc60cb48fa80ed03ae4d2a91ed2650c260b3400192670e5219b617983c906520f141e580530cd9184e93382f324ca000c39483c906520f141e580530e4a39cc0408613241e0a9472882a7044e09d4167923ca4cf3b1456280058242394493280050e4e09d457d526582de3a3a92bc37106622e32767c7251d9d495674a852d1b9d0b4e1698f06a4934b4c16a8e3ea48f39cc90bc59d1d8914ae783832d89b63b7a0b7c16f0a560cb28fac4dd1dfd0cb676280050e4e1ca4196812102dd3b360638ebd80fa020c25f4e218e4e1ca46054dbd8a5a049a6bcc3f909412b16002859c82df05bc39482e5000636f24d1c00305ca1ca41e283db2462388239fc2d5240d05be762800500061c9c0b784c50b5e131439387250e7e4d6478984cf09964d044d1473f898a1c9c39281372302485c77f416f8e7e0b7c00287270db21b4426c84dd1ada05bc8fa8e508e7f39440ec807700a63b3439f8d67015200143938729249210dc6bc832d0e4a1c9c8c0843703b201dc77f8ebd0e860b845624ebd80c200140018727134e3af406382e11ce53af60b5873301b603842248e2f038e06749b14d7983b201dc02980a90ede221c40687b30f16001475e92471af1492600280030e4e1b643688635134647b400287270e520cb475e473f800604dc17380612416394473982db045a1cfa766c1d900ee014c7668d6701521db44428759089a3942923c00f09413b360ec807700a6135c26d8eed1ca23b7c1fc82db01521dc443a87ff243e112c2378ecca43f1824766521b910e203290ac08105c2031a4d1c7270e52302c4d183711cda4846170920b8e4a1ca404082a123f70c2406351f58c6a47b63058cfa9e2335dc12f8e649df7097c25f4def9bde182472c852d1b9537be788852d1bdd200e05487c3024d019600180530e4a1ca417983c507921a8c1e583290d5e180c31b86191d32392413a8802800b0014393800300ca16ba76bc7270e4a3b4e04184b680cb001426e86ab0006031439480651d8a36f61e283db1d5518163388c1e85a70b4c16e8e3e80cb001400180650c0930761988bf18ce22e52302c599252505be26c8ede80cb00140b780d10196360c03e80d31d1e11241b880c90006018c39386d90da21ca421b80650b562fcc09b86051e0e18d47178e51097217043058ed709222fc25f9c05f05c6031a032c00509aa0192302c437026e0ebe7768f070ce20eba224cd8304be39ca09bc6d90da21c946de406582de032c06980d10146001402986c90e4e1c9439486db1ada3bb47478e2f1b060fe412f8e7306e219c433388870ffa0194225844917e6181478185a50cbe170460e8efb0a4e14fc6f18bfb026e146a032c7250e52019455d46678f161ecc4068666875f10dc36c86d10e4a1ca41d78e509d9f0bc47674d7b81061c9c39284d5096e0ff41f980031af63b4a76bc46d08d2))) (q (ReplayFast.packedGroup 6 0x65c07980e5005600a422480ef240600141d0828d26c2002c029807b050202a426284c909964812140c00507424cac02f80530eda1dc444288750eb21e0c14086711cda367c95e8035065201a4231832b84ca031422c42818eda22143ac805f00a63704774803500ce01a414084631e2a187c22e42df801604b4224800500061c9c6b3867324060b7c0ee816f0786377216fc449025a002c6b3867301de480c16f8da50ed10b7e0968d670892002c339807f240603bc39387290006065c01480e506560b7c294856789963c1a294d2e100f61c9c394807f0006065c07280ef2406014c054876d0ee2221443a87590f061ec42b393670a51159e03d85668f63014c6e78e391c7d0b7e6c582df134519ce00280031c2e37f47058e091bf201ec2658673251e05ba339c0d300a602a43b688850eb2034c226413d854e0bea005c12d089200141d0813d265648f490180ef254e4d84005872700064b4c2d7452b879a0802005d23d0e4e1ca403f8003032e0394901843724fe00141d080530a5601ec054877110ea1e0c33586730ce2002c093467380a636f473b466ba4da37c2295c0531cde377c77880790a5a200a146ce8b1cc219c474d413d800a04f40b792d31b1d04f6224812d1ace0a34393872900fe000c0cb80e50052480c077832b0b5e04b46b38449051a01fc90180ef0e4e1ca4001819700520394195843724fe014c33580a90ee221d43c187fb025a11246b3828d240619ac393872900fe000c0cb80e50dba1b441b080ef086e49fc09e852b25c2159e15385668cd71b4421b86d90c6a01ec77a8ddf1de24a64296898e8acf09d402991fe8a573a2c99f8dcf24aa01ec959413d851a01fc90180ef0e4e1ca4001819700520394195843724fe014c3e191fd13463a2c03c822d253204f2195c7250e52031415292c2851b10dc36886d90c6a001470b8df90c1600146fe8275162104b6224852b1d9e14ac6c7852b00061c9c2d784490a560a34096807f2406000c07787270e52065c00e866b05da00ac7138053065638fc71d8e4926ce396403c8461256a18640548e5b0eda0a04910432b889214ac146812d00fe480c00180ef0e4e1ca40cb801d0cd60bb40158e27065609d42b387b108c219cc7528dde8f633a946ee4673845a01e4029860322e249cc26487b11bd620d41989260865711247458e8700f60cac230466b9c4e1c9435186af0c6e186474c8e491b1e15be6d08ddc8acf3a946e6432b9cc249941169170825b389c00280030e4e382c6fc85af000a38246ec8dfb045a0e84335867300f637f413a80d300a61c9c38e872902de384c09691f701521dc443a87ad23fe481c14286f70656302c2b7856722890a3629584491d9e14ac96792031b1e112407786dd0da2389c1b0828d05da1f0c7458da59c9a377c6d0c2751d49363e00280030e4e16bc0b740ef80060344069926901dd1f0e1fc84c700f6389c393872900fe000c0cb80e52406014c054876d0ede1dc4442888710ea1d6439e87830f5a1efc3e187fb9b964abc09347c38e4e1ca403f8003032e03cc072920300a608b400880351b42363c13a8331240d1efe393872900fe000c0cb80f31cc2367c94e8e3a851b1c9c394807f0006065c00e802924061c9435180c7054a180c06485af1c4e00140b7828d1d1639346ef8ef104ea14b41988aa4851b014c03d84c71ce639441468e8e8a571124002800300a61c9c3928729017202fc06284c509ba136c24f816f259e480c0cb802901ca03cc15283a70a563a1c76d8ddd1b6201ec054876d0ee2221443a87590f064a740928bef1c9114ae2248729018a1c9405c872700064b3c0cb8029054a0e9c00284dd02de02fc29582670c06186c3df43a78ff60e9c73047bf9e0639cc7768e8f00f21efa295c729018a1c9405c872700061124967819700520a9407980e52406001426e816f093e13140298e270f8601e4054876d110a1d6424f8e511b724a7474744499d8a112400187270e4a14ac703932b05c6482c91e80831b49381e295800500061c9c39287291c0e39fc0419181096e382401581969cff381c2248d670a56000c39386dd0da24844901920b06c216bc1708729240600141d0816f1346362c3a18e4d1bbe0cc45cb828506022ca26c5c7270e5201fc001819701ca480c00283a100a601ec26586711c76373419881250f0a21943b980a901a2032c70d923f1ae1268e002816f0e4e1ca403f8003032e039490180531cfe3c4c4d1807926b21e1443287731b1602a2908c0050006382491e80612421381e29580030e4e16bc70352958ce239ca703c6d108921b6421b86351ace14ac002800300a61c9c392816f254a126c04184b700560fcc1fe91e91c0e385c94a8469099e112c4e087ff10ea1dc424f80a8a54b1b4422486d9086e18d46b3852b000a0e8400186dd24fe4b3c901920b06c20b848fe8079254a19c494c8ef1259a377a952c7270e5201fc001819701ca480c002816f1be2002c72e83312566362e06880cb1b15482e39987270e52482a91ec00525b114ae224800507421c9c39292d302de4a94995936125d214ac739867124794ba605f932b259e480c39387290172000c0cb802901ca4b4c2628d930652127c77f8de31ce614b403c92b2a5cb37349848e1aa59f001470752a5800a4b4c0b780c50172112400187270e4a) (q (ReplayFast.packedGroup 6 0x34bc02d80df0502136c76642819bf2370c19880ef1c120a0470941d582e60a340ea806109b64a3c17382df01be0b4a0eac6dd0da20d84393813701de07547608e451d7e3b246ea852d0ae62f0c57582510d3a33220eac1d5026d0b7e36e86d106c2000c39387291a6e34ac6a385a924ad0a3617386dd0da20d840018d3b1cca39bc71d8dcd00b6037c198828d09b60b4e90f80c6851b373439380ef1cda39dc2968573178505ce0b98e0e83c30dc439287290c0a04b478941739ce605cc0f0828d028a3a9a146c6d102e61b6473981e1051a4a3c31a85990e4a1ca41698e451d7e3c1c3058671158a30640b8928515010b4e1b883af25250a367768eff0ae6491a0f0c0030e4e1b6436887250e5234dc6a38d4f1ac20dc43388c090b524a3c31a83331a9905ce7078e7303c204dc94781730006356c0a28eb282e705cc90b41e19ce63b140eaceed23ea04b61b885731c4101960018d528017002c16b82d51c89002e9608e64800b15cc75940038e52000c0058065000a0bbc1e283c907960ca41a8812d03c248c494f81d509aa482a0f0c12d06560012096c00b000a000c39482ef07920d0c1e2932b0e6604b40f083f1247e48dc2248005001607843558003025a01fc177805f24521ca41e2873307920d0c1f88219018e13741a880651b9e077c74a41e1825a002c00280030e520bbc1e4835106520f141e5932b2462482c16f8d6d03a904b6005800500061ca417783c906a24cac032929f24b248f49188672800b002c00187270e4a1ca40028083259e480c0cb802b096e031426a83c507924a6c1e5832903a9001600580030e4e1c94394812d00fe065c014926b025a000c90181e1001600141d082d31e0e0a3416f923f246e112695b8d88865b21943be42df80ca00141d092c70ce24b22169c00b0006480c393872905e60f141e4929b07960ca42b481d58e4e1ca403f8003032e03949148199240601940ea930903be38d20eacdc703aa37aa096c1e100ca0284052800b000a000c02987250e5237e46fe8275025a020490782eb054a0a9c1e283c9044e4912096c00500ca0284052800b00061ca491e866d1bf503be26e813680cb019424f812d0656002c032849f025a000c39482ef07920d4419483c507964cac0418727246203bc9148197065a482c0cc80e509ae4b9416c8f0681df000c005849f01de04b6032808300061c9c392872903c204b40cb802b096e031426284d705a60b7a096c06503c21c9439391810016001402986d90da237e47048dfd04ea0b3c0968f070c6a133c305924b11de490a032c00b00ca000c39482ef07920d0c1e28733259e48a4224856f842a0fc2224c729259e000c00583c900c648c4985432d8e4e1ca403f8003032e039401492290332002c17783c906a20ca41e283cb2656017c029923124164b9405984c500f248b4054832d1b8d03be39482ef07920d0c0028e0080cb002c36e86d100ca112490180ef08b34c4499e83db06b9112606980d10016001497e8df480cb002c00187270dba1b44392872900ca0b2c1e283c907960ca4224807f240648a40cb929b06ba066401480e507b60a9492492e488931ca4005800305960f140028df9059e4bac6fe40658016000c39387250e524b3c03f8197005249ac22481e1000a0e8402980630e520194783828d099e132c72886910e8609d455f82852519019622484c50e4e1ca4967807f0006065c07292290332002c90181e10e4a0bcc35183c507924a6c1e5832925ca019426388331bbd1126967800b05be0bac224807900f639ba224c0050742078400592cf05be0bac179828d1e0e014c054876d110a1d643df86710e76393216fc7270e5201fc001819701ca00a491481992406002c0298725078a0f2494d82a507960ca4972807901521db43b8888510ea1e6c3c18201024a371a0f0c00b000a000c36e86d10e520b941e283c907b64bdc1ae400b800a000c02987270e4a1ca4224800b1c064bec03f9203032e03bc014802b01ca0b7c7609181096e3afc06284c509ae13540f082a50cde3b2403c81df08b202a216fc00500164bec70187270e5201fc001819701ca0074014844901de0e8403d82df1c8a4cac73283a70ce23c1c17885290ade077c764867389ba3b3a2b7c053065a02a2294c4c5098e462475f432d80a61dc443a878317de049216fc07b000a002c97d8e030e4e1ca403f8003032e03cc6d492290332112407792df1d064a743ad88870eca0b7c0e88e25247e02246bb42df8892002c74180051c061c9c394807f0006065c0798da901de4a743ac88850eda0b3c03d805301521314264832c8017112400582df06570cac355445980a61dc443a87831bc636f477f432b89ae3b3a16fc7270016001400182df246a05ba16fc4491c4e1c94393800b2302126c00282df0ed2382472480d3240615ba16fc00b0e4a1c9c04180030dba1b4439492cf2406065c1b0802b096e13546f18e511dfe0cc4140c52d179504b6002800309ae3b5c01591e91c1d002e00283a1025a0b7c995923d24064a9c09682df265648f4393872900fe000c0cb80f301ca00ac014844901de480c9b0800b00a60a0476d8ddf1b6639bc01a8079065602a426293590b5e3bc2195c05f00a61db43b8888510ea1d643c18069024a118c194832a850304b416f932b247a1c9c394807f0006) (ReplayFast.packedGroup 6 0xeb40ec80a90ede221c3d983a184564c5a17cc33509ba1ca402a8059113637740f98bf2801f05cc19a83ad2656494c39282e3025a137435286a30c06019439986c90db20f2c1f583070bfa04841b883a1001e0be4227ce2f089303346c142f981be1ccc17c43ad898e3b7a007c00f1c5d0e8639488d5126a090447f400f85ae037c0ec805f01521db43b787710ee62214443887510ca1e6c3c587b30ffe1f9c00793490652364c00c802500e22fcc231820108961292096cec51dda05cc995812c866b136c8c4417382e6383a199c08122850cae00181571a8d05ce0b98ec485f30cac94342df85da1a8a143c7250e520dc41d04281800634ec2d4859c83cb020439987250e520b24150417382e60794355425d80061c943948d611a7634cc338837117d50796001825d03ca0a1c116c7651a9d079639981730e4a08b404082ed0e520a8415282c904ba0364113801f1c4e1b7436880c303ca1a8c1b0860305021dd40f481e5000634dc2d4826f1a56015c3c6825906620eb2143c73302e61c94116808105da1ca415082a50592097406c801f1c4e076403b8e69018e137426d92770892127c39482ed0e4a020415082a7000634dc928826f23fd0976116872905da1c9404082a1054e05cc71381d900ee09747268e8b1c56015c13783cd01aa39a4900425d82e61c94116808105da1ca41528227003e006412e80af01861a8c1408769000634dc69992a304de015c1e6917a8503007c00c80030ed234fa12ec7330e4a0204176872905420a941648227003e0a9c71381d900ee000c734828109ba031c06b825d1a7d0a0671381d900ee3a3c12e80d7018e136c93b8e5100ee0764713844f0ee221d43d6873307da1b74368828106c21dfc199826f04ad0a0603b81d91c4e113c3b688850f760a042b9814506690a0671a80d504de4db212ec0031a6e34cc951826f00ae0f34900422d82e61b74368828704ba3934737822d03ca0d8417c8dde845b39bc11680571d16000c6a787250186030435180af01761ccc1f68e2b079a03543a1917b0f6209dc779425d8e4a0a1c06180c10d4602bc05d81730dba1b4414081e503d20d8425f825d0eea0b7a12ec1e903ca180c05780bb1c4e000c69d8e611c7639dc6e687b100ae15cc1988e7b0f1a0eb413b825c85031c9414380c301821a8c05780bb02e61ccc36e86d107da1df40f98361097e0a041b8877500061ca469b8d3f1a6634ac1e68331170d1ec6022875c8efb1ccc0b983ed096e0eac3bac0450ed31abc3aec65500e10a1e0b98003050e353c3ae876582ae3a9a3aece6f06e23a2c39983ed1c560f349b547439cde3a2c39987290eb91cee399815707d111260018d3f08923a52336c773015118160a2836087571ccc39482c5038e18141b8866d0e7615cc71a83ab1b0d1cee393872917ce2cbc1e682ab1ad119b639387291c3a35d474a819d0ae62872302c7271cc235c470d8e77033a0f342b98a2e896f000c39387291a7634fc69985a906e235ea143c065050e12dc0ab8e42896f0a1c71d837102e638fc39987270e520fb470c83cd17ce15cc2b48e58850f05cc03282870eea127e77f84498ae6055c19ac7330dba1b441ac83e90efd0a1e0b980651c4e1c9c25f856901ae015c0ec80771ce60dc4116844f0ede221c3c587b3050e0a9c9438449033205e40ba80ed0669113e7478e2f1dfe03549a2444981ae1ccc941928682e705cc70743af847200ba1d0c671267104b6739812d1dfd0be6198872905f105ce0b984bf09760134032847f22ad0a060f480af0176000c3938d3b008a169403881e18aba172a0b9c07702e607340619277026e49fc6b381e11d8239147838ebf25e20fe430582811baa03b41d086711e2200f4008873d110e1dbc3fe80a924e203349aa43a18da2391406181371e0e3afc30580031a8e1b6431a87330e4a1ca45628c190ae605c47648a811d3e07a4195c15103890a0672280c3026e3c1c75f860b0da21b6431a87330e4e047c0f292631c4a15cc56286711cca3c4412f819d038e29a20f0ceed02e6030c09b86d10db218d436e81e106c212fc12f8f0705023944198832b06e23732140c7250e520a041b88bf085a7122c25d41e182e6030c09b87330dba1b440f281f303c205141ac83eb0efe15cc77f428d890a01c20f0c6d10db218d400187271a6e35846a685a923d905ce77d817283ab4a2c045417382e60754707828d03c23b1436e86d106c21ca41b882d31c9a377c1988b9685a70dc421b86dd0da20d8439387250e520b4c1d083af181219ac33883311cb90ebe21b82d30e4e16bc19943a189b21674199c573066a0cc472c42d386e21c9c3928729171a2e542b9867122b23c4a0f0c28d03aa383c00181e11a8e3b047838671158a15cc7648e9f02ba055c98341e18da2075436c8635051a383c36e817306c21ca41b881e11c9a377c77a929906622e4a0f0c28d03aa383c36e86d102e60d840f082d324dd0cae3928729066237746f8866b06650b4e1b882d3065639441988de2865702cc05f86d10db218d43928729172a2e4c3388e5d1dd2182425f84bb1e2a01148a942d380061c943948d371a5630746b0428d83aa383c36e86d102e60d843938e651c7637341988281086e0f0c393844f179d0a0636c86d11cda18d49338bde83ab1b74368817306c2000c17381d51c06))))) (q (q (q (ReplayFast.packedGroup 6 0x221443a879b0f06081409281270652166c3bf42878006480c695805500f61c9c914819904021e8443287730152131426485af1ab5064e0018d3b1a7e1ccc96e8d23058a0aac5a2417b9d8a3bb4007800b24061b7436883610e660fb43bf816b0e9e12740c9815102ba480c0bd8e2700f6097c0ee828b0ee221d43c182d303de0be40cc828701ce36e217cc1dd240605ec03f87270e52065496280e50662049c72a85251cb10b4e901817b00fe1c9c3949229032e06640728286851701ec0548e8f01aa38ba143c1dd0eda1dc444288750f361e0c09283311c7e3864958852a84bf480c6e38dcf03a603541e680a90eda22143cd82050402379c2da81991bd607bc91441938efe05ac3a7849d00f6389c901817b00fe000c39387291a6e34fc9518d2b1a660cc40ee83cd01521db43b8888510ea1e6c3c181211a4e03cc99281948243039c092400b80160b8c02f800f00fe000c39387290242078c07081970052005c6c98267261e1d746a941219d8a3aac007800b00be04846c9802923d207bc901816b0e9e01940ae8151039a030c2e381931c56377c7778ef1045b16d42928cd883274cac0c9920305c6378c77f80550bf636e4145852d01ce45ca090ceed0016019406f800f0502017c03881210459064e94a8f0682430194007800b02ba172c1b18151065205ac39385a502de064c00582d70241064e39385cb24060cd42d283ad00f60b8c0c9825f050e030c6f1809d00aa4b143c2886510020a2e02a87250d46180c19a83ad0bf649c477f4287813a48a212fd2030e66072c2278de300aa4974962400b801e002c0b9c1e3247e12fa051c0031a85002e762800f24061b74368836100ca002c6b3816b0e9e01fc39987270e4a1ca40b992e104be0b8415282a7005206540e5930102a2028c7534173801e480c36e86d106c201940058d6702e61b6436e82390d4e016c06f828100e2480c03f86d90db60a34246848b02c61034079802e8503011c03f87330e4e1ca4982417380ca05440b980df00b60be2116c2d30d4d05ce39981cb245207340b5874f240601fc39987270e52113c0e5819501ca05cc7268e2b1bbe36cc6bf8331034a285a0b9c17b00f619ac2b380a90ee221d43c18125066238ec3388e5c80173bec00540a380f605ca005c2e7001e480c36e86d106c2019406f805b0e66002c05183eb061a0b1c96e804502c604de03880ef891212ea051c0650d921b440ae80a323320daa051c3cb00ca1b6436e823901be39cc02d920302d61d3c36484bf008a01c418386a5097617f423f8419026e03bc8b7816f01ca378c05186d90da218c40bd81250f0621d43f283a9050a2c9458f8a8b164637bc31e8ee682e7113c3bf817b093a374c0ee8173000207546c1417b80aa015c6e5417381521dc443a8783024a028e1988e50801f383c0518e9f01460cac00740a3814605ec00781730dba1b44116828102ae04fc1ad828b050e3aea145c2f100be1b74368835b25aa09aa140c00f045a05ec39d422d81460dc40bd800f02e64cac00187330e4e1ca469f86ab045a0a0455b8be705ee0b045974281800619cc2d4422d82e608b400c932b097e036403e80031a7e017c39987270e520bc416082a9013e2cbc10491610b5108b6178805f25aa099a0bdc00f02e64cac36e86d1045a19bc0518281027e055c1ad8ebb02f60a1e1438ea682f705cc995822d0cde003c051828102ae3a9c0b9805f001e08b4995866f01460a0436e86d10e660a2c1638045027e03840ab835b1b26089c171826b00e201f41068bf3098a115c0bd428b81c20b8c02f86dd0da20c3422483e700320eac6c9428186e24cac92980031a9e0a040f4928f1a9a0fe40018d610ce2132c07082e307420c34153828b0f6e20d440884a288930f9c07082e300be1b74368813f06b608346c9826b004a1d743ec8bf2845b003c001822d02e61a9419a800f01c20b8c02f86dd0da20eb40518065097e01f409f815706b6364c135822702f61dfc3ec80c703d200120bdc00f02ae0b5c0ec81732656494c3938221042a169494382a7262e1edc41a878f102200146bc817a875704fc1ad43a180060f9c6a140a382e6003c001932b1a76055c731400f81463b040b9932b24a6003c35585291c4a073c74180d526560e9c19a8ebf00b202a43b78887101a0fe476784dd1d9215cc25040a38e66003c1f6817326561ca40518e8b1c5639bc1e6866484bb04c408140a3801e028c355412d815e02cc2d740a382e6003c39983ed01464cac02f8ecf016613741d58045025a1aba051d32b000634fc25b867304b9003e0518173001e000c6a380df00be12fc17cc6a7008a04b6169807081473bb4007812d02e6019417c81210146037c995866f05c6017c39386a71e0e19c4333888710c61a4c3018267003201c4246930285f305cc9959253025a003c03280df03b219bc02f812106e21a9c17c83a109b20a34242861f0036116a1d0c7250e5249fc0548059127219c477442f981be0b8c3b78773110e21943d987e705f20c3415383a085f30dc406f81d905c6017c1e5830726924e04194875d0032364a007cec51dda05cc171812d09ba0cd4995925300ca037c007830d02420dc417c849f1c5e0b5c1538335075a037c17187250d46180c02f84490bf601141fc822b00e24c5c23187b9100a112a24fc2d7054e) (ReplayFast.packedGroup 6 0x211e26c91749083003c0bb483f8066019a41bc31306e520d63e388338fda0f3a418c619026d20b6093861d0d0120a605880af07892096194836a90471b9c39b481b8a0a04323f1c2a70fc5204e0fa85a690230434196c32d0d0120361fd81369017136c1fd845a90131e0c38c4805837e027a400c2f3078d1ffe2129193230d1ff63b786928ff70fec21a47f98e321e0c1e8440188020ffc37247f5854e027a3f9c0672426199a3f4c3370fcf1f443e247bd859a0aa411587bd05111f963c587b48fc7066404f47af837e1cda1afc66b0f5e1874333435786ae1b5c1af47d5a4f6112a0eac07503a91f3e37992da8c2b018430a47c383a249323dfc079262d1ee6168936c8f6f01d498e47b38dce45923d8c63722fd04860e881208f5b016c3d8475d80b61d72146c06105191e9e0e8938a8f4b07449a347a180ea36b22d4c0030b5101ae029806a80cf014c033406980a601a233dc71f0cf519e638f86788cef1c7c33b46758e3e19d22bac7210ae905d603b817484af015c12b408b80ea022a046c07501190a2603c828882ef01dc0bb444b80b2112a043c075010d128e03d84a288a30164228417980ee05e212dc05704b5096602b8258824f0154093412980aa04a2095c0550255049602a8124894301ec250408980ea0222253c07b094d0dce39183728af31c842bc45778e4215da1bbc72306ed0dd639183748f3321f4411479790fa1f523c9c87d108d1c5644687148f1b22343c9467390ea19ca3c5c8750f4d1dee43a877a8f13221476c466f910a19ba3c2c88510151e0e3fa87f28eff1fd43f1477d8fea1f3a3bac7f50f311dce420883e8ee32104416476f908220923b6c84110351da642087968ecb21a442e474d90d2214a3a4c86910111d1643488488d0b225c3424743912e215a3a0c897109d1cfe3f488368e7b1fa43fc473b906a219a278c86509e11ce643287a08ce3221c3384731910e1e9238cc8950e611c5e44987308e2b222c398471391221cc2364c88f0e611b1643986c48d2721c4362468790de1b12342c86b0d89165e418859689e3204c27840118e9a0042341c74900211a063a280108ce71d0400846718e7a0042337c739002108b60688053045919ae02b873e8ccf03b402a92408ccb017c6c946018e424c522ffc081232917f604091908bf71ba42fe426580be09922cec7250d0509b602f826c84d3017c134426780be099a135c05f04d50a9604082a4853b020414e429f81020a7a150c0810541162604091408547020415143878e520e1a2c3c6e70e25146e375851a8b0b1c9c2c245838e4a1a1a2b9c7270b0d159e39385888a531c9c2c1445b80c2116a09ac05d0269027e03e809e8a431ba4300451f8dd217fa28ec6eb0a411466375851c896f1bac28c44a58dd6147a24fc7250d091186392868080e3016c038445f8dce1c5222ec6e70e3111663738716871b1ca41c643898e520e221c2c7290709114e03f9138832301fc0c8418f80fe063a0cac07f0329113e030845c8893018422f4005893600120b7c1d902dd103637d91a887b7100c8b443ad80be44ba1d5c0031ab50ea60018d56874f000c6a743a18006353219ac0031a7d0cae0018d3a85f3000c69b42d3800634ca145c0031a550a1e0018d268503000c697425f8006357a116d32300cd08062f2802e832f034c94e4193872a0b020bdc26f05f505ce0ec805706624c6209bc06108c103be0f485ae815307a42d6400580161b74368800524061162002c00b0e5202a41e0927501de383c00582e5015220a4393872519fa002c39483c903ea0012077c00b015220a470080a9001603bc41487290782398c18387271c420a145b740ef80160b9439483c903ea20a400240a980160b9436e86d10e5202a41ae81f1078a49d407780a9097e002c36886dd06ba47cc00581f105ca037c03e80c7008a1b7436c86db00e208e4098802f08a6106420640ef814602a677d872900160b941ed83c5015e02ec05a93350dba1b6436d8065097e011403881510472040c01784190975003e44287888017003c0b9800b0146003c140805b0016480c05480af00e212fc96e80ef02c502a6007828100b6002c901807f0e661c9c3949229032e03cc0e5816301ae04da005c00b02ae0192005cec50e66002c1f6800f2406000c0548d4f1d1638ac6ef815101aa0f340ae8eef02f607bc77885c50a4a16d4621417b9dde480c6ef8db301ce015471592c924520664100879f10ea1e0c0938525260e3bc2054c00b02f64cac1d3873307da003c054815102ba064c02a81dd04be03040f7828b045a365c7198e3501ce149417c422d8b8a077411680d5079a0a1a145c4c926e90a1e02a807b00fe1c9c3948287032a0664915422d9d2608b474a428780aa017c01480e504ca0ca4145812484bf003c005873307da4cac1d380a90326077402a807f0e4e1ca491481970396039406b828704be0b4c17cc12705171e14432877305150b4e7198525260e38d2143c05f098a031c178856684bf003c914819900164cac1d3819303ba015403d825f01aa0f34915425f80163a3a0c9c07b00164cac1d3873307da003c9018dc71b9e0f340c9825f098e38a419a8ddc83274cac3928059129e377419a866a815301ec90180031a7e4a8c6958d3300aa07741e681931a4e039c14381ef1ab61324054876d0ee2)) (q (ReplayFast.packedGroup 6 0x138c18889489237180c0fd8251123e246c8c8891c937f02ec05f85ad1fb2117c37d8993201e110c4df500f8ac225927ecc06121c13d463948d569c030e6404e82c892bf0e6470049558f8e0c9a4a4c6890e3e4512491cebb25e920f641e805f00b6227e139827f1e9920f602f805b10773dec13890968f2f09444af41fb80be016c0fd895f135a25d44c689230b22138c37c85b9107620f440b87990a1214cc23384691ea107ee030805f00ba25544ac8983113e25ac48e89490c86164437b831120ae403c8478fd90b7207fc0fd80e7088220f44018797074a0cda4aad19312b625548c8c591232216e28c9c06100be190c221908ea323138c41d883d102e1e6428491d7081e0914290895c929b26b44ba8923129a16442dc883d10861e643c1826f079e263427186f9066214d28c4c06100be4622474c06100be239447088db11ba164427185b9107620f440b8799230a475c20a88ed11d246262eb86308ffb1bd43fe91d6a2ff075c0ec91c8a2f71b7c3718238a2e70a9414f831922e30e441c3516f845245a616e8258a2cb136c22d51618d42177c3155159816602c43515157846609928aac09f07261cda8a9c07900ee3d541c08f3ca28703640d9809ea283102c372513981fa04d2897c0d700e13f466a9870a9f8b088c2e34fa18436171a7cdc7130eca19d2701c38f1c053e4e02e805b044205827c7c879108a17da413c82703553e0e394838f0e6d3c5637787049e2715543ab4f11882a3b062e885f68d6b1ad435b8ec09e0f079c7134efb8bae3bea781c399013a0b1277fc5531b7121ae041808110d53ba604180811dd13bee32891869deb1bec22f4ef38abe1162778c22107e13bbe3498eed8eda1422774c6d30b053b9e34b86a89dbf21e43e392f49db70c9c3be88830e113b662a784b69d1f0e547474ecf86220c9a764c39700fa01fc7644dd59baa1c62766c6e90e6d3b2610e81c69d8b13942854ea7810601fc7534ec18a163afe1938ebb8efa2072753c4f30acd3a6e03e8081058d1f7e3b287de9d331c4c3a285f69d2b1d9433b4e939d161c1a747c07d01024c82736c7230e2939a67348e6c86731bcc19c4e699cd23f440d08f9a9cdb39b481a433986721c24745c75511053a1e189916a9d0700cc034931b0f411f9e3798317064e1f9c19c4e7f842a0faa73dc7530a1539de0d2819b1f2539ce2a484e51aef35dc3644e6f9b821422736cfc5034a3e3a734c19b033a3e0a732c1a11f41398e174822f04cd398623a827f0be62b4a72ed2130249396e35986bf0a650ade15b87149cab08d411b86e49ca344b42a1859b0fd620ec2dd4e4d80ae08a4337488f87f6223a724c0e107ce0c32264c07b09921e22722c5b51ef1390e0f68381031d38fe0708e3b83ce031a71cc0e103d2031a71ac4db089138ce89f87069c5f272489a4e2b8556065c98d80869c531dcc38b481b8082206a713c08105d6031a712c0ff23cd3886338875a900701544014e1d83ae05d499d81269c370c141ca8e19812a0b12709c1eb01f204d26ecc4d31bb1383e0e8925d0255381e8ce87ee9c070ec418c83849c0302740e54dfd85ca0f226fac4e30a76142a6f8c6fd0cb2117a6f7c0f3031d37ae211851c9bcf13cc3ab4de385d60f1a6efc4f3096d37762a88db89bb3100c22d4dd58eea06b26e9c7270e6d373e3c9885a9b9b1b9c8a64dcb8db21cda6e3c5870da617ea6e1c6591a6537063b687169b7b162c2dd4db989e6146a60ec689183936ce27984a49b631c9439b4dad8cb6461a6d4c42d094936962a687089b4303842e181e922c5367e38987650cf1365e216851e9b271f748ce92f49b1f14e42e14d7b8a7e35ec2854d8b8bb211826c4c4b30a51361e0c385849b071a3c3534d7b8eda35e644087089aef20642854d7585d60f126b6c8790e1135a608d84a49acf17742ed802e97d7164c5f54d618a92477c2844d5f89e614a26adc30123f5355e1c88736965f16345974d53a5de0f4210dc21b0416031a6a7c5530b85353608b851a9a8f042c0d64d438a7e2fc269fc377255a1e4269dc2970b3934de0aa81c49a6717642fd4d2f91120c4c95683769a5727243824d27852e0e12691c3070d5533e61898376999315548d24c1d80f601e45c34bf193921c225f7c1f907d92fae03b8075178707f40d54b958c022e344154b9386ee1f745c6c87b0e112e1e2e88678965f13942bc4b2585d60e049714009a4fa002412c4ac580fa03640634a81a5563b4a534c03b00aa03344d18121143b493c3b149a3834a021a4c7c5df08c1112e01c8469089633e4034457d83d603e40c744538afa114a4a7c55d0b9124e606f89358092455247fc3cd03a608b2477c1dd066204920d8c0f303c606c40c748d5831e489c0808528913700dc03542018bce080244bc5650b4d189631086250dc92256138866a880f101c20286e482e70cc40b9921904ad0f961f2873691270afc0e08e36912308a422687a98f52095a447c47d08b522361f08736911717648c34887878a0f1c1c98870910b162c364487d85ce0c3243ac37103b205d2439c2bf0e6d21c618c917890df0ed406347e583ea218a144c22b05121f94126486b8bbe160a434c699018d219e078813490cb080c04492970f39218e179916090bb136422448578bb2160a3bdc77b0ecd214e3bc810c909f4aec101484987f6) (q (ReplayFast.packedGroup 6 0x14b40a7905d006e09c406880670eb248cc927812b0f4e001c006825508a1391603090dc92331bc438448d9836e236482b8e451e363d147fc859900b6148c2e18983029a24627fcc06100b63dba78dc06100ba438481b8ff9205242ec2928f1aa1c3017c02e846d212640b487090c2a28b1c1c878d1db064d00060698275059e1e2440187590002019a870c52d1e3709d447048d991b239160308f251fd611b47f848d9836e166402d8f1b20ae170c0a688d91c8a3d142918983123316d47a348d980be017446c846d205a41dc29688e091b30f8405e80ad00c240dc138830d11c2236447283990a82246282bc06120ae437423690e89e37118c03090e106de3c6c76e846908da4432870c70f0e6d11e623684789e8b016c7bb4f2b8a5a260a722c59900c2017402d8f451ee239147978525130511e62379120836f43c48a2846d1e5611e40db90e121d146261b78ed4a28b3cac23c81b700c2438486e512784e22242878c1b708f23cac82b90e1829a172a82bc05b1ec540ae1c8818e9fdb0ac48ff4f9d859e08a415881d5011611043b392bf04b13c6e030805b1aaa352c2328d489d8b4a84767436f8042004c37586e908690cae1b7832a8e1f02fc02f805b00423b5c002c005074d06de79581b70e1d396e0c38319070d26b672d860c900f163476241b79e5606dc20790e0836f000c23c8f2b08c6018402f805d00a2008400988070b8226b406881550aa6436421a86e90e6e06dc86e901b209241fc03b80ed006e08a42268759249e19bc21d87a69e33034402f805d204e42240e88632935b055482e480782aa43aa319c84f089911e63198479100e3c644d648079e56201c78d805b1ec6201c0aa8f2a9e3707ec23180611e3605547ce902a9e37118c010801321c2145c3268434900f11e43198f1b08da201a78dc0bf0176016c82b85ad1ef93c66221898288f318cc0fd89b100c211e44b7854b1e32444a23ccfed1e563c6c23c90e180c205548064fed9e563c6c030805b02aa3d8278dc479017e02ec030905722323c6c25b44798c6607ec4d8846308f225bc2a585631fd9201e02f907711c911e631981fb1362103c21689a90c8a415c23c88070e921f1c43f870521b71adc19350578c6607ec82b89b0a1af21e4841c7c71d9d415e2a28982a06f018402f908c9fbb444c23b91169e573cac0308fea9e573c943198f2b00be3f5c13888e49e57118c7928469206e11b402d82870c6602b402f805d0042004c7f98fc11fae3fa47f885c11faa03440e88553086a1cdc2f48037045209c4226875b0ebe1cc439c824d0406081415381990796027c1cd8f87033a0ab47e5837f1fb93c9602d8f2891d31d4c382463380b616c43198f2511d23caa792c5b11e4940be2338f6c9e4b18cc0fd805b0e1e3c947bb470f80b605547b146338c661c3c0aa902e8e1f1c3c31b905708da420c385888111061dcc3c18ea58b7a16e42c9805f20ee034402f805d205a424c0e880370452019c1168759079648ec86b83cf05b63a9286bc05f2126017481682cf0f4a236e12c832911b5420e82b846d03f6017c478907784e2424a833c60b2125415e0fd8f251ff13fb605f80bb00c216b488c470f8c6640bc3878fed02aa11dc7fcc06122253fb60fd8f2500c2055488d470f88da40bc319815508de02fc38791268c67415c319846f11d23fe2319c0bf017601842d68fec8c5f18cc369862ea0af01847f5902f08da017c7eb805d1f8218dc0fd827120ae3f8444c88f10e161a944408ff70ee6133c16e87c30b79415e02f8fd704e200dc7f8805d1f8207ec82b83cb11e21c2c44087730b7a16e40e885930459415e02f8fd7059e034c114827100ba3f0405d815b1faa07443d2844d1d4a0ca43ac8fe72476200412c860b1fed40de01080130dd61ba421a8daaa05f3f8c817814f21d207ec792502f80ba016c0b3846303f6158c28b900ea05740ac23a846921c540ae86b846f21b5403e030900da1ba3f6623490d8836f007400981b702393e7628b85629f23043427f85629ee715fc25f477b834a1dea7b3cf67206e06847ce4f67834a066c7c84f5d9f1e1c2a79bc4b308c13cd615f830c9e4b15342a089909e4702742614f1b89e6169a78cc46303f6158a78bc39307893b7e1fc84a0938b3b7c38549bf937e3c9478b819d1e4526fe4df8f1b03423cda4dfc1a503363c623bdc0890ef604324d9c30d0d5d263627191d692b70e5418383f084ab11343ac82550f11253632c843488970fd4225494984f641da492c05f00b63d3413d9078923f247c4ad853d1305247e29d854712b107ee47481fa923709bc1388f5c923322840fe906691db1f0417d48db8176018402e902d22260cc430591051002448a3cbc3971ba507ee0fd911f03f6264c48f891b00c2017c02e8925201a40ac236836711da236c48c840d0f2d23b602e80612056017c806891f0cbe40bc3048279081a23b2492c0611326149c88a491f80c2017402d8f7d1e6a149c7b9491d84e2238248dc05b11d23d9c0fd88e900ba018402f90f121c2407c841846d0a4e25648d286fb0dfa263448e825111c123a605f870f817616b20fdc1fb017602fc2d6871121d507ee29c85610ab226fc1b4870f06ce05540ad88e9123624940fd891f132507ee4a681fa923f1be4030805f231218c42e685df136625f44dd89c50b22) (ReplayFast.packedGroup 6 0x22143c0d108de00d4073805f00a21fd43bc8287212d1fd606880bf0176017c7d1844d0eb2493c3d785ad1f711de638880d108c611a411680350006039c0d288250fea019c3ad87791f211fd63fa8924904b034401a80e700a20a1a3fac73707c246443e1c2a710490a1e03a82868edf118c234822d006a039c02f805120c641543b78f9f00ea032c143c229050e113421d8e208edf017c82a80350006014411484b91fee41ac82c807b07f238840cb4287845209c403a80cb089a1d64927923b1c9a049c21e80a504b1094e40b85088247154c2d8846308d208b4001815b04a6048c3e1828720c61cdc8c98faf034a3c62143c46308d208b42378003015a017c0108013086a1fd484b9071050e06640d28fbb0972027c88e82bb107a01ec263876f215d0a1e0e880d1006a20f414347f5817a02b439b864d061a0e643fa810b116a110c46147f592d6110c4ba47f391ba042c45047c3806a02b402f80210026416485c907901a2074421a85e904e2113411482870eb606640d287311f521fd41264123845a000c02f8363024622341389078845b0dbc7684123879600d400188d111ba2384091810b114208b41cb8e2d0e6d094e2d8803502b6039c02f805101a61fcc03387c30eb21d7c1e583630e72234444c88e1024610ec21f82050cde1e2412990548fe70bd413a89248f87056c069803500ce1d6491d924f01ce118c02f87f306de1f0a3f9c4692112418c16787f28f87039c069803500ce1d64927875b252e48ec2d8800300be1f0c82a81d1050e40340cd8fa30e6e40ac81f47c381a60b3c47788430f860ca44484843a0c21fce3d38229088609623e1c0bd01760f1a2dec4fd0dc90f8e0008089027a0414231805f00ba016c3e1846d08d246241f1909302c23e4c10b85bd2186034c0cb8275059e1d6491d88910452236a2dec003017a02ec02f801d1fee1cdc7248fb70722063c83b905103422282298c1a503363e521f1c0010f8604f42378469006a11b40738089020a118c05d80ad00be017402d8021002614c41f1852d0f5e1e044c881610ef20da41128199021a247427f909b129a422a1f1c13d0a621fcc23187c308da11a48c4800100060224082805d00b607ec0b081f90b7a210c3c1873703f202ec05683e312a208941cc891325da23c23f9c9b11e5607ea298c13d0f8611b402f909308de1fcc29685310e0a220444187730f0609c475288e48fe700043e1813d08de00d423680e7020a017402d89830e16058444081f90ee616f42df87af0b22164c42987808f873d1409e85271325022602d80891ec50efe01d807501ce074480680cd0ece1d8c92d86730f12094c09240898112034c85a808901a2032c02d80a3015a004c7548fad20ba1cdc15f88048113017c044844d20fd02263ac924f0eb604f4000805d201e38ac82b901b01ce1f0c04485c10f5e43aa044c00108c60dbc94b80350176007425c8fad011206640d0915d077e41223e1c001027a017480d80e700be41fc3ac803521ce01ec1fc8e4c8f5f077c2968126877f3e0c0c7413d80c243741df8ff9000201843e190bb08c61fcc1b783bf00023fe401a806100b60e8405680210026034c8ca80e71af240dc13a82cf032e1d6c3b087790e621d2c114813d086a17a412682a70f5e027a09ec0ad002613fc0868199027935e6069803500c240dc0cb875b252e06dc7d840878562021a3f9c3bf1ff201840ad87f28f87018476e87c2914b442c23a91168fe7444c239910a8f871f0c1f3806100b60e8408280bf017a02ec05680210fe61cdc3528e49097e0e6415c822502b640dc13888a10216237477f851b1da61b7c2ce47f380c2056c7ee47c380c2016c1d08edd1fed0efe1df87c2827b04f404f47c380c241921dfc3bf00c2016c1d08edd0e6d1dbe16a87c28a67138c37885330ede35e21dfc8a51ff200040688035017a02ec030805f00ba4234814904f03a2066c138822d11421fcc1e5839306520cc41df90fc914b018481588a51f610de605e80bb06f20efa715c001020a017402d815e914b00040d28ff90176018400e8e2b031e0e441bf88a5055a42b2715c05f00c2423405e80ad003e0e4c1cc8397053a42b4715830d217538ae0d280d1006a38aa8cac06100ba40a2815c0bb015a007400981b92056027a412c82514d1464e05e80ad1e69464605e80ad111a0c32806c1a52019438601d900d819a02227f7c1a510c91dee066877a84ab461c36f84a48003000402d8f63000209527cec05b1e8d3c96030805b1ede40bc7bd425584aa3c924c0c05d00b63cc246cc599017e02ec02e805b00420074393828b1dae47a429685a91301114600e80130aa60472000c00108a1213e19887a4850f213c03341b78562022a003c87f0e1500060008061201a2364000846902aa3fa2000c00711b2055422881b700ba00042968fc08003016c14381b708a21334003846306de017c02e8f2508de3fd47e08fd703be3e747c384b91fde3fdc7f0807b00a200027fbc0bd015a2234439830c9f3b016c143846306de00cc0658f9d1fc2223402f8fd7017a02b4028830d0d4a0a9c7fb82dd03a93e76065803300be3f5c02882751f393c6e0ad81ca88a301842288fea9c8b08a412b4451800e09560aa88d8801b1d4c385400780b623640db805f00ba014472284cd1fc63d8c80d907f03be)))) (q (q (ReplayFast.packedGroup 6 0x740634e178e4e0a0c041849b031a0a4c01789771c123b344b84e098e3e2e4e3448b928ce30af43938ecd057a0aec70486709beb142c6eac6c3064d19c608e86709a5f1c8c6974db790f61e5269fc10b1b6e25625c9c5d11b3d25861898b9292bb042c1898d3f035919c639380830ce21cda4acc10b1ba9247e4e4870a909f37847278e2d1d863a344278d508ce3390c37386af0d560bb43518655123e19c40c781e31bea158c77b46718dce062c11286711bea3bda48fc3ed03c6031c000896112ba25644b1891f0e3e1a24705c6f117e13826014818d054a37ee17686aa9beb37d488785b520c537e61b58eac9beb14147f985b51fa935e62a18bf086f307f41bc4c4f81761cda4d8c72922a9268e0f981348f9f1c8c3e741978c72065a043c0d5010d0026066800893270344101417385b605ca2ffc6e10bfd218e07088628f631bc43d8482580fa20920dbc03d036d260e237902e93031a2478848e585ca38fa46cc0ed1c391efe01d89a28f730b5c3df47b781aa1ee2019c0330f6d1dee0f7877a900300ec80647ad83ea20023d0c5911be9185e06b87ac82430154090428d81be0a321d5c0cb0f4105b603b87250e4e01ec70591811c1201e46fd932b1bf205b470b86d90da223921d0c7270e5206540158725244e030c76981ed001502ee05d805b00c20e8439380bf11b216bc1d543bf8c2e0efa4bac045225d114e0f784528b130ba42c44951914e0924460494d921a09244d54949830e15ca492c187123b16143719178922701dc03c8cf891e3137417680c691cb182c31a89c091bb467c19348db8e321dd40d548d18a9e170a461c1870fe9228618c8358913b0914467489985c609aa2ffc387071a0e442ff489184d60bc4627480581b22012431c3e70449214e370863090871b8c1ae481389ba204a3d8c53f09c614da298c5311cca40ea23cc4790f6120f67bd847988f23f72412c05b01ae218a12bc22905b6095a3fac4f30b091f0e0f78dee8f4f178c017479b87920f1c1c791788bfb18648b24581845e17f2080c1010b02479a3c5c27112911dee26a857f0b551de62f284b108c11c3e387823f048a27e2387c9cd0492277a21dc03501a6019a1f1c1f1078d0f8614b82c0877f1b4c36586d90dbe08cc116c2e304cd07ee026809e832f1bbc2e78f8f0e0d04f609e896f0a8625aa09ec5490a7e260a044c5cf0c721c1c43c884510da1cac2fb40038c1645a2000c05d027a000c000898108da40b2000c00100ba016c001828b027a118c0448469032e1cda044c05b0006017469481fb0003022402e805b000604f40008f3102b61cd402e805b0516017c01a900b04e24024068844d0eb21d6c94b822d202a3fdc8c88f89054e268a116d23b00ba017c8058229059e096421e80871f1240ac801807701d23932043c1a5010d07ee1458736832f01741b78dd682471d9c3c5824c815b010438540a78b1a1394284404190f216342728252801300ec7f74003827a000404483e300060104056800880a31d4438540098246118c1b7815b00b6008400981fb086a154c05380091eea3d1c790805101aa08b2028c0e700b608b40e883f9098e01ec05f80bb00b6014416783e1032e14b490d8f79112e1282053c01308c6008421a84ff01ce017c02d803b014e1dec79f40a780b6014405341fb82b6017c02d805103f63d34053c0a71e8d0de671485be814f00ec03a80e703a20334053900c83f7048c231836f02b6016c7a38f2103f608b67fb8f5a83f7118c0e8805b1eea131c03d805f1e9a0dbc073805101aa0b3c1f0822d0e8e14b419483311ed607ec2d88203040a066c1e5873706f23cf20fdc1fb085a158a056c46307c6010401080bf1dae0dbc001808902b60004073813d00be016c02884b90e1e02b43bc8f4d1e8e07440d280cd21c2029e3b3929724b6065c09380a708760efa3bcc00300b63c82056c88d017a02b402d807900ea3c7439b876f85720c32387c0410972000c02d870f00ea3c82387c3e3000602240ad805b1e8e010425c800300b63c840e880030002039c09e805f00b601440d280cd21c24a5c0cb8f4d059e3d6a338c6eb0ac50f860e880d510050a1e3738562824702f405d92cb00150106001805b07c2010403a80771e4240ac79e4041827a000c004805b02463d6c16783e30112056c7ce80d503a200040738051032e016c0288f6d07ea010414343e1827a000c004805b02463d6c16783e30112056c7ce80d503a2000407380511eda0fd4020867107c2016c03c8077113a3d5479e8363164a0fb2338c009059e035405e80bb00b60f2c1e68f6b0ce2454c1e2467180b63db402083f503a20024073805107c3065c143c2290ce1065e3c08197265d08b63cf879b24b61e240cbc43f024d048e00183e30112056c0008f9d1e4a1c44091870f00b61cd41f0919323221f0c790412380b6000c3878d510e6d002602f805b1e99000e09e8469000200d400183e30112056c231822d02461dbc06882870012065c0338ff71249065e234805f2112039c05f80bb0eb2493c3c287af0f4e425421d843f0972169c848856509410026068846308d208b40018051001211340cb8ff72171065e028800908c611a411680350006039c3ac924f0f4e10ec25c8ff7218201ec726400983a20344073819704ea0b3c3ac92b9249e48ec3d38443087e) (q (ReplayFast.packedGroup 6 0xa0c24d88ab20ae382465c88ab20ae126c1418e0919ee29fc24d82831c12414460b5057998233f41418a870936307c828c171165e46cc67c504f8d4e40fe26b82ed205d22ae81f80c505c222aa81fd0370cb61ba41528019005a3b4c05984d700e21aac15c903b80ca1cda81bd037054a0314769840b07fa461a6a2c659206e0a941708d44a06f08dc2fd502f854a00b47694efb884a3bea815c35b03d707ac07c8190a01f15245f8500d8e1237d643c87c7102e37d2801cebb0a153ebe2878f91881e147a7aad12d23621e82795c8790e0d3c6638a86c910f2467486d87069c0f07f40d74dc19b82143a6bdc889235e44b467343b5962a091468b438380660ed41c14c679e3232c24bbc5430a9a319a41ecd0d1a3e33f454385490e1613940858e7a8fdf042c6bd43b589ae12a406183b507221ca4141849b10461aac17a82bb0986103c41e85c30b8e1cdc353853903f21b3c3748637090e10d400b819122e20e7470383d30fda1fbc40b887b12ee382465c85110a12042c81749778b8614e44bb870b197d381e3748f250dd229d241ec7290722208c1da828309363cac7668e0688f311e441e4e0794ea3824703900e9e8b293c8068ca29e571ca41c88ecd0e520e4441188dd1c513c9662e824515953c666788d0f19b23c9453c4e3f99fe34746498ce90886166c88c4a6b94d6351c3c891af165e33f2703ccf719c213947aa48dd99fa13947a24383806623741c14d7b83fa3b3c70383d494eb382462f48dda0563b4a1c1c8ab093600cc1da8ed3004200ac00d811d07061ca41c888230592020c1488095018e23741c887290b8e1cdc783900291bb0e441648095010a0a4c148828314ea07e4783917122e60c3c46e8cc11f5e38246548ca31ca232da46ecf1911ba38fc3448d7a9e4b13947c848dd9c1223745338a7d1ca2296a46ec10b11ba06ba53ac28314ea07dc1ce83bd1c2e3c947048f2aa05f13945334a7585260a4414181f122e60dac70b8f19205e38246838a7514fd40be7048a3302163f8a1c1c0331da60e0c815c2bb2555403e6548a4f194632dc806c1fd1ca232626bdcceb14e23414272810b1af63382805c3d525de1c1a7fcc4e31f212a163448c54907346bc41c438380663b4c015819103c607ac05783810706006c08e83b507221ca435586af0e6e0b7c37386c70eba186c1b0836b02bd29ae5358a85165e46b438343b587220a441838fb11da600840158ff905920c1c7d88729010602540639177076a400e36791709ff30e040c881e307d93ec626b86aa80673ec40194ff785d63e827eec4e31af508267f7839905d63f740f68209038d3fbe00f80bd05493f76063830505913eee40483d29f633ec404184ab1f7202741cc81811f763f3e15282e105913eee00f8d5b05913ee60c38fb1a29e16127d7ce0919313e7632c85fa9eab34647c88a7e8ecf042c3d0403380663d543b385849e8b2a1c0858f448ecf1b34393873705720af43b349778b86130c20789768ecf12ac25787669f2b0b7c3554f93854a02f40174f91821635ea7c7c8e90a111d9e45584c30d561d9c176843500320a927bac4250a3d3d562c286cd0e4e355a7a2cce71a3e35ee3788d7a995b109c2614c9b8efa0c9a5c6ccad14a630ec65f8c9b23761bc42a18b8d0fdd3cae62f8d191a0e2f6c53f81fd0a923a92792cf1919813c8686b91349e3b20743be8ece9e33347c6868be1150e1524788c311021643c489a4ea59aa644d2715c4310a3d114632d8425092500ce228803292ef14e428885090216138c52f445188a212ac73248c5a33a0c9a228c72707221cdc25585c308a20dbe04a836e88a31ba414180830936256422889771c562312732c9af0b8e078c0c78029003a392615292151bf5390e0f180c69c7f1c7c70486c91b3e32a4538919d0d82042c1934e0f80aa383a715c10b1b69367e38f8d9e9c5332d41228ae49c43058c244815e915f00044574e1d821614448da81a8918b22fc70488c492ef25dc7048970811b07f40d44033806626bc50f808c9c2f33045c9c71f172632e26f7c56302c5351617686a898f3042c0fe8d9497ef08bc17482a494eb042c0fe8fce943f006400b82a50182063a4d7c0b1015e0a94014818e811b12ac393808d0dd21cdc15c88aa935303cc08e495d8a8e152429d8c7891df0dac0b148ab8d561abc17686718c9a1a8a046c4ab0ce2130c01984af0e4e10d404682b90ecd213e0f182248ecf1abc355865505bd02360418e1d0afa1cdc046884f05c20a9400f8029018e04740f18d811b6a38b40d28a54811b38742be82a705920b841528029045e04746c08db50076042c084808d0ece496c7278ec311de3782019c67109561c9c04182a7072206341c183810e6e00cc4ac836f86120b22019c6c70026017402f811d06c2130c1b784631b0236d4019810b12f900ce02f805d00b600cc4558d451a6a0cc46944671895612bc04284b9057a026c04a8671010605ac39382830e6e1ba445e895912ba2fdc65489af195925760b586e9050625744d4810b14e2287c4d7c6891a5d26a64d480c11bde36d24d4c2a5005204746da495d94ea257460849598522062c06348bd935226bc45e896f0d121c7c4ac4671857a0aec39386711c2e15f40418e1d0e6e213e35586af05da1a8c152861b0eba007c06381e3109d38761758e4303da) (ReplayFast.packedGroup 6 0x5ac2c24e1d8a7e15246684e19818a02cc4a54dd58726061c89d85849a7f0bd43574c6789ae031a4bec38f06320ec41c3494b861a3ec2205c40b07fa147a48ec549115f042c613438389560e0c1c88083115e24740c58187129638644be895992b232c24bec5910b2a020c70c8a7892b3164c52a48af915e020c1c8836f095644f42c2897d12b122be1c185950b22020c1c8836f09563ee453c85c3227a16144ac855d115d1fe60fe87f8989f1524613c6b520192e3631b86a6876b042c6cf86bf076929d62eb864d0bf529ae0fe90e092e314fc52d496f8c721c1a35dc7cd0efa1db438c86bb0a1d23766ea850e87a7123c024849687070e440198925002505be26b86a2802722c40198013129600841c887290106126c41183830b8e170c7a881f911ba14e4367838b070a05ac53a8191073a05bc01584d70aba1aac353843505ea18dc261808512de330438f8c3f07a63eec3f686890f1a06ac527496f92de1c7c4b883d31f761fb4344878d0fd6351c5978a6692e31c7c4b88b2f105e1dc43ba87171a8e1a245194971989628bc61384151c3925be5438a6b02161ad24a2c6890e2923760f181e70711236e629912d18910e0e1c183910066236c0f688dc91b70e4446d838487070e44019838311bb45e446dc6cf1ea122f62728f2a87071ca41c888230066004c4a5849b02d629d40c889a906420e141ce8383171a32c438f8c3f198622f43448f44917b1c643c191bb14a90e0e633849b0066237438f88bd05820bd41638085070645441e786890fda299c3f58b2e917b1c7c163808518be1a2438b8d3f0ee22cbc517438383fa2f0c1c183d28027004c458c6e91ea1004e0198391123a062c0b584ab0106252c70c8013116225bc72c48b18722330438f88bd128a22c4163897103fa021434488da917b0e440418e5887071e343f64013810600cc2558391123a062c4a58e1902d6399400989a9058e021445e915d189e36d41c182450fe53996041803309560e4448e818b1cb3356c1604e198722171c2e18f510d9e1b1c1c2816f00ba017c05e83c702b60d720b7cd5b02de31e617986aa92970e4418382c0917f1c7c2e886891f350e0e45f8c79129505be6ad8e19018d00ce0b783830066396482b823b04a6479c0b690509cb305bc24d8283138e38244de4e5190f21fac8964e49a5ea0c9c1888b909c2f192c31f8b049af31bac7a84d69a3b61c2a6abc6f31795351606183c699ab46b42bc4cbf99c2394467b4a75802e006c0c880c31da5287e1fe8962935f10bc6b44965872a208a4b1c559096d258627985850f9212ac4d78fef12c200a40c48e4892c313cc2c287c9143e167c25784ab0dd61c9c0418f931caa1bb411b8d9702d60a0c24d87371cca0ae44b189651c1241dc6468d070a9a258460b49659a3e324460f8cf90fba21ec38387090c8a153468149638df63e524a1c54d0a8a335240ac39f1d491f2639386eb1aad1cfe00089648d2300044b1467b8002250a2cfc5570ead15c60c6829312b200bc04a84e9885e130a273c17119f112a63788d78876b1c7c3648d9f103217347d74253805200ac1528243818a3b4a11dc0c1018640ba104c1ed078907960b58cf882df00cc2548bf707064604141849b115605bc0f28e17206e193432d863720a233046538cb117fe2ba46388cbd062644dc2ea8f2b10f21f6c42c8cf90cf615c472c41e583ca351466141e58506126c3e4909b197d05be0198383013a12a44558bf723020a0c24d83b503ca082481b864d0cb618dc828816f09ca090c1898f2b1a16323c11d8b108487304c55f8bf50477358489b416fa4ee302c6788afb19f631fc18985d5226e3cac43c84e309ce13a411d82430fb6216400888370cf61cfc0b78e590d22167a104c09d0506126c857881483cb22ac1da849b1dca082453a90371a8a196c82886d91c56139404e8d0f1926151c83581f903ca02c403883a902b6028a0f2c6d903ca0bd428f83d5081e094c3f64a7589360a0c45583b51c121f2468c42098412126c53a47c9813a0e6404187c894eb0a0c6328d4514e93b9624d828319fe351440a43b5a07e2fdc04e83992302126c1da8cfd09ca34342a48d6120b21c2c37786370c5e346a1dac3b51a8a347a3e4c823209e197c772828f0f913b961528019005a10d47914e599dca182c72c4209813a0e6404183071f62082410a83eca1cf041419350ad873a0cda835c4e5013a0e644af81c7020a05ac28591b1165d02fe2128f228043008405f4b9385ea0f52254c03307060a0c82b84a920d62e4c85650e1a6521c2286dc543193141662729058a1af14fc6684b9389362e4c04e849b215f139470490af1156341a857c5491ac21c243788ce0a15b0e643948823093641da84dce09196d2e1e3448b86a0ef382468c506ba0ae0a0c24d88159c1233da254c033070633f4660906b20ae02741cc849b09ca41dc54084a91e46170c353840f0a72121c2848435102a013c8d781c9212f05ac597507789ca41dc845c09d1a2e34342a48d610e1641e63238b14a0ef0e6439488231a3d41c610380c6a0d7135c76983fd1e45418e10981c6a0b31c2443c88170fd6142c597810502d6072282bc3990e523b3205fc0bf1da54146374914c9ac321e440b8d609157085c2e3438380660e0c4554f2b8e3e1754377886d1e553a1e3918e869157))) (q (ReplayFast.packedGroup 6 0x32c438b8771225a327a676c6891c663b02666c0131971313e17a902e951f13ac64e498191624542425c41513023bb44254a6589c633324d8c249048a2a3a41ec59510790ed67288704804345b476040138042004c1da86e71361004e1da8021002622ac543401380420ed40098b430dd226c68df8a868e87177428f401387060084532874307060084532801319fa26c468f4a658b1a164467649b189ca422a084c547082a1422010c021076a0e0c08491550dce46fc387483d8b1a1644532410980421b9c7a840218706008437488b1189d00861c18109076a20f42e38021018a02cc4d88fb09adb27fc1248a7c93631c3c10e830c804300840418ed31502006c06c88051362450c04f86cf22f23fdc1c3483d82120ed41c180330b1a22ac537410987060424374883d189f3e0c8a848718dde2fc241ec109076a0e0c41e87430b1a415c532483d8b221d0a3c7c4e51cdd1d0e82b80128e770c444368d6c8d2b191c57d41098e860ed41c1849b107a0424268cd1902eb09245c2410989ca1afc38f836d10e21a2445f8e09209e1b2444482d9021221ec8d78575165e13440ed81750f1e1cec4b7869490e31c7c53f8b7d1a0e0e4c345854911122fc48d786b30de62cbc6cf8bdb02d60a0c438483d99ee09245b74743870600cc35fc58d0b2233c2019c391002600cc98643df8a7e33621dac38303320ed435f874308163b4c26b8f4522a20f7c35386370b2a066441e4743876a2d0c35fc5950332004a1dac10b0b2a06641c180131b1e0f7c1da86bf08163b4c26b86a71e8a196c38f8cff170a343c64984e50d16151c6bb46bf82161c7c2ca849b189e1a2c364888910321d0c739868f117e19d468c86bf0baa142c7cd8d129ce71a9c31b9169047e2c2a627c49b22e62df21dac19907be126c739840b1da6135c53a86a70c6e196c085871f0b2a313c34586c9076a467443d82831d9e380c5ef8f151761313e6278b7687bf0e3c0418fc51f06171c06280c31f621b3c1ef91a1070a0644014829e9ce7126c085871f0b2a39cc34586c9111246748d78ecf04922f6c67b909712f939ce38f8b7d16de2ddc3448e729b1f16540cc8013070645446c785950332004c08583830e52462468c8f550dce38648a951898b2a126c8b9c8bf0d1e2e348b4c71f0d121b243c9898104922d448de8b849eab126c67b8d071eaa33826c7c3830b2a042c0cc8013209e45446c7504f8e3e413a59ec68b16793f16769801b15023f1404f51539da62a0439b91530b8d457686b816ea2ab102c32c8ed309ae1a9a8a9c01b10093c562a58f14a2a3102c70c8ed2a28308fc570512f8cbe158438d4ebf9d7e144288ec2451535436e221863f0a8a436a887c591141d436e86d8708a1e31d0443b50db90fe1d34306464986221bdc34243838c920e0c84dcb5d1f7308fc574480990120f52783c39d23b12fbe69f83d49727436c65449258d1e3ee2338cb5d049232e2324c3830c9224945c986e91f0612ac5f785c30b8e14e40fc867121363c1c51d50d7a65a1aba783ca011512298c378870911061e0c97689e697df0e0c324892520d62e4c7838bee9f2b4ccc3574f07940229e4543868b0b221c7c38b876d14f21644523865914c64614732c40f0a412fbe1c18649124a2e4c5008a7915122a1c2c8871f0d1629d47ca4925872612ac0c389250b0a1b7c37183870a3e0bac25c829f038e2fbc00f8f0697272e4c2e385c30c921ba47c184ab0ce20e0c84d81f90a72042c2ca8c271a3e39945c2509b8cb23d1443e86ae8ce302c407086af0ce21aaa5c9c3830c921ba47c1810b1726426a78ecf1d0f41426e2ca8c63168a316c38f868b0e2e1db483bc7a118912e4e1c190770c9241ac24d8b92a0b3138c801d0031d9d2e4e0858595172634345bb871f0d161c643be8ecf17ae0c6482c4b93a1362e4c857c5470a7631ea5c9c1fd0216399468f865903fa042c5c98ce69ccb165438f868b0e321c5c3ba876d03523994285509b970a2d9c32c81fd02162e4e3d0881d0d5e1e0c5c94df186ce37c283bc10b0c9241ac2ca891d184e31ce29f854b18e541ae212865b0a41418e1248b74a0a309245004fef8dfa3fba324c64907061c3c6eac7291ba93b962c88a7897df024c8314649870619245a1c9b7160f0924563c245153126de5bc823f160d192638f83830b2a414432489b70d121b248ce82491523042c7678b28936f192438f810b0b2a2df434586c9233a3b3c5ed46498e3e165424d89b70d12382445f86c905061a3c3c98e03152209245a191bd151e2ce4324898095231c7c2ca86890d9220648ce88bf0d1e0c640859059170a46f419382450d862a4420a850e936f1c7c085859509561ca4041906b1dca1a2c38c8775158e0e3c4be83b1104605ac0c589b70352466c5f74ac7847e2b1a835c31909362df482cc71f0b2a1a2c38c87750d92467408583270d82367c14182ad0552351c8a8816b073a0e32828c71f021616546c7904f8d121b248ce887b10320c9c36186b70a1e17cc3834d8f821616546c790378216165448e90d7184d40be0fc83d4a01f1b9c7c1500d8c8a26027f7c36708bd363e6c78c269f7714fc5e3496f8dde25ba7dcc2f50d593ebe32a86a69f3714e42064f95950629e4377900e924b0e4c4924f93881245027a2c6590d4d3b963948b3d16f60e3c4114e6589c2) (q (ReplayFast.packedGroup 6 0x4c6a7808d1af2004a046cb43011a06a424d8cfd1a1a31dc390858b1af532fe08b851c9687004c0d486910dd63d448a841a98026353c0d48013011a32fc3758f51168531de5c188c38d1a345a1bec7950eea467438c86bd064d06a604680130d2213cc46185850b3e06a41be8d0c98c7150c2a68c7686fb318c68f8d17150e32440fe85930c8a153438588810ee616fa0d4c69109e6167c0b5842d0b66129425b81050a72318c68f8a871a1a324468d81fd23ba164c6db81a8811b004c046837d12c715442e1437d811a004c1be8962943f13ac2ba49638dd6258c7698409143d258e7c18f511c310df6009808d0dd63d4465f8e33002613cc2c286eb011a1ca439b837d0e3e126c66a87130eca258c32986fb0dca17346c1867492c7004c046871f19aa1b243c984f3197e12ac3758f5112c6103c67a86371d8239665858d6d847e2df267acf950d4d3356009808d11861bac65f8cd51ea235dc2c9870e99ab33546834cef8dfa15648e94cd58b2629fa65fc4f3085a258a046c0131a9e0232121c6ff0bc61b92046c013048602346bc8174976b012c06d809e811b004c6bc808c94db29b4677858f14ed29b62c5859314d9023600986910486023438f849b22a233d46828b7b0b161a2c44491af225a337a5b0c6eb237d2cfe04c84e8930345e41c382eb053d090e00986910485236e1888eda8d231bac7c142438486004c34886eb237e236a4aac6f1199d236e0098d7920a122fe2c589da8487004c6a780130d22023445f88db147635e462f849b085a29d412184c318a63184377895491b7004c6bc808d0d22260445f88db00252ce62a68c7491b71c7c24d88db1a0e33dc5be868b111246bc8968ce091b7126c2168a750486236c261895514fb1bbc3788ce492ab0e4c4aa84e10dbe1b8c8c391790c6e05ac66a87069303004c3758f5122a229fa45fc0131af222fc4c08c5b0b16314a4c0c67b0b1626042168cf69303162c4c08cf70487102c1218bb49303162c46d4961822e129246dc39319ee2dbc53a84c319f61bbc4aa86df0dc6461c1c28637073a236c57d4955872612dc2528539020a06d4384917910f20c3c4aa48db85ee1d4245fd15114ce162c53846918026353c0098691011a1bac7a889610e3e1a2438b8771093635dc46d849b117e1a3c344871f0e321e0c0fe92d707a925862c7894d8b2633c2485ce3709851a460468690918b07f4805469180261bac7a88690914711c4235910a8f931b841c246918026353c348849b22a2317c68381fd197d1a462c7898119ed023600986eb1f0602322b8c64713cd0de689f870485570414767408d802613cc2c2859f095612bc1bc82ab010602343488570811b1f244618c65151210b427984a5121604142c2816b0e3e343c04687750e321a2c5c247c98dd63d4446187c90b262a223e4c42d09e612944858d0e86f30aac00983791af210b427984a51216230c33d8593140208fc4f3467b96ee08fc581437985561c7c1bc867a8ae3062c1c885711cb119ee00984f3085a129408284b70a722fc436486b711890de61558013085a16cc27984a5020a12dc29c88c30b0a167c0b5868b0f9219ec4f68b39167e477443c878d06f206b233dc01309e6230c2c2859f0956062c041839112c219ec72c47c98d16004c27988c30b0a167c155842d0b66129408284b70a7205ac3e4890b11462802485c5c70376130a451c68b16a22ddc5bf808d1b6e47722d9c5d70c9a461a1bcc08509850aae00982ab06f2230c544437980261f2415583790b66164c6a790628b6f0f6c31745b3918629f42c98d4f1a090de600988c30f920aac2d98d6d18ca13cc2c28d4f02d6418c344871f0e2e1da404681050a3614e41bc45b39a320aae3e482ab0e5e004c461894d12a213cc2cf836d09362d844518879121639cc29c85b70b6636e4837814d21d539ce3858645148d228e2e884f3108a1f1c42c8b870cea08f4124824b05b2228c4f792f90c8a1ed4760840f082212943398105062a0c9a6cfc5d521b52d864618a7e929b0aac2c9801309e61f242cf872f06da126c6cf890b929a170c3e482ab002613cc24d836d0e5e167c124890b169615145b0494d8a72154c485c94d04921744279890b169619143858879108a1f1c42c85f7170e19d411e824b081e104416c84a525f204143da8327062a19ca6cfc013055639cc2e18d9f05553bb62a28cd09ce7154c6cf4e51847e2bf26cfc5931a0d0aae3e480130556004c461870e855713cc2cf82ab136326c462f4b3d8d122cf2155c4f30b0a05ac38f849b1c661b2438b887b0f261da41558d9f0a7212dc6dc840f020a3b0404681a90c8a09240fc85c91695367e38582490c8a2d42155cd4f09e616140b58d9f020a146c29c82aa9b3f1c7c38b87690d9246740d6808d064e2dc436082ad1b3d0aae38f87150fda1c5c3b48bf116fa341c35981fd1786367c15583d49c671a24704c68b16f935de1248b768f931f240094033820a36e2009c013006633021c1c24916b900ce1c1803319431ba47c14bb58e860a7a5a9cbb50b162eda526cb530b162d52525ca4b0b16163c5264a4b9942164c52547518ea21c1a1c1c383130200ca666c63f18e100ce66683830026171c65386710066163c10b8a54999b004c1c18d771999363e18c838c9aef329c24d8d770b1632c26bbc6890e3e) (ReplayFast.packedGroup 6 0xaa48544001813a000406d830d05ce1a9c4ba809d009a000406d84b9061a0b8c00282e110ae031406080bd083e10b403e86e90c6e17e439b81b9038220145c185c720be3f94017917b0ace22f282fcb6704723f940174b83897216b42b9804d12ea01f4914802f04720c6c45e400180021aba59bd097170922f659b8b8517062d745b78b7f16520c5c45e501d8b061a6c14e4dfb969615245a34001897200025bac1b90e6d2d9e18d921696b73e3c39b400180021aaa1d7cb5d243e138c5b34355969e2dd42a38b5a800302740008dfb243217e4026897500fa1ba46cb841f06aa3e3c39b81b9100a171c26e86a301820bc47f2802f04720c6c1b583ae9fcb47dc2d743af9eae2a6a1aac04d12ea06641d780c5018613741e2800b0e6e06e40e088050ae648ac014856312ba13f4916826b04660ca41aa834b203a3f9483a8f6520be039c984522d8ac608e418d836b02d148ae000804d12ea01f401792298ac605a4910836a875f0134000897500fa1a8c17882f300161cdc0e088050683158c0b0816906d60d041d79221826205826fdd219013a37ec150521f966e2e145c18b7f06263caa90cc5f90c6e0274026807d0dd21c946c585830d321a6c14e801f1b2e024c39b80c703822014016802912ea41442e385cb0b32168c29c84fd1caa1bb4902cb8516ba2d445b38b7f0e0a138c8d491d6a0a3158c4ae905121d13d5e9028f56a42f0c74017521385e2099a7c7c7d7001538fe4ae8e3f0e123e3c43c88170a22329c2cd8c9ea42342041388f64a41741440b4520797ea44c45d84f8f9a1a32c46858cf11a1e3e3c45e520584f609bc7a45201a26600bc089851aa3f747ec56751ff8396072410391e69c7f38fc687505186d604cc0b04c59840e07da616c09d097d14362868bbe985330a46168c3d0a8e3162614d0510a961524614404198ca31846178c3f18a601048ee51fd902e461283ad0cf216e0f3482f4f57a0ea09c47ab51fb956244c455f51f789f6159a8fac70b10f21f1c40b92f517ea301c8c28bfe81eb03d407b86e4a0e315842c34f1b9e36146a109c21320e147ce1898311171d342658082511a1147b604881c6a3b713ec2c251d994fa1c1a437c10503850ece1d9886ea3a71c948bb43058732024418282c4a393004c29c897702e92a0654084bea35b32442a28ce6a32f308c2a28c30a0c710540104903987e4bb457440018002240a5b0c28316c1382e0c385669c13052c2484b61893619e2583c0b1015e0f1a009cb61002519d62e8867495d7413c38249818a120e0e2718aea802746b45838383049226045b786890e3e13942c680129bab1bfc3164c818e3e3302620c4e509c63102547c55d093126060ba8393030e2a3c00f8980950313545404a8f8726061c6ea838722f2465c2d085a31c4d25261dd83bd1291195e32b858692930e4c8318175030e26048cb801f018e12ac2d0894892ef085c2e54889842e0782338c4e5151d05d65b0911d02ea353c3388ca90b1a25dc6754671a23a05d46a788890ce2470c6828cd10a8a45cc64048898ce244746a781752386341470e8ca88ce344746a781751a061c7c5b8868b238634147058cd082eb353c88e8d17223a353c0ba858b0ce2222467b46718b2219c20bac1750e3e44746a78e09095233823d3c58d179917862f087a6a37b108c25d473b8de61cea6dbc40f1b6d46ee3238b02a36310742524b958b222b724bbd1b112ed222627989768f1f150c5ca401391121e3c8d780128ce3353c3384013881e004c25d8599093615d28dac647153505d60ba91c31a9e34628d8c6cd237d05d68e1817497031a343448b80a35b1b3c8df40078e8a001a39dc3110d0a3bbc43b85f30e09132e379873a8943132c25051a9903e21da8d2c6fb0ca6117a287cebb0a1d468637c83110d25467e35f8cb0a33302640e5511d849244728cac5910b16329a78ac65f1e29464e1b48e7ea323045c2ac851a9b0f174433b40218e3e00824bbc1870726159c6c384ab12ee16b274ac7210e3e2db2679c7210e3e33ca389c7130ba23a528c4c2510c1d45ce2118e729f27135c7c98ed2a2db162c3c7516985e2455a5cac6f11729455624d840f09753c562b08f14a2a708fc57d4de3a2f2378c1c35151805200b427e4d3782b634da8a1c0b30b5944fe38f8d1e91d31bc44749184a20f0bc413250e7845619cc3da92f89a871bc46a1509796a218fc5bf4b438e3e2d0a666cccd212d3e3e36186b71f1d425e636864b15c5422e37986ef177514365ea8547175d0036006850ca0df0c443798336a0a3414461a4a4d949a08fc56e858b15bd41462a68c229af72edc2a58baa98e725d40af4977816a35ea4aecc7312ba25dc8284c8786420e12639d06f18e6321a837cc97195e1514634506380fe00944c04c87990e14f466b4013802612ea828cc9d0a8231ba827c6f30dde2f7a817c5db0a3d402e0f381c487130e1c1c4808106413fde03f808107113f1688385b520c10c8618f8321005d3e6e16d91269f2b0b8414f4f558de21bcc5e24f1586d21c6a76dc5430a9a31ea739c1170aae1472719c5390a39335627086c319a93866378854517e136de27084b69b07136c8ba4d7b818207d48d04d4f8dd246fa66ad0e7094931de0b5857896871c8467e478f8e421e3a1bec7ed07a906be0fe837d035d06a6025809e811b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10233dc69b05c21aaa1d7c69b0b39086e8cb853f0a963092056c0410a7225742168cbe808329d43748041237e21c400080ad098610b44558599043618dc6c583af0cf60c4c43e421b84361a9a43ec23f16222ba458a8af50d7f138c795467b98362fd45ba91a923b90ebe33d83ae843721f435740ad800241d4438873f0082000475e84c3097e103c25984ad043618dc0568d8a84371abc86b9097043502b6056870b10f2205c35f40ad96ba02b45b7509f888633a283ac42d0985086e10d905f8b5e171a7dec2a9079d3eae391871f183d010600084c3085a01027d3c7210e46302a71fc6970b392cde03f808122f101060208d8a9207020c82f486f83ea0e1a020ca75008119ee54d864b16a10cae1b5856321d10106195804110de000459b89030ac6431c1588fbc86831644574432b808205d431b870b10f21934000881712060d04437867b0a3e158c2ee82a30656427c1568faa8cf7103c33d823f15d238fc57a490382ea0eba195c2a905623e9a157c3350656002a020c86f0d5e000425f88710c6e1c2c441878310f2205c3e3864d000212cc7dc8393067a0abc8ef8041227e4bd408281c303f2240c5ae80a716dd0abe259849b0fd6205c3ed816b20ea130c207913f0e4633e41578714a27f302c0538bfe9f731c94766486f94ea21c47dc886f10fa1a9a7dcc86f02ea18dc1d78fb9047e2afc5818b1515ea1c8c2c8868b09512cde59b83412173192c31f8b10a16f06148ed50a98b5a15ca70ac0c51c2921be00088710bb2130c20784bf0966353c19e85fb05c2469c84b86370d4a167414e802923ce21bc8fa42e185c20b9c2ce50a385c20a72773c64d1dcd42863208ad0a12f0304911487da2b221f283acb5d165e2dba70ac0b3061921c61cb80010dd23e0c39b86d90a3e085405dc0bb038e072c03f887101e63854027800b20bf0ff4017505192960bcc954504781ce049a81dc3070591000600089750dd20e5c81d4d7b85d60a92195c72524120caa438c02d00521c9c8f3921d0186043e76b800a8003000408786e91b96147a087c10f000207043ebc4a50dbe147a0dccd7b0a9a21c2087cd4f021e06e40dfc53912ed06e6087809d000216cc374851f0a421b642ed85dd0bb21cdc0dc81c1037e1f5c2e38f65a2ce12ea3ebc2a30c6e1b8436f85b100fa06642c28599194a02642e5873f005e040c0a4813104d21f5c6c5d07517091f5e1e08975209e48143828d8b10f221dc3ed881f16ea1f5c11f8ace8faf1f5c8528f53214611a49034d8ba08e3d7c83e905b01a2073c3194d7586b205241b04b7598362ffc5fa898d180d2996177826692970bcc351410f80021cfc4a58a6500fa1ba428f86df0bba02645ba84ab005e1b7c0c285850dc216b40f9810f02052dd63938b750acd329626c845a96b70d841b5494b96b6299404e8001012612ec76980c512952ebe610839f17c52e9e06d8b8296b70004575c5d90a3d2996000902e949b12bc25d49a38d162c5245ecf5b217211a485d46718ce229946524871974e2eac2a48bae8003353c00047dd8c162c3a0bfc17f077a081c09981f68a8f2b5c57385471601000653a8000817b1bfc5b386e48003000415380bd0d5e435c993434198e232446478c890b221c7c345887119250bde647864115b102f600082a7009a25d403e86e90bf20bdc06d830d097210b420f80bd0182031417082e3000a1cdc0dc81c1100a0d042e3905f06d6057c2d791f713450d06026897500fa0d023ebc39f050a2f8217bc4b900020a9c17b86ab009a1ba45ad88050b8e13740dc85f912ea01f439f87d710ae456435187e501820bc420f905f06d63d5c3ee882195622afc1cf8ace8faf1cfc00082a7009a1ba45ad88050b9614e42e384dd0b323e3c2fc863700fa1f5c1768029005a10b404980c70b4613f472a86ed117a208443c8705198633a46498d1d09c6475245ec8170e7e103c03e8093018e168c35fc23f1fc90bde25c842d05ee0dac31b800112ea25742b188bd216e3d94141827b0d7d1f7685082a921611f5e151901d1b151afe4ae91fb162e1f7443d8aea85ef10b42fc804d00fa1ba417b805f083e2d9c35f83530fae0bbc3728209078a099c0fa80290ae613f235fc00b009a000415382f7083e01f402f8b670b12215c2fc840f0dd2158c4ae88bd06960d2437284e1149a18dc4ba91d911061e0c43c88171f72003428481050b2205845818c5b03f24bb219ed195233d0bde35f807d009a00042fc82a7083e1f5c2b1895d073a18dc20786e91aea22f439f833d068e08e4372802f09f60bda6bac9750dd235d490481e720a2362c0e08b5a8faf1f5c35542f780820bdc3859075847e2c5a17bc8791106205c3c183cf05ee3f9657480a715f51afe02680010c6e158c20f80930bf20a9c4ba807d0dd23f9435f873f16ce08e4017810f026248841b081b30daa040a35fc40f12ba1afc526ccc31a1e164489f8ce91a3e138c3458e6e8d7f1c2c43c88830fb61e0c8748975054e0a8406080c50b5a116c15180290506002c35f84fd0ae605ac5264e3f8b224612526c23f19f22afa35fc2a70542030406285ad223e0a8c72a85290dda0d34020890303f205840828e3f0d7e2932481d2ed07aa240c5818afb056645b27f2c97500fa1ba46c586990d362d6c80e81c1100a007c82880c69707456435548bda16e) (ReplayFast.packedGroup 6 0x32c7414f99810201fc18c838a9f0b06847cc4f679ece3e12429c6d710a5411e1b4845e9d97020c04085829d2f067410145178a2e10d22aac5551bd539466ec84be864700b40158322993710b43eb484d9d8233b442686b71935334e01584f9196f159c926852896b730d42c98a2a86f30de476049918c8a49aa4a6c94d14dd0e26017818d0711261625585a10a51215e040808310ad10ce219851e92d717746cb48b9862a041c19343bf9cc60efc2ce48558b261c52280d31b0755081e2568460827b050c1ad4035827a00d4754413d91721b9c36688b5027a264201ad29d0dd21b9c95088b910aa00d40708157196e394429c86e719ae25ac4c28501040e4a0c1f34035806a4a7437486e7253e14062808505196e22e437485491c3a4a5432a8cd28417034c746403590aa055c9468e5104161b9c6ae8ded1d2e00d407380d316b532de45c8cb696b701a43ac924f208e04a4765832907ba0daa1f3c6c70d9e1b9c47283e717e62d6a946c8b90dce1bac946425b845209c412d528d88c6257265bc6e70dd6257252eccb7048a2b9a51fca7f131709144f348b98a72215410b88b5251a4a7428285010a96042c4c59295147e22e494c8a5c9ca321540a08ea89aef35dc7288b7090ab4a740858855251a152c2a48a3f03c225aa42ad29d0dd21b9c42a92a18a924a7e579824519bd215608285390dd2257c2e58d7719a11d563aa8854a53b1ba43758adb048a3262146c735090a0a344ba82c499531ba43758ca9048a2b7a94dc18712f94a6632a8da0a52b1bbc1928088a52711cc7684259859e0962400d29710014a3e71685b51df9411e0ee904693171ba44c543af8d960eba010c68900414a3637386eb193a042c530528b8de6354a657ca77021632ba3fdc6e90dd61fea943c0c322c54a0e35384db092d262e0858a5a91c70b9c353420b8c6e14e437392831316238457988e3021615244ec820b15d9262e373898719d1082e93f820a930f18dc29c86e90a92191c668898b130e36863578da10b954a0e37386eb25063272942c10b13b94a0e37486eb1932191c56d527f843e172a4b5c6eb14b2042c64b48b58dd625ac08588b49dc7149c2928ee2a4fb1bfc1b0437786260a141bb51898dee4622354d24311321aa293dc59522d549de375914c8af70bbc8ab4409881215ec769527581ea00ba6b4c10525ea14e46b447c38ace1f0c294527385260e2a938c42d096d0b9e26e82e690df07bc437520584a24812797c05300aa0164797526f80a6034c166866ca4db1bac6e94b3196620914546410f821e0ff4005526ba01a152c1bc5269809e12da8d1d18309c6468a71fc5df1c7d45f615880cf22f9499e34b898ea4cb1cd40e25263834a066c7c551cda196182483e42a585da0a927e9c6f704a2477a7e3d131073e47327e1c5950e293e167e38f849f033f0c7c04fcd803601c27e3cfd3033a3f1a7e1cfc3033a3f32930c245047e2c8a92ec03700d10d2e1358267069608ca92cc0ed024d495e1cb81c6a4ab15940c8525383a640025d4c6f30de22ea2928c1f924950dd618b8374a49b07bc0c7524b8aa6172a7c6c07900ee3e327e2cfc52209344650789dd04a229ca680c5d70c9e17ea174c22f05d20992659cd0119661524688524989a6100c09b4d0d9982154c686433b80aa015c19d52478966159a922ccb90aa6341a921c2f104d549062d085c2a47f042c2ca8c2691db034c476806a9b7b166c6de47538ea6246291ec58b0be238ba919c727104548c63928822a45f177c316522d9f621a6423051dd841a0ee41f751b38b1e1c523b2c76523b9366e1ca8d9a8aef46cc2bb522b8c16181c871487583c6063a3f1c8750fc61ee2914c1e7245d488e1198268846f0a8414e823708c128764008a1d0241487e2ec859ca42f485c3f6521da5ea3aec3d0521981a601aa6a6c5df1a7504f629c8d4d027934de0c383931a6d000e26782290005485e3ed9206a413042c767520786260dd2902c317066d47ee23491109b5b10a46d6405d80be017437086d306b947de39183130d0947d63e38723062633543424f499e92182c7b04e7b9cf61c128efc317073e0cda8eeca4b05060b028edc3070d5d1146030805b08a1475637f850d0dc20d82693c3911a4d45fe3149212810f00ec0434d87813a130233ac6890ce9292e3448d86907b20f4525503f8cfa40fa760c6891d8120960fa882487c30e441f041b7819e06da3dfc0cd0f7d3bce37e83671de51d1e02a87468fab073c8bf463381a218ca001c60b0faa000a1bec1d1208d0ade8ea82b58e560ad415b837ca3ab1c543f682b107a946a608592f4a33f154c28d4d539aa61c1a63cc2e518f10b9e1738e38a32f07f42c985baa32b16742c486348417170c2e5820b22c5461603e8083098145b603f80830acd44fe1a386e4a18f04c41ae50578d3e1ab2210c5db0842461a7e7cce9192614f46614d8b8dc21b4c1ad46278c4e1b9265fc1f50789143637f8630837306e42864c2589e613dc8f34bf78bba17ea5d7cbf70c5a2dd634b869f054922ae2b1816690fb078c8f34041975e3192000c041000222ac1cc86e9059221f41848fb9086201c443880290e6e1c9c05d80a3029a47fa455d0570081060e0178183071121f616382c90a3e0c042ee85d9054921c67e782c6837f079c6f140ad869a1b92020c0ad037e)) (q (ReplayFast.packedGroup 6 0x9c46e48e470a4e394a0d9c6cf0e6a36ec6ce8d8d0366364443a8191070a49041a183e71b3201841388daf0a4e23820d9c22b0652199c3c08787252248343dc83aa81433aa437383070282056c0a6836b065204bc15d8309054e02846dd8d9d1b1a122411581e3033206cc6c8866711b21e1c1b8920d0757369c1a188951b31078e431884f039a079c6c8812b1b4e05ce3c092910f71028675486e7060e05040ad836b065204bc15d8309054e261c73a8de50456039c05081250f024a4404e8863109e079c70887b91d8d04be0978735058e007437486e7054e118c5d786a50cc2180c6c08f0502e6393c02f861f045e0ba476e832908d211b47688ef7097e240c0278db51d520d240ad8de1143a38b20b9c27122de0eac3d5412f9b020a9c74141298096047207cc04f0239039639a83091ab6485403e82c6803b0074754814d02e6078c37586e9025e005c0158435003a1b9c1838ea902aa05342e5846306d60ca4078817301ca03e492e84890eb2493c094412f82e60c1c3738ea906d60ca400e814d01e603c40f180f9025e38146eb86670c3a1d7c949925c83c70344716412f860e1b9c754836b065200740aa814d01e205cc07280f908e649743ac924f0b961224094c1291bc103e6754801d02aa3bda00ec173006e007436786cd025e040c18386e702e6018c0f1815f06d60ca40f781cd192e03943758ca90b8e158c23180691cba378200ecc97160a05cc37480290dce1bac180801d0262050c0a480f904ca387c9328dff1a42368c720819b039e09c44ef89d713b218cc4f289cf09c61be42c88bf10bda1cea00ec173006e039464b8301003a008c6ad8ca90056005c01483091bc211343ac924f0896132476e87af1dfa4a5c26a86551dd6099c03d83f91c9a393a264c4db09021a9a225c4c500a61ba437386eb086a3b447308f010d4a1984782860308963b7426984d90c3e3bac77e8e4f03be0b74264444d82e600ac00b86e90dce1bac92e844d08c62ebc72784350cc2187c66dced108d23b72654c0d11c5a056c7544c97960a3bda050c329014a02840ee91271d8e0d0c7294b098dce37e2582c3010a72007401184830b96170c71c84d91d5205046da8aff806a3b742938de094bb368c4c3c489006905ce00b83091aa201c40b9848d1d5205440ab81e111cb3bdc241c48309131ba43738489195214fc68282451601122637486e70dd614ec2a18a5c890700d46da40038dd23a8475c8ead1ba23a8c72083f50a4e182c001824519b505ce18480171aa201c418386e9003a008c36586c70dce1bac18086a702e61a74063812f1e022394318848908fe120c1b58ea11d5a39042f9827315c22c2429f8aee91cb1a9c0978f010d3a007401180290d8e1b3c314866515fe3684472835b02a2055c94b8ddb1dee4a3c4c385270a4637a2472c0290cca007401187e506862394756928f130e3744751852d1d61261e37386eb192e2bb44c38cd695ff04bc36386cf0d9a05740a9835b03da040a244c6c70d9e1b3493e835d03da05440814173860e0c041848d510d4e007401180290d8e1b3c13381731d6a04c41b0835d1bda1f940a8815d1e1e36fc7868525006905ce24483010052099c1838d510d8e1b3c57f8cb302e604c40ae835c82e70c1c180802904ce12241848d5115fe32cc353801d00461b1c3678b0506c20d743f281511bb618246e48e531b3205cc01a4ddb9bb63b846d78ee3006932ce373836b1d4618247204aff8d4e00ac57844898d4e00ac2448af189b604da244c3091aa2007401184891b422bc2244c01700e21ba4244815d028e054c94b8ea11d62374475185f30a5a336a578c3010052099c1848d510dce1bac5828af11dc22bfc7234b05828a3aa2578cb050dce1bac57881731b92379457fc27315c62bfc2a48b0e82e71a9c00e80230a5a149c7848e5322c61f940f7822904e63b1c0b98e1095e3338c3238af0960b1ba437386eb160a32cc958c2731ca531d629f8c74a55f1b9c1b58d40a52f007401186cf0d9a458c0f981ef02052ebe1848463252e2ebc7808ed11dba11bc9508d50a557398c1634baf9d7a4a5c231873506120c043538ed10ff60b1c5d784bea52f4a5c23a8f00a52f4aac6a84eb58dce0dac75a43aba52e0eaa955c463061201c40248ed11e0211c477b92a782ba3aa23fdc04d0ff52ebe33e86cb0d8e1b3c39a806109b60fec3fd80c722ca00645d7886f011948be34b922ea53f0e2c0f683848b93083c2e4529d964209245e840ff81fe063a774cbc117fe0e7c61f477b980e2f2c1cf8c488b4f1cfc353869921ae1abc2d385871dd238e436a85cb0b4a16b40f792468edf1c8c5fa45a78abe169c8c585a48b4f1a9c34c90d70d5e1cfc2d3876f03de031c06d929d0ef612fa94ec76f03de169c3538699253a16ba3b7c6a7253e12cc2af869921ae1abc392876f1045169e00a802710ae169c21a52a581be4a860248070a53f157c2d2529d8d5e1cfc2d1916301b612cc25f476f8ace16b436a86df015e117c2c183690edd4a6600c802d08694a567bc846f22294a36271853f0a1549ee085927aa35744d48d59130a507153c2e550a9885a461205ac0b9016a020c03f90a88e8f0b5c3a3526b871e2cda315c6d70dc218aa3fcc5930ff1229631b846f1149169e05c80b51d4e15442d348098b261c8c0fe88089d07) (q (ReplayFast.packedGroup 6 0xbbc1194aff82e20dd252ec6f31ac5221e391831710d9071e26486df248d070e0e581c3072630920c3d19b08950186100858280bf43041379090803f0bcc0fa81c7003e221c7b9812c803f07d426e85ad05e607d40e38a5d072e072c00f86a50b9605541f8405d89c61bc473d401f83ea13742d7806100be007c1cb81f505e613742bf818707920d8c1f8805d0a1a252c183901c94bb0bcc0fa81c709ba0f140c385ae838f071c92b8f16910f07d417984dd0fca389c03f9257110d1b162e786f50d8928e627984b30f86129250ec68920c526b630d92429327109429047418dea207c3a089ac8ebb13543ae4923831e06540f7852891ff101c8ba48e586c639fa470c65b1a6523661cf8c2e8fbf09ec47f46b98d921ae42fb4755a40a1d548c446778cee1f7c1b948b585be252c1c2489f872a49b20c8c0f303212256203844e90732b643238c8c8b7716ec41c857490eb160c25c82c690d3152469548638bce1322427c84f1e8209c4829484f84f609bc79f42d7a3020b5c71f483b852e0e441634825913e20ea22ec5610dfa1172406c6971a991fce34d88688f7310bc25247af8d2e3eba3d5c24515f51e2616182c9072240fc25f475f898612fc3aec3fd1da51d6e10f894e8e8f020c02f82f118cd1cee1c783ea8e631b54371835a87d30c1c1f445118b2a042c49185108cd7118c00046678c8e2bb2313d1bb1a0d185e0fa85ac8be70a5c2c1452f805e179c14d84c98966160a242c02f226646c204cc099085e1302241c6e10da60d6223fc2f31c7511368a4830c88970e5c1f64409895a263a132c0b104c9100e2a18549186108ce119826687cf161476943ab8c46189a1b8d1710b020e321afc3db097d03f613a9218815b0c7407e80ac84af0cc412b42d78bbe19f4316428d81a614ba12dc1f1026908be16682a905f5078e0e982d10f1106d626d86a68367135420441739b26481a0a0c3990122072a09fd10d08d23dda00ec71f003904de6308c1b073e2f7a097cbdb18be0e7c60b412ba26a2f6a072c391253d01a661e810b1471007639087231811000e0348003003a34c4095814d02b605046928d551a5200d429385251a96356403080e4825701a400e8d4082431984353401d80061b9c183812106d6387c00e81591611007618386e702420dac0018e1f027e374400e8da300b600d429385251d463ac4072c1e901c90486001812102ae05740958e308243000c70f812102b23ab2090c01d1b46000c70f805b006a04fc0018e1f0d8e1b3c6e8835b0a4e14940f38ea31d62039626c80e4803b000c0a8814b1c3d000e18386e700060ca41b58ea8800701a46a892a703f2172c0978121000604e452e8eac800707e40978121000600743758163008e047404e86c70d9e1cd418492ab058e071c3ae822f05d21a9c1ad838116e904be0348d5103f23bdc095c1510b96120a050c4db22fe18a40168136800701a436386cf0dce0c1c15380031a6a02847298e4106d605440a283611b32372401a8a690a4e14946b58e471cae25d441284850d4d02860ae8e40800704840018139028a368c0fc8003028e172c0a289871d59000e0908003054e02840a88ea8824301a46a840a19b0236d45348de08007000c0508ea90d9e1b2c15d82390d8e1b9c183836b06c21a9c03480610576007426d80e503da04846948d391aba34b4139835e8243018403e804512ea11fc01784030975028600186cf0d960aec11c8069003a0c1c0508d5100fa016c022897502ba00bc20c848e81431b1c36586310d9e0d7475a8cb304e62aaa001c0a10d4a0aec03486c70d9e0c1c1ae92af12ea185c24689390242118c00140a185761a940348d5112720284090c045051902860fc86e90d961b1c37386350cc207840508d51091a2392050c15102aa1242034c6e7060e04bc15d8ea906d60ca403483430142034409086a51c9e449c16a82dd1cf9048605080d11d520c1c373836b00d20d141a18329025e0aec01b801d054e2ebc92e87590eb6493c91d87310242449c12d82dd04e2180c114866b049a39e430485f31cfa39ac73384db101904863758dc90242199c6cc8df7036a04a2050c0a11c5901a60508e2d1d5204ac0a48de11d5204ac0aa8db503a203440b986cf0d8e0c1c3738ea906d604ac0a48361065200dc37480e7024218743af806908c62ebc33086a50c3e3b0c7828edd099e0dc20b9c12f057639c2095c12f057639c409780630dce0c1c75480a105760dac0d981e302c21bac00e8129036a0ca4153822b0256388c6e281731be504ae09786e7060e3aa405082bb06d606cc0f18ec3045604bc03186e7060e3aa405081610dd6007409481b506d60ca4153812b1bca38440b9c1730ccd04ae6f081d3025e018c37383071d5202840b086eb003a04a40da819906d60ca416b89930f3e496c09585cb09110b5e0e9822b060e1b9c754836b06520a9c2d8848902561e0494887b91c19078e194813b069236546ce8da71b32034416b91268367028418386e71d520dac194812f0576018c0828161069206cc2e58986836738c473a8e5301a20b5489340a1860e1b9c754836b025e0aec03e801d0d8e1b3c1848301054e05340ad81410142083c10b81b303c60e2c914836117e6170c26c8aff1ded0dc603c874683c71b3c39a86eb10ea06441c2924106860f9c03087f3116a) (ReplayFast.packedGroup 6 0x1144173418388a2060a109c4510425240e2288902876711441d9508988a248025b3c45116cd0c862288320a103114490a4e2788a2389a6adc4511ab52b162288ac48fcb11443f2507388a2466a696c45122c5031e22880c6805f114401747d588a244ca33bc59b1a59165e3b6928c86730f6c31a419f8b2a16445204177850a19da076c8d50ae5003e18b8dff073e0ce43ea83d101da067c0bb800f0b2d418e1cb8822a0c3157c4bb4c77873202746c381c9093631da829d2670cc14106820809e900b170c2e58a8101b220140fd90418036459a81ec5df232940ee1cb9230969309245a44ad5809a20122f5c8870bd6029a3b7c6470c722b521c4c7210e3a1c7c3b7896918fe324481a837b8dd20e2436a837a8713114425985d90b060a6c923902523160dfc218841f071140de279918b083a10bc2975035991a40ce1228ad8a04b1144923818d1b1212cc1c08061093e1f9404784be8f930a5c3e485f29dfb14fc63d437b88a2215c2ec873715d61324218829b06f63bf2297c451248e0634297502384021b92810c5991d0508062288200831f12cc6c48573229613ec0c7501da39e16fa80bc721228d401e228807d025200bc899887d883a12da163c451013a0b1c70083010612257c0e48e43185a12b426a84ab10fa0234438487d80520a4c43e4dd584c237527fec46921113fee31b86ae9f7b437c840860b21e9396e7be8271213134d61378d34943f138c77749bb8b32287a47bc3931cb503f691d875901f91cfe1cf8fbd2261114647b8451048a26ea228c4510e7d3c1678290249fdb150c6964e1f8622387a7b9c52d202d1d4e29f87530b2a3dca7c6c6fb08b13dce29f91829e9f09ec7a74dc19e0a408a5bac21923d91b767bd91fb222d18ae37086d70dba1b8c31891690c551b0e5ba866084ab10b412a46bb8d760c9c35e86c31b813d9e32e85870da6461a7a0c0dd02b24a8428e4f3f8cb215646e34e8b873e481474589d49e730c4c43685cd0bf5373e7608dcf0ce93c6e78d81a1033a3f5278dcf8703363e7a721c07f1c85033e7d680cf2169119e233911283bb07440ee90609e2f0e441c24d578de2355a789c54f0a393c3e89984a49e13149c29290be9e0b3c14296852521fd3c16880852722113c062758c329dfb1c9c3728ee389f613e40174e058dbe3812116c22d24261ab2770c53f0a922bb276fc5cb03d2170a768c51522bd382670485ca9d7303e428f4d3b8be6135c69d4eb58e463082756c4431ecd3a962f382950b3907660ec81d703a2077481a41d99d4a073c0ec90069d4b494c7fd4ea387220a5c162410389f6040a478c08111e13a865d58bd308862f1241fc83f144d3a5e2cd8c7a8a6b166c27586011b7a14d40b581f9023e07da741c08d1abd2d2e2a5854916950996132807080b7016c02392749d0313743554e7f96ce44fa73ecaa7155e15245514e7b8d5e12fc06d81fa9cf30a5c90f4d158a4614948104b818dae1b8431641fb897e07ec25d4b7b97022dec3458d149ceb12cc4c74e6b91fe18d2733d2710dbe365a3fec54109d6166c3fe425d863a0972730c399151139762ab8dea9caf3aec4034e3b83fa05c471d4e419d9e46dc6ff4e3b873e472c6ff4e39857a147c25c85829c47058403880df2185387e379914498fb29042c78c7c836f0b440db925f2511385e3c486aa93ab1bbc32087068fcf29e42a48a548ae315c453f4787948619044ea4375a42e0f42093c6f3073e0c5c3f383270f8a1df43e387d1255a220c3f6906f06ea4bfc1e883cf059e1f5407680d5024e49e43c34e1180fa0b0a63ccc79078938360858ca696b7099c73182e305850476015801b02391e7e5ad879e8aef15dc1ba42ef8e620bbc4214a039406042c5c44d91944e042c5ff4b5ba4b6364241fcb5b147508ae115822920e5032e065883e9c0b040c2f0408b819a022a6ffc39f06e92d6e1cf8a1686bb1b841ae4a3196b616542c88a308f4b4104819903d1ffa1e9479c4a85950a315a6fcca2302162fea6fbc2df058519fe33f86e4859b0b341444df3997240dc53f40fb81f6096a6f6c111023200ba6cac1cf1b2904262c8810899a712bc6694de980f249ba05dc7290175351e2ca8d469787164c5e14de5898e3b7a28cc5570a312256365889488bb0d9c22e4ddb8e4a37320c9c3070325375e2ae927e9ba30d8c8ee4dc980ea3e320c1c3930305371637890da81131bbc04440bb8e6602ea6dfc1171e350abe39482ae9b5f0e5481d42438636090a6d3c5951239368e3228e169b33023c6564d95819a3a5a6c8c1d724b1363610683ee9ad7033c7f64d5d8afe459a421c6d5108504fe6ae813f08da11947b64d5da226442c2398f6e912b1b4c37086d91129356608d81130bc13556177826a9a9b453c8c84d4b9e261b546644d418cba10948c386d320e134e637b92049a632fdc1334d2d9d022462695c5571bcd1d0622187409a530e5c93648e5872e239228cc11908561462692c261047115462a88ef310cf44e4433851a9a43106c25b4d05873e0dd40cd8ea49967126c25d4ca98b9e18ec3064c978c86094484743e9872a0fa2633c435009a12fa0cbc197081e25bc43c91f510ed30f6137917c984b30fc0858a3a854b0b24161839105492ebe2ec8b099eea0002471c8e30d5d145e0278516880f0c8c2034b05853608e21aec35b06ba)))) (q (q (ReplayFast.packedGroup 6 0x3af40c1806d03ea047c7d7406d830620e404785571d7a18dc7d7806d04c202841a883430426123c0f3841b1bda058a036c839011e060c7d7869f0d3a155c75e863704c601b424b850d10a6178403781310222381406342639072023c0c186ff0c6e084c0f687f505ae46f2109c839011e060c7d786970d3e0f1404691bc830720e404785571d7a18dc5c6869d042604cc0c183d3091e475420d810f04c2188c0be42139072023c5c6869d0d3e155c75e8637018e01bc211849880db155c036842b0929060e22a80a124fa1b8c28c8b6683031a5467b417f8dd63af431b848f07a6106c05e417d8dd61f5405e411f8d3a0602047c17d04c6023c2cc88391d7a2e3434e811f02fe199c8e58709110247b431387730b2216e20bfc55d1dbd05f604788391d7a18dc317817d03ea05fc0c0c69f023d05fe047817d03ea18dc41c862f1d7a1ab4172811e82fb18dc41c862f011e166475e86a70d3e047c0f981e924fa0c74429843708aa2d9c036817d0cce46ec29991ec82fb15744448a8f01f2058208fc5ad1bae031a047c8392396172438488830f06023c1ce86371a7e1d6a047c17d011e177c34b8f36811f05f40bf8839023e09841318ebd0306023c0c041f7a47e29fa0c0c8391f56172425486370d5e0bd48f686270b2207da047c181011d060e2558182811f42dc063808f1b3212bc01741f7a3961c2443c88172376473c313837123062fc40fe85ef14fd0606099818082fb20e43d7883902fa1a747d7417d907212a40be883d023e098c2e48ebd03ee031c41e91cb0e1222043b98877103e21e43f58817237647b4313928d0a6a383453741f7a39617243848879102e18dc0378faf014246ec24991ed081e460a0bed2e702fe047c41c91cb0b9212a43848879102e098c75e821308ae031c09981f702fa46ec8f6833d251a188408290be8c4318dc4d944578126478425f84191da50dc687091ce82ff047c130826310723af418c817f08ae02340c1837088af18dc302417f823e098413188390c6e05fc22b86058d2e1a9a22bd1cb0b921c2443c8817011a12ec20791fb2375060e34e845709bd05fe25486ff1d7a18dc41e817f0c0a263c34b8779018e36640c14605811a30b40ba44a98c6e12a20c0c18118b1172631b866709531f642e4411f9072472c37f8637245e18bc2e4866711423eac38488791106205c3c1811f073a46ec8f6875b0c4e138c2c884a90a1217bc13e8b0a823f20e437f8ebd0c6e047c0368cad0c0a0d6208fc8390dfe18dc08f88531aea125a08fc6250e4e20e431b8ebd08aa3fec08f86cf17022d9c34f84270e6e366479a84c2823f10dc31287271072472c31b862f0b92199c3848877103e1bfc1b08d75023e04c424c862d0c4246ec8b087b10dca4ac4574462d8c6e3af431684270bc1189641c86370c5e3af45c6869f0c4a01bc03680c7026649f4656c85308aa2d9a312c8390c6e18bc2e48667171a3af47fd862510a611548b78b6701b632b2312c6ff0c6e35d477b86ff1aea125c1d484550dfe0d84312813109f945be31b86ff05ae20e422a862f171a1a7c75e80c7026649f45b386af061a109c04d84bc914320e431b862f0b92199c450839d2376473c48c88830f0645ba8fdd18323db2ba43238cb8914318dc37f83190e5220e431785c90cce472c45083611aea05143848497171a21dc40f8ef70c4a45848dd46678cce458c3238b92a2c72b6c2a18ade8eb70f3c8e746679c3a14fc2a486668b933af431b855d0eb61a9c2e49162a3bb0eec1de80c6a36b46d45be51cf959e191c62f51cb8de246ee670864715e946de130919ba32a146c25b841d1bd9465627a87d51bda10bc28e51898b5a07bc2b3517f8dbe356428d408f8ae606040474371811a0dc40c5808f818e12fc294808f1dc520e641c864b22fd38160f68e04a2ff1914585517da4d2146a8b7cd3f079d45a675e86371b41458e34f80c68c5f1a7422b862e890b045c24246778b1619da815c319076240ac4be447f843e11fa39dc3b10e753fe62ca8ff8a2c31bfc27086df0dc614341b08437023e14da8afc5950b1a299a863c54f1bcd061618e90c682070614081515b8a862bba8a7c71f1a2d31a61dc80c6833f067c6348a3ca2970ecc6434c758e4a49da634c19f0b2631a22f5c4e50bd531ae63a8c6a9dfb3bf463851478db6478a5fac28303252f96110924a8b6f0ba42db4b998216451246ccbf517322fd446c8be4931f1a848b084d3131d2fd65fa839f17610ce619c898e85473954151513f863207cc0f7837106c144e60f5836082ef0e7c0bb513386161aaa885c39523c544062c98d628cef150c33b41978b9e1bbc0cb50ff900a1cda645c6411915209e41385789c67103c0828e32a1eb1f5428d4a07940e164c5d550118162456a796d01104f63cb286fcecf21b7041462750c1881e33542654485935e1212627c95f189e380285fc399013a47fa84cc39926190c8e19188fe9cd71b7c3718e6aa01707b480550918aa625da787c6f11ac511462288f0e91e311444784e4388a2390a771c4511dc538162288e049bdb11446f64e7f88a239fa6acc4511ab1238e22888e280c311440304fa188a23e822f0c4510bc1061e22881868fe711443f9447f88a211fa242c451090902f622880bc9acf11446b3508f88a24a1a643c451190d36862288da085cf) (q (ReplayFast.packedGroup 6 0xef489f42c787320b1a570c39516e92b4e3778e8a9593178c6ea47c987221f22533c3ff1da10d3e0598a6681f70d3c07d404789ea46c2022d281002e0e8439987290e4e011402391fe954316446b04a95859e30f23aac6f70ea92a3e390923c8b77162c2dd48698b2221a24d1c2e31a611f7e01b87de83c703540f1435593460d52533c0b9211d28267fb8c8693f3211412485d11d822c7c58c840f0de247d22e9d09916c2361a208c4110ba617da4f0c39f166526ce38588790f8e211438f85d121823b024d1cdfb169615345aa49939d7a36824c7c0751ad5140e2e88ced0a061a124c0c9811df9260e53f858f19ed26062a2854b193d2536513858f1815247665c85911a0d242e4a6858b0b1e29e246dca490b1e3252461c58b0b26299a3c3c7871a0522ae519858f189522965dc859117a122864f4859316411e9e5a985910f4d214e6188fc3145920e6511859517f51fd67808c308f271b246b187930d661bc437985f7178d1f662078c768f872ef458e837717111e1e2c98a7a8edf07d46fe4713a3722dc2312ca090a7e282a2b8c5710b22165453945719956164c528454982164a32213cbd10b2628420f3cfbb1771067e0f3819f0c6e155c22a4419859e23b21efc5570a36155c6908dec83cf067c2b881e71e46109c20c80bf185a18dc8ed805b1d7a0f7c02d863723b60f04312870306d63a7c74e914c87bf0e64190808d1aba1c4a1e9c3d30a920f7a2b8c1e70c6e0ee42b8475f83161d7c2b986e310dd1d7e0c585668ccf000c39b4571833e08343338571247e47b23adc08d0ae51c4e4378de28c571b3c3154709814e260234acf8124c63e1481846418e461c7c55d46279c3a2e4a2d1c19f0c6e264a286c6390c8e2b220f3c1e7033e18dc4c9816284272e3c2a18b8a83cf079c1099173033d084e0cf8efb033e079c44482130c4e16448f642138426067c44481e684332f5c2a48bc0830f02c405780b304320f240c3421383ce05d40cf8efb1f5e1a3c1098fab236a189c8f685491c5e08fc2d142139f56016c109850d0c5a1c4c5ed45358a6a2edc2c98a088c5f0844210462d8c5a2c8c3448b268c5b1a2c3468bd88c4b016c0978647239e18b41cf8ab08a1b189410982850a1918b655f8647182d189602d8a9d0c8e2e42311c38f22950d462ab8dde84ab1c7c54341e7833e3bec0cf81e704aa188c32389f90b2a164c5ab835116e1188e4e685950b262a4c54a83518a9e45a212ac23f033e09244ef85950b26163c5708afd218e2be20f3c19f04aa0d4428686f303ce191c4fc86230a72236c45781051cba2d5a311c19f0c6e45a422a8b71123a2d5a0f3c1e7152d0d4634588c284ab0d4428686f3033e18dc12a8bf10a7245a422a86668a1b016c591864715150d460cf863704aa0d4429c84550a1a08fc124831122d6277c0858ae088ab108c8de8de708a90d4602d8bf10de60d4455845b9a2b62bf2286c05b24c20924554435180b6498212ac71f20f2453a109c05b17b2191c556419f833e095441c419f8c4a16e4666819f0426188c31686410a1a16e41a8462d8c46067c2dc8a43042648fa0cfc6230b72067a314c59502163afa311c6230c4b1c0c00088388c4716e466685b900b6192c31f854b15561bcc38488790f8e48244f043519e221e1a0cfcccd033e1e1c48e90a106a118862a6913511021dcc0fe85ef8b2616fa2e4c8a513063dba2dcca751071168e4d18a9a8b2f165477245358b2a443a299d1a90216165c3e645198a8a152c64c450d80b62a8226bc3c1025e433a257c285235512a621685208857398c2154495812a12fa249c42d230d115e0a785c288ab460424744378e3e2c52215c26705c60b021ebcee122c50bde1eb873680b718dc02d899305ed10862d185c6883711bc7944403841e057a1dcc6e90d4e1abc53a83b909ae34cc67a43b9860e12fc7c7887285ef016c53a82f682670d8c1dc813306ad0f4e6588543193d0dc62018c430a7e30d21accaf10d4d0d466418a43123a31b218eccbd247e2a0a12acebd0c6e10842168255230e17746f642f7a1720bda131c0b30186089211bc6a722ba39ea118c18303f5084e29c9168841b15748b4405b80b6058e0b18b0b0c82344a0b1c6390c8e2c4208ecda30ede368c6458ad280db08dc24f405b80da18dc02d83b906b1016e31b806d0c0a476c75e86af11ca0c2c02d82210d4e171c26e8d2d0b46084c3af405b8dfe01b41b1863702c61abc185830311ca1c0c75e826325ce031c106813307d6362c1ad83570e661cd4118831d023a016c455431d82661c0c6f7426380da058c97383631d7a18dc3579073041a2e3409983570c521bfc1ad831b063a0fac39a87331b162394131811d01f2016c24942638c6e01b497383631d7a1abc839820d0266476c4728e211216057a0bfd28515bd058e036836306a202bc1dc820d02660fac5c683570e62362c399862902c604640bf807104c505fe2ab817e82c7057c0b184a50aae4a821acc7d91d7a18dc83986ae86a33af403686370d5e1f64839433d98c63212131c6370d4e1a74357830b04c60ee48ed8ebd067a130c8fc806523c90cf637586ff009e145420e810f16ce22341d5835885af13cc3e142639d7a18dc8399057018d084e8208e7a83cf1a2454c4183815e450a08fc70f0b2635da047c6eb0e4e13cc372406d9072) (ReplayFast.packedGroup 6 0x1bcc38388790f8e0044313811f111232e49048970823f1464635400f81d6004c0b281c5033e16c40fb86f30e0e21e43e38ecf007e21dc3e883110676220c3c188590fb61c7c34485d106f2307408f8249047a2d545f884cb1172163c0d3856b09da003c7e88673074a1ed440792f9149612845c341cb813a02ee7008f230176199a0e2c70302ca1bcc009819f0e0e21e43e38ecf020a066408f88830f06437c2578889042e0e4c0e281cb1c2621020b2c16501d6004c0cf824d03ef07dc65c424d8de61c1c43c87c71d9e00fc43b87d106220cec441878310fe1d2442c87db0e3e17441bc8c1d023e0914124823d16aa221c26585931172163c0d3856b09da003c7e890e10cde19cc1d287590fee1ed4407843b082e4be423d8de5170d059600981650de6067c38388830f0621e43e390df02ea12ba0b2c1990026067c08fc6f306f2010c383887910b230742e8868910ee1f443ed87c70e3e0c44767823d17e2132c5aa833b0d0613b4277881081cb045c1c88b3701ca37b2075c6f3033e1c1c43c87c70e060dac126811f02ca0aac72e80ea82cb067c0088713047e16e208fc70306d61bcc0cf870710f21f1c08f855321e60aac2a981650a3a122c075411f849a1bcc009819f0e0e22043b9887909ae047c2578d770e1e0dc48cb8b630b32166c7418b6a823f1c7c344811f14b9135e0cf8175136612be379870710ee1f4426b84af073e30f454b44d7966208fc55c424d8e060dac3798013033e1c1c441878310f21f1c26b8539049a0aac0b2851d01d6172c24581f917dd09360cf84d70de61c1c43c87c70c92093226bc70306d61bac0cf87f50aa63d444d984d68feb004c0cf87f5100a1bcc0cf870710f21f1c76781051cba1bac379819f0e0e21dc3e88c8d10d22bf461e839f1ea23032434c6210de61c1c43b87d113be30f47a8839f144120160cf89b28feb1bcc2b6c70711061e0c43c87c721bd0cbe1cf8dff03364a2a126c011049a2ce4668424d8a8a3232083c58d145d03ae2a981651e82172a009c0eb049a004c38f86f3033e1c1c43c87c7020e0cbc3fa868b0ada3f0c11f89d28feb27b49048b3a865f004c0cf824d01d6041c2a987f50db613cc40291e2820f1bcc38388790f8e1c0c1b588530ada21a4379870710a615b443b881f10fe1d3443c86e90e3e138c29f88ab020e16547a8832f1432193479c48ab8aba196c879456d90fe1d343798c3114ea41ac2b648538aa6399a3fac55324e11a069248490843731043fa40eb8d02004c0cf86f30e0e21e43e3885301d6086c5b848539466482461b40eb88c61bcc383887921061bcc676870710f2010c42c8c1d0ba21a2443b87d10e3e0c4411e8a5d067621b4429850301d613b48c641658aa6146c0b4816509ee083c09a485587220392340c24d00261a023d1c71f0ba217dc6db86848d03067c34086f30e0e21e43f585530e3e387c0828eff0a361474270840f19da31146158c4b1156151471784cb0cd226ec2e146818de6067c38388790f8e19261558e5c8adb308c61c8bbd15810dc638f8854849b0dc4009819f225615b43408a31020f17a4379870510ee207c43f874d10f21f1c38f8ecf0e2a00fc3458a75065e48240838c231862251c61c85d508860934324432f945228b4515832f14691a062b6819f0de644ac3828611972621e2126c61109da094472682290f4609322b6c19f0de644ac38288790ada067c895868086e341ac1b84869a41228b21b8c0130de6067c43483710e0a21e42b6ca310ada221e38f894490d3067c2ab875708aa138432a83111e5631822b6cc55186e369c51940e5863e0a4c8bc80e50321004e009881b0ad921061b58c72903722243bb456d833e004c2b689b1042e257a2b6c6f3020a3b12009c56d00261dde38180008e7b21043bb456da0d6004e39e856d033e1bcc1b8870510f221644228c351886315454284e30ba23b04443840f17d2174c009456d8e7a0dc440d819f0de61c7c2b68c3710d20b1c59e456d8de61c1443c88590e3e1a245a588690ad9206e0828f208e7b1cf48b9912a8e7b1cf408b8c9a8e7b067c340c9b318bd13c61228aa287ef36e46ef8105081e2132196ca590b1e3312008c6f30e0e21e43e38ecf007e21dc3e883110676216438f86890ba23074676823d065a3f0c52e886d1172163c1fb8681002213c439e8545082d0cb601f870710f2216438f85d1183a33b411e886d01d60fdc196881a96671c1c43c88590d1217443d88cec95531f543718b330526093c8568f1693c3067c5548c3d047e2782554ca990e7e2aea526c41f14992a2e55482491515273e38f891f084e09145538b75139d02fe05f800098b317443d88ec0987b1bcc3a8826f20dd2f668b3808c977b175412884430c212e4e3e38b271d9d106613a8418970309d48584b758b26247a5b8c6f30e0a1a2443b871f062209147178503158122863168715084e09244504b618b224a725aac689226a21dc38f86f30622140c5f84683849215aa2b6cc3704922cea2b5c043183a174438f86f306223b3c11e84cb06760fdc07586830d024cdc278856b0ada19d45c38dff05b24be25a5c68916952d4e5dc824916390cbe27186f3065d2d2e2e883790f63103c2e9432f8baa3cac2218611065e1ec242ac68b10a92cce3ea829322f52c9e0828c9a9633113c20284b695f3))) (q (ReplayFast.packedGroup 6 0x188634b903c8c2309c434a44a1894243a2304c697067117ae17489ad243d135e81384d71e61172671f921f0cc116e6176829c8b67167424f8083040115b648d8f4f20f5013e02784348ad73d34236908c85ff034c13a806785fe1f04033451785aa0b7416d90aa89df13bc7a6450398fe3a5c64444ef9ffa4232276c5c90db9135e2349028895f43747ec8f6289433d8c23690dc88f7193c77a4427818a4aa220bd0e5210a182487b44138e4e3b321d1d0f10e0d0dde2e184bb1dbe48d21b9c51d11a2382476f83c2859b276c2c689d6848f28ac2c78c3283cf211442c8ec122aa19d20d1d15f1946163c527419993ba163c57b410d8632334c5b340bf8de2367a007c0bf001e2f82074c54b247d02fe05f8199001e04346ab819f001e1c7c0cc80bf048e1a2c07489e9163a3fe458f40e9801e066405f819f0e0e21e440b87c710ee03a43748f511782068c50591a91715068e3748f510a7e138c94691831406103c28f85cd23ed02fe05f881b01d1066605f85531cce03a2086cbc10b2a285a074c10d001e0b34074872f0e3e003c0cf819903ce0dcc37881a3176648fc5054373833203a4007819f03ce0a9c38f870719da21e443b840f00861f1c42c84f10b2a141c209850311524bd418a833b996603aa0f3cd57166506666ab819f017e154c676840f096e377c27a8f650b8503a60cf800f01d21c7c0cc82470d1228445dc81e7115d091e6b181a3123d06660cf800f017e03a438f821703322f1c5dc81e7184e350c082895f0c59066638f86891ac622240cc41a38de21adc312927b176506663788ba9143a2eca074c19f017e154c38f80e90d1204360078bda81d33c64082833b0a3902fe1bb81a3001e1c0c05f80e920d606e2074c539085a11ec2508ddf141e163c5e640bf8346003c1bb83a50a6a067c05f81750f4e15940cc870b10f21f6c3e380e90b222c8411f8aa681d32c745cd8b890f86091c18992f5050a0dcc074810c817f14d438180be86ef068c007819f082e0ddc21384ae86ef105c0d1800f0e3e067c385887910ee22840ba83a306ee12be5b08b5286ef06641bb84ae8747162c94e437789fe1f6c3e389f916462e447248377048e0a140748837021b04341d1873c895f27e45cf44178346003c0cf8703082e109c45282451cf9109e29c847b0942109c507858f07ee2f32250c54d0b16164c23d8a0d1a56281a23dd1732251105e39789cf0942105c38588830f0611ea250c70b10f22164422872f0a6a3164452447b822e313a20bc70b10f22164422872f173a2e7c2c985d11d821ec450241a3882e068c007819f0e0611ec5db8bc51ff20594507447b834e11ec5d98da7141511ee0d382190e1621e440b8bc11ff23f742719183081e16cc50983251e55105e0d183a5a15210b43eb81110232359c6cb41a3801e1c7c0cf83a503462f443448f551ac5068e2a181a30d122f1a1d2c00f0e3e067c48f868917b50cee2078792859b498454541a38e3e1b2443d8d570e0d003e16681a3001e105c1d2819f0de60cea20bc00f03462d0411f8aca874b003c188819f0de6068c8a28105059a326c543810b21350de64f1810b15c90cee383887910ee220c3ed87d10f06353c4f0432b847e278a166c6f3059a067c38388790f8e068c0078311228a0414195872906760de41d28a7b241232d437585531dfe43fa1d2c311033e1bcc8a281050e0e21e43e3824913fa48245ac85531dfe467c28e8b6d1d2a1384207858f10da17b43c94379865647244db433b801e068c166832b0622067c3799145020a1c1c43c87c702ea0cec53d8b790f0e340c0fe9209118a32d41598a5d19ba33cc8108fec867709245b989fd1b4e2d6472e862116990cae379819f0e0e21e43ed88770fa2220c3c189e0859b003c1668c5c85b31c1c43c887b108a1ae2166c00f034609245a042ab902e17aa0d1c2ab054e003c379819f0622068c2f486e905b20cac8a282cd1ea237e2166c6f30e0e220c3c188770fa221e43ed8311228a00fc1cf9131079e30f4166432b801e0aac0d182d906221bcc0cf833b146d0b6618886f3033e2c9c8a241a3801e0c4415586f3033e3c948a281a306f2042c71441a38de6067c38388770fa221e43ed884506224514082887b1cba0de41d285531dfe467c28e84e1081e10bc195886d082e40d40d182d90bda337460a843b8a8a34120d1c58f034637fc60444178dc60e4459b8aa8874b0c44379819f0e0e21e43ed91451af240d44a18d050c4230421bcca7b048a278a19dcb9918750cae3908fab133e2aa216cc19f05b21e4a18ec97505910b6635c8cf285571bcc0cf856d001e1c0c62382ab042e0934444809d0986257c2e58c2d07fa145a155c00f0de6067c62b85430e0a02741558c3b09c62a82155c117058d041e2ca8106847b32e429f8ce081d7307433a8b8705b2439a009cceb0b1e29c2007c013001e14e4733906b1301004e009819f062208f400780eb14ea0aac18e8f2b213648fc2718a6285571bcc0cf870710ee29d443c87c71d9e1ba43e887db1ea20c746c88dff102a3f4c0cd89e6849b2224000423d8e0608f44448001001d08f6075800f0e060cac0cf87030cb60dac87641c5838a07de0fe85be838b292452884431479069e3818165a0d6000208fc97512720b22075c19f001e004637986110e0d003e0cf80eb001e) (q (ReplayFast.packedGroup 6 0x26c19040b5842210ec283800f016a0aac2599267209e1c1c43c878d0fb608642798d5f248e05ac0f781830fe612fc24f8085050633e45f68a271786304a10cc2110876003c2599267209e1c1c43c88170fb6141c155800f0996086470f87931b21086629a82188997316c61f8c2520ed10ee34283730a0e084400785bf209e1c1c43c87db00c20ebc7d387030bd240d421d81210d1e1acc3a7854509d6132c2f685cf13b6163c541474f8ef6301c57f8a628d672f2c5ef869b8b9e371221dd04f0e0e21dc43c87db0f8e08445e78e1f0d3629bc667843b18151a6e6268be711ba065a342c211001e141c2df904f0422003c28383af0bd21c1c43c87c7048a28fc55f91a915d116fe39286971c7e1aac1e3c00305721cda1d7c391052e3d441d786cf078d125633086ae838f0a5c1e340619d7a12cc24a918b097e013404a82bf057a1aac0e3806103121fca283c2110d0a141c38388810ee61a6c1248b7714022d1459481fd0b26387c0828e5d11b216fa34dc69b0d0b1bcc46245078422003c34d867507363af481b85070e0e092443c887716522dfc5b787c71d9e0c442e78721020a1acc34245078d2e177c93386ab0cf6141a34dc70710f21f1c1248b5d15222802311c55d0b85088e3d782228a0f12b484b91a720bd13c65ae923f140108461088379833e191c32285e915b21ebc0b141bb884623442a78ed91e26172c0d981bb097908461bc86eb042244741ca8f511ba61a2438f89db129a13c437989550b1e285a278c5d113661c1a273c24515d1079e34781e686f30914574821113160de4344871f09e2165443a43798de61a2438f8a5d1d8a141c6764211a23a08441bc8a870d221bac60f839522ee374c3a7817119f90de610886eb23a6447216cc9db05b21ec47d34211a23a08445f086f31d8a09141bc43c9848a0b32155c0b50be508467478307079208441ca8e8f092a3e9c41e82190de60aac52e4219942e086435a8bc0855720f438388790f8e139c155821924121f9a155c6b50555139e3ed8bf509cd0aae5138a55142e0aac53744958966374c36686cb0a52159c79b81ef092a1fca1e4c2971d46179470d809b0c461a6435542119d1e0e546d88d230d9e1b2c108869b117e366c1e485c6918b09245944765872a0c1c3b247c98442366a1b9c42306e518be3178ebd22661aac0fd84ab20e517ce25985f30f921b7c81248bf852e349c69d8e1b076506660cc8593117d178e2f1858b0b1e27da2f1cb690b2627d2111c4b3097e462c73d81fb01b2231433042118422088a1b9c54f06e50c7e18f85e293c30c641f049db923e0b6471989d691bb4bd408285ed23ee1ace270919e87c3349c78383e08d63042c2fa88dc8b0b177c05e42d985b21acc3588e9885d70304175858493af3c6435886bd22890dee42b837a8bc7179c58243338bc60cca33ac6eb1b6117962f2867490fb13d443e48278b1e209a4e9c04b200d0dee392837a939f176471c47fd8e421ff215ac72f056914ce2ca8532937f052c7a049bb8a961ad24dbc31106262a724d9cced10f221dc20791f48ecb348c347876492870d8c39d45738dd6474a1b9cddf06e5112e10a844a810713b40ae90ec80ff01fc041857291d3152c47444138732104a0c2c6d3030a359a19ec943067926c627191f6933f13ac8fb44e797fe329c2738a5492e302341cd456f872e0d8c2b7435d8dbe1b641ae45819c0625f4731858091b33b6c46c8c888237005c08d91fe81eb03d475c46959cd226fc7cd86948b0307ac1ab433386363492151c6ff0b020a8419982a3018a39aa4acce810b59251e3748dcb0bf525161b18ef0923708841b183ee91b3151466c48c5890e172a461c25119791ad608586b51bea1c1243ac10b1e31143e085850f2411088e11187f28a031c8c55f42d587220a5c43a40cb8a02032a09bc77b11b2110c09b428985aa0a22457c20f043e1fca455c9ef24122c6a454c4870ac5229689c9170914724e4450cb832541222627189d885c30b8499348879cc63d5a434c54b014d21063929022906f055c2e5481b9bb2459424f478b8f163d2c1378f588673177c19c48158caa1ab21c1c4e5070520464088bc90dea2f72408c6f70df2338a407d249091d202e13485eb17ed0b36166858f0b2a2b72402c3d716022bcc29d8ae68fef110c64b47f58c6e222c0cf40139186004a3ebd09f19251006200851e8b7b327465d844318dd100620085bc8f872e9c04f45858fe6167222bc4570b8d08261048cbf0b091ed63da8eca8f83339c29f8cc08b2f165c4ac47b58dbe45b2340c68109751e4e6ff879322611ec62078a388f270a0c0b581c6832345e43c981908f4f108c26143c7870a0f1c3c9c38503da45e23c3cdd910161182136c0c504d91d2671a86a68e7b16342ca8a568e2703146a246dd9826316c1cf8bd68cdf12bc46c44678cde342a123c4671146091c8884467a242119c886424788ca445a083c107048d1a0e9898cf683bf077c82546758962160a2ddc4eb0b7519ce26a849e8cdf33ec2cd8ce48c93343c67f859b19d1043e08784c2879307d41e4428ba0364334198907e8503073c0e8828124060a2a171c2e322ad184630889be8c4b1924312847708e23db2333d0f91ed611a487e46498c4a44442398f7a8c5b00ac21a4625a21a3ddc23a91208b6f1a5c93385b71c7d) (ReplayFast.packedGroup 6 0xa041694485890a059632c81648ad71ca411d91e8894b02746d744858732251a241c78321b511a60208507025d0eae88283ab1ed5118650a810b177d0f7e41d8dc0876341947a3846d20d90eae23690fc861715ac849401f8fca01f400f42998aca16920c5c97d1c060a640c5867d07561aac1858e4312850eae256818b876223941c78e0305360c6493383850762062c1b1848283170e3c7018319053249ac4be83b108c21a641bc818b20e60fb456284be86f30ec41b185808697006c032872912ea01c405991f1021d0abe157851a827b1bf41b2813d23a10b562ec82d515d50cfe40b87c71f86165435841778d1605da157c4f70dbe1474217837484eb037449a4039a19241f48658f5f216200e4167846904ea23b213ccf5f20fa09e486942a386420e3212fc83d217909667b1907f21ba43bc13887dc838307045878ad713ca3ab457941c18c2208fc4ff41038a3e24e435540bd85e20d2c1d5861b067e18aa04bc2cf04de3912005c229152a09bc12c4007a2822d5a002c379012e001c37f8004800f0e7c0074005812e1bac002872709e634a475389af001e02f40028ea7012e34a400784f3135e1b842f08d590205001600286df0b9a3af48bf8d59094a103c1638539012e001c3468f5c800f14e40038ec1158d001615189af012e3af4283858907be070412f84850caa002c61691ef01460abc1a1800483833af415189af0a0e1bac05ec0bd083a011c26181c10e6d121675e89af0b120f7c242825f0c361aac3998961097224e46df80a284bf097c0ae8eb6890b46042c48ebd0c6a1a74769802b09091626375802d048609842c48ed323021a7431a4589801630b490783328547025c37586db0dc62cfc75e85070faa09842b891bd054515c67c9861285472cfc75e87d50db61bac61691bf05460cca04bc0970dd60ce61c98db0812f141c2ef8ecb0d2e499c71f8f370962163404b85890ae2195419c45718dd626bc2b840978bbe1c9475280968b1b499c25885df0d2e3cdc76587250b1a2b2404bc399012e05f219cc6d506711a0e3418ce0876b150c1da48d18f5e231632685b6917f0f6c8f584ba90eb0e442ec8e79052e38ac2f28a0906420bcc0e341e78d5e1aac31b81e686470c8c8ba486d8a9e37aa425c9811f9d2106862883d9e124064291901290773454782480f913226b4355463b961618ec574480985d2226416141bf837e45c2316c0170c591b163be86c48a27144c53384908f8719f435146318caa18c238cc59523450d76369835c8d0b3c6c81c8f1b1cee3f2a1c2ce6314ca0e12219c6df08661f522a4c72712c90efe2e382370f86006c21884bb077e459a202c5950a9106ee2a788d103763b7c38c85ae80db1a9403643bf8c5e1a14352894b07dd04ce42e9249089e1014294406d86060efc036813320e51f9e2598cb68faf4a54892445d8cba11723e7c89523d6461a3dec7bd04cd1e4e3c98a7e8f7b454411947b1883e10c45b34793821632e22ddc59b0b75072e1cc821703951e3e580859313c916062c086ff20551ace35992828b1b1bfc71f8589245d162e2c58adf0b1a2bda2c5c58b17291d461cc92328c772bd4588863b16291d3e04a80e28e77168425580ec8e3302cc25681fa8c7718ec32246b391c62342342c5a10b8d19de29e86008c8b138c29e884a827b0c641d8813d0e7504561cb8215022918e618c8d268c03138c37a8eee8993362479b84c9248e060c0f788f082631f5c68e41038262040a2f1c19b0c0116ae2c9858b0a86295a036c4ad00d90d061a08b028b0b2ddc2c88b5c8ae31c942c2453592ea130a08dc80f0975025e04b811a802b00540138435230914be06080c30d4514368b68985018d02060408e108a0f0e7c88e80b5001e132e392849f9c02000c8a6443b809210d21f0c15b02aa257a182c725072644ec18243df90fa42220efd22507d5076e3ea884083af075c0ef8ffe83af075c0ed901e87af034c7b143b3848a0f5a1cfc0b5042a02d488e809d24ae0c1c6cd8b251e050dd63bc859d053600ba08ac11523310c162598e0a840f16ac968820685b30c141d942239c6e1a02109d1030c16421a108c557232a0f7a106c2490bc502d6108800f041a1a5c5c680b4841b084c05a86470c723af431b8211001e088c16c8aab041a342c67d8a8f0a86339216cc4b30be639ea111c0b50c7219146474213816a19142f490350422003c3d78211016a19142f49035001e0b6410986390a1a088c1068c1b19f638ec68542238c721c0c2f484b3237a088c2b883750e461e4c3bf85f10e310dd65fc8da7181d088e03082228427084c05a42d9816a084c108800f0c7218dc54186971c7e1ab414182f514763f1c5134213842218e432285e9206a285c31b800f05b20dd45ef86970d5a355c17a821317ae17c44044213842629ac5c74375a2d21ebc1b98539247e2eea16cc00f0f5e2e82155c04709e61ee429740b58a0e1a1405a8211001e07fe37583911b6102d6108843b016a1a140078fa712160b6415583e103fe07f41ba86f306224a2c38385ed073e21e44368c0b0fb613ac3a7437583fa2f3c5cb867702e21dec1ba41ff8422003c331883f142e289c94586f31c3e07fc3a88105048a39743de88d923550f866298ba514762fb40b8878f0ef61f3a155cbd70dba29e46098cf102e21f3a10cc83b07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x49653a85c30a72017c3748f5105a60ee463c8ecd0c6e1a940bc800f0e160ca41ae83570e6221e428f8e2b0e8e0bc473192130a1a205c20784bf11aa433411381d7024a0b343848ae8824b3cb43db80e7024a1e04948923903421f8c82441a19ea609ec84e41799c6a170c29c8d1d1cc22c5c7ab8f2d0f6e1d1c1788e632486039c25d88d50d460ca420781d7098a324c2c68125088618748598f611bd24292036ca75042e083c11085c102f2087c478805f00da0b9c47186370cb6137406382f103420e940ce82c312ea2c5c425856c833b1ba40ce41a18dd20e940d0819d833a15a20d0c2c312ea212c2b68ae90d6a279a0cec1a11ba505e611086ab041e085c37481791ba616840ce81a180c60e6a0cec20f1d7a356a0bcc5af1c2a13542c041338dea33a207acfad209206847f140b991320962036c0b701721a8a02fc85700be01b445786aa80db05e402f87250dd20f942ec867b234d017e02f85d90cf61ba46d8872500da0afc06d844d0a3e10c404f406d80be176433d86e91b62215c392813302f20c341c7888d14ea03d4135806d134505e63748db10bb20ee415c86a50b3903d62e3858910ae176433d8133018e07cc0fa84c3085a017c7ba92a50e4a1ba42c28357175e234438080f5080504ce25f84b3025a171a02fc6ab00be12fc25987890cfa176428f841f08621abc32c82831eea171c2e58ee710ba48b42cc86e91b62215c09685af126a1f940f782a302662b641cd8d8d1ba205544058611148d04ce34786370a720e6c6c68dd102aa202c34280c080bf1ba46d885d91b2e3dd44e786af0cb20a0c28f84b903f6171c39285cb0b0604b403186ab0b7200a43f386d509c2493411a856501923b9c7318975081e1a3c42e86370cc616c475c839b079604cc63d817902920bdc0ec8ad90f16213c102879d2436017c07c8a4280bf111c22284a700bd05e67ab8ad8826721742cc85390e4a04cc17b8fe3209241740cd80c0826714e46ba80c101f204cc2c6881108861c643c58ae6826729f4382887910ee1f1c40f91d7180e46a464f40f99a3a306c67285331979030654180c114fa1c14531874110ed03064f2883b0f1500e61e0866f007102965c08f5e80ff030c05780c103d2390c1f3406392920dec4a48d4f14ea01fc03180a5011a2472052ca750afe2472031c9490dd23e0c052800f20d6353c53a87270eb604cc1b58d1d01f2018c0ce86df0da6176c0bc9223194a41fc20b82710bf212bc56b419d94ea1ba47c1800f0eb604cc68e836b20d6365c28f841f08620674138907f075a09ac6aa80b7054506762078aaf16262b5c4f28ae70e3e175418885950cee2bca07cc94914ea02943748f83001e1c9c3ad81331a3a0dac766906b00fe03e475e8a4d11c63294407819d0a3e10c413a8ad50fba1eb415184bf09560b7a0cec6e91f0605e42fc85350fb904ce3748f831f3a05e47a240f98eb625243748f83014a003c8358d4f14ea0dac68e80f9026606744a486e91f0602941b5906b14ea073c2fd88a30a3d06767a18f3b1e3e3d840ce883a839f41ac53a8e510dd23e0c0078d1d0e4e1b7c3698179244641fc20b85f9098503e64a48a750dd23e0c0078d1d1a9e01fc71b80f91e7505e63d685fe81f301fc4a48d4f1c6e3d0c8358a7502663d8441d819b1e4e2e9c0d440a59292353c53a807f123a25241dd8431085a293475e835306320ca439386e91f0641ac6a78a7500fe1594255808d1aba12e40d98cf50bf2228c37280a50c560d1c8ee907f01923d8c89382dd21dd0296194836d05460b7c3558f951002038401480c9030603e42d88695014a0d340ec81cf04061e7491c81791e7a00dc31988651f15073e19486951e8e415413889e6814b41fc82e8329014a3c9c79d81cf1e3d029689380a50c650eee4a48a4d1d7a29d425d851f098612ac0468d5d0da62be45d391dd018e17fc5958d8e86a725243938a7506a625246a78a7500fe24721a9ce630dd2102c0468d5d0366363c1dd8352929301fc4a3d11d1cb1073e0e78008923b12fc5d381fa8ebf1cd436791788d6b165435a407f8e4e0e4403f891d0ebe1cdc00182c90582025447886aa92871f94355435386a608ca492cc651a1e07f4544491d80fe0e44393857f09561cdc1c886cf000621bc8b891791c4e025448e407f80fe17cc0468727072244ec294491d87220b22149c397058a495c149838092170e3c8f841bb8a9e379c0dd48f78e4e1ba42429149001e0c644a488f691cb067c67648dd8ab645a2461c25120fd20ee53084431489200670a9097210107261cc809d039242621d1c6ef0746183a3eecf491ed11f5632691da8f77067c78747b79fbe09ec793479f9a3a01043cf4417a456105a3cfd1cd21a51ac657488c3178118ae26e894a87030e046bd41e38f6e078c3dd45a7a31216922cbc39110450df61be88010f0114ae06a852a8b171e7c6ca45858cb23d142d384dd08f633d218bc6490a0e1a0a142cbf7220d05de18b82850baa3f1c49281768683161411f83408507196c00041e58e4e418a0e4c1c9050607922c2c5850c56165c1cc8e010006374c122858a8c6b041400644838e16271424188828c57165c242891c8c2714f44c645e18ace45ec771458d993a14446024589895a12fa2c0c2d30dd221cc25f42d38db217ec39986d90a3e109408f80648503) (q (ReplayFast.packedGroup 6 0x17441ae858f12aa21f44728707081e21e443b84b70a3a1b8c12491f516be0394600435d834609144ec41a3865a08340d1835d06da214c52d436d86ba163c4298cc686bb1cf446d41a3865a08342a281a306af214c1b98c8c834700c40d1435394be163c665432d865a46b419683530a72067c38183f710950d4e196820d0062323419bc54519c10cb629c8de7065a14fc106803109ce32e2196c5391bce298c2ca8c9e841b14e419b820d0a9a150c2d5835318f5083619b83410a72067c1ab832d0de2151463e8757084637ac07b8105228a0c4c60984c31cce274c009885504190d5e1a08539033e36e46ef8105081e0d4c19e884d1cce0d1a1a9cde706810d1e7768c8c866f23648b98340861b4bd460943038caa088a17fc2711ec5066e903819b25e9008e0148023233618b217bc3110fd23b3a175c6fb0cad0b9e2f18dbc85bb016c38342cb86ca028a15ec4b30b4e36220dbc5d9092505de6f88559068207a432c8a75036e158456c87cf02ee19648c386d308be057432c84ec82ef2b6432c8539081e370c7ce85cd0da6117c16582dd14ea1b9c0bb8aab15460af433b417785ba196429c86f906220b9c50f8ae30ffa2b7469b8413156605dc54942e7961a180457242dda3861902165cac1153e2b2c27191830e3e1db48d042bda37e26da0dbc559068207a457489e7036e2b3a0f4c65906d207a20dbc1fd02161e8440e87830eea0f541e881b71c0d0a1672b8ece85070c1447b426983a614aa12cc7270ad509364d68284848f1bc41da40b7816e0baa11bcf9d161108d6378899082671bbc09942138d421022107c6e90801081634487a28107020c123411f8916047a02ec53f00b9080e2ca850e830f02ac0c341f58abe172a07ec59305620acc0d74097806e03f404b41d9992632245238da718e1049e1838daf032625d444340119a8229d46858127002207641b581f5040a0d046588c1304061d248f98bf704d2083c1e0824d046a08dc5768643042509362e68f9c846f08d457686430ea908d63918e650ced083e6098203154e3a8432183c122050816008812703b23cfc1b542038e462eac5688c7b19061bdc69c87d31e72138c79f8cb083eb00443748f510db907665fb826920fe07640e081e988be1b4c7ce41d99a66003a0e3c85710e9049e00886590c9a0dac093874304d241fc0e08aeb001d07066848bd4824f196c32686590c6e103c2fc889120fe07040938bd504a23472093c2a7001e365c16a8cb1090a304c68885110a66042c0dc8127185107060e084851a2107065808ad11b2e075a008c30723b6193400881c1038e1ca439290510d55071e32686591a3a2f5437b8b0104a20c441ce83370fa61f1c0e3848514ed071e1ca920923c632c20e0d1db0cb219340088bd51a3a2c0412881c1038e0e546cd815705f23b32008c7d523b618dc0ec80110dde07a41ce8165141e3444749906e83d3196c0ec81c7060e0fa46cd844b02b6055c4ee8a41074a15b42a58cb083b3476c008865b0c6e1bbc1ca82d323c632c40eb810b1d8a2eaa008d1db002229cc32d87768023196c641863717a600440ebc341137632c20e7c2510381071e1d6819283830fa46aa907e8367477431c41a18df647120cec391038d05e6329860482e70a0c3ff8000829f041c000414182822b84082816b02e505267f187111fe1050e37d9070824b018c5ec41078bb236b207fc4290fe903d621480f481f304fc6ef83c281eb194444540c183160e7a05ec2e9058102e608586ba80db0c64452405f8ad21aaa01cc0291f2900c603685c700be00c432c8f4521ae137468086a28063093403685c700be1ba453a80311ba61cdc36c82d30a3e1d7448e403180be01b42e38a75007224740d980f5174e135404f801b1da6108428682cb20d606a464d85cb0862147c2e680631aba08dc31b80311c6e1ccc42e85390b321ba41cd83cb077e0c0c317836305ee052405e868f03b2030405c88bd0cce13bc26b82ff0662118479440c194fa1c1443c887f0f8e205c3a680c101f222e4306860f045203fc63d840518e103fe797844309ae10f405fc995105900e602f8a7501ea2e9c042873320d601b42e585c710ba14e42cc8ebd0dd216c415391771ea20afc04d82bd12ea0ee435586370d1e1374351852f0fca16bc1788039081e10b425c85f90bc205ac22980ff0dca1bb4083870510f21e3406080f91a8e327c63880bf1a19041e7308c210a22330a01cc51f0dc21b4c6ba836b007103d653a806d0b8e3af402f84bf1502135421080f51ab637dc35540f5a0d6130c216806d0b96171c02f8a8114ea12fc26a8cf50bf2228c31b80630842103c1fe8d5d03661ccc42e85390b323af437480f50d562e0c34787470fca06741f7891b02aa070482787010e0a1b9443c830f0f8e0c9c6c881070183030452341078a22426a07ad073073502e65a7823f15ad02361698ecc80db01b432c855f1b8d01b603685c304420234036820f043e085c0fc853902b2056c0a18553029e028c76686a70c6e1aac17a8a7500be1ba475e81251ea20c046ad82bf18f21604269873b0986489c20780b906ae1ef437680f50e16438443c81070436205c2848c3e81eb03d473040b9801e02e2092c97103f502360368221041e087c10b805f0b86115c2ae815902b6050c2a9812503f60234051839b1d99) (ReplayFast.packedGroup 6 0x1bcc060864b11d5063e05b8953003e41ac0c7839f124223ac37980c1047e18dc8ed890e831f41ac080824511f1040600f80b700b60304378898881831c1c00f40b792a621e40c781010fb6030444f823b10b21f6c60e80b6818321643ed878d04b23074060816c82531f6c3c6807700ea244c09440c1803e0e7c03b8075253603044638d4712f10966031825284771a44129410190f221643f587db047605041298c1d04b20402129c913126d05063f587db00ee01ec12989130281096633a8859183a1f6c1ca80b7849202da129c7db122624b211dc01f00ee01ec394838f04763074060899d165e478c4bc423b871e1ca403b807b13362cbc8f18972831f32840c74231881604920f2c06306f1063e43c816d8fb6244c4a04141965e24ca094cd471159042648289131a8e2cbc48088a705062422080c913127502de00f89110182244c480409180661c2a00fc01f12a6024409488cf016e02440948101121a2fac3ca88191396042447e8cef120a1d9c4834109812204a405b8101121a2fac3ca919d1396482412289051e7e243a080c129012200c444e890e816f040446640918122040403b807b00ea269446680b7028225fa05bc0b7136a04044668091134a01dc03d8075132a13ac9288826816f0404466801f012201dc03d8075134a254c0fe882709d62652048c09112820e444e58101016e208a048c101119a272c0848091136a377408281e4812301dc03a897f122602443f0410982122fac3c892ad1225042600f89528203272c0848101122e04a611f88f881b701cc063832900ee01e46e49043158a035c06d834506861e92080c751013a0404118807b00ea094c7da4101813a040403a80791ae23732080c23102521d4404e8075207e040437e86fb138249241d68253031d040609487510dce08ec12c8e25020205b4392867e84b308c43a8809d00ee01d41298f96847704a43a88ddb0475094e4ca89b50b362692118c7510b4904a61cc91c0821304246ed81291b99063e7d28fbf0c163eca0b6c23b04a6479a094c07b00ea01e4394872702da02746b881291afd06362ad865f1b41042648b8249047e00c4475401f821207d400f412984a6096205bc3a102d9007e0848231003e270c60e886110be1dfc0948915122602dc49f897b0e52442a094c24111e5007e1dc801f119201d403c83950ae625ec05b87e1122624fc14b818f1ba61d7c6b7818d0252042c6ce418f919201dc03d807513420506597882f0eea351a05bc01f119201dc03a80918ed2351a00fc3b90212007c4e191d30d96063c1ce821d072e01cc183922d012224fc0f28141020a02dc80580c681230a5c16c401f8772063c084821d0cc60eec4dc8c1d10c21dfc489893f060e0a4c04885c7003e1aaa1ddc03102110ee648a8109049208c601889b8831f063c48a823f11e5063e084821d1b3504260c789b50212272a0f2cd93122504264d281cf0ab215841b486e700ee01d40f2882f0eea1dfc4898109046225b46a391bf116d08c62cd84eb06d2073c2b0855903ca20ac3cc8539234a27048eb8966821307944158799103224b4498892909ca166c0848613126e11ec4e041e580ee01ec597912d12d9063e4e5900f03ca15243738797096607ec0578231031d07960f289b512821c9c1dc83bb077e164c4b28950877f01dc03c8d2e8777196403b8075119a244c3f087690952351c4bf43b9938e1a2c2a48916876f0edc63443b5861609bc1388f5a876700bc190927286f72b344f281fd16010dde28e804921e90d6623e8846839f0da40e74357847e09146bb8b31243a2d5a164d1470a35013621a804d05910836122820c867b11e48f58624839f1c6c32c83571f1a474419e8bdb1616073c38d86590cbe0cf464681f51aee08fc874854116c50cf622c86d503ea1c6c1ab86d323a20cf41228ab10cbe2b6418885cf15ea2c0c3fe84c915f50cf622c86d5067a07d41ac871b0cb2197c7c69033048a12dc31d433da3a21c6c19e865f0cb20dec6468f8d06ed0dee1228f8d0e36474432f833d15b20dde8f584a086db0e5c8c9433d927209d419e893512160fba1aed11320ce448a136c44f089200b413643578e3619641ab4359896e0d021abcf8d162209147c68d1286a733945ef8cbd1506323c27185950a7a400a1a3ca83021632f219ec93904ea0fc20fac22103e90cb67998f7d0a5a3dc2102c6610d2e17220d1c7e507d900ce102832d0066068c29c819f0062339c6708021081e377c1bb421f843e492a019c32d034614e419e86f1033e1eec35e8b430066451219ec545065a081419e868906ad0cf6102832d06e646b2196c7c1065a0cf429f8c8103461a243dd432d865a08f219ec32d0346067c673823d193e1a24010850513ad0cb60188205840a0cb4313870312ba14e42128efb1eea196c24785db06b10cb61d9820591b2081429c87570db6379c211887d237a478c22a87a71da6195434088931f61081629c81a3033e0cb41028e5d067a0d1c010840f0a390cb62a685431cba31ea106c23f16c5081629c842d0a39068e106853912ee0cb40d183c903460cb4106853906a61bc41028a8711ca103c1bb42058b1e33f42c78545040a06ec5a442058a721bc4472840f0a3a067c3838879108a12dc27a8877040a0c3c2e880e5048a47d455b435383460cb429c819f06a6))) (q (ReplayFast.packedGroup 6 0x2574149864d16b60d0413484850c6e17a4153840f0bf2107c21891eb015a21c41418103041e0c0415c8ebd097e00bc00684ab1dc608246ad81cd00fe06241f381f31e5e022c908836b04ba04140668c7b1926017463840cd9f6e0ec4185803d019a09c428b8f711efe133c0ea408b95b23edc1d8803d0456048c045400d92ba0d0476991670186098c913821b15b22c5c574800d11d214c44ec421b9cb60d74233400d962e2ba41c1800c841f01f405682830d5502b632d8659097e12cc7dc8e170d4a0ae42e4407d8cb6193403e851f112a0e9403e87430cb625d416986590c9a00c40568293011b04fc56c895d011902b63748872811b15b490986aa80fb196c15682a512ea025403e848505a61964326863704d200c420787b10bf210b425c808d057e1aac14991eb12ba14bc4ac8c79044a03b416b821b21d21ba41a680ad041d086e4ae82d921860ec41e68161187e086c31a8c6485b32b6463d8503108209ec19642d7a2120eac28142ad85a61ba44e78736854b196c4ba82d30dd221cc32688910cb209a4018865b0526003c733895d0ada2c5a149c3a50ac5070668e81c104a22e8c0fe8a1485071a941524269872a023212cc9751b5d094e1768fb10f85090632c86ae84771c844424237868e0d4a10cc6891cd908060188aa502ee2a9a0f1ca8d139a1444549410983a60b44134873902110726950851e831f00c4658817715b50606952852081b7036c09f416d93fa1ad45ac409f81ea21e438a8721013d053e2a68cb081eb016c385853905ba1bbc37886ed0e0600cc4cb8ce50f5e212c8db80f4821f20a40874005800a078a0a0c0051c9904a60028e0e822700144014109800a19b2080c00505f903fe26e861681eb177c30440f39286171a06dc155095d030616b8db2816f15640e7407b813233fc0488c7f1a961eac67b8031194e33c41a08ccf0a76027c5e786f9013233fc0488c7f00f61eac67b865d06223d9c69985fb081e2d0c2e68a1e80f7026467f809100f5027e04f809919fe024422e8c7e813302648a98b6e8133026405b8485030102de04c805b012231fc53780b519ee1fd407f840f194e1d4c66740998f5633dc04c8ca7090a29bc35a853f199d02663d58cf7012231fc4d384290e8610cc2cf4091813e2bec04c8cff0c96024405b8a6f0d6a0e9465340b78cd6026604c8a75013f1eac67b409995f6026467d8afb08c619647f786a9179e333c3e787f681232bec0488099848a33da048cccf0a8200c4678407b8ac231fa03cc2ad0562397a03accb70dbe160a039c68f0241012e08281c8803f11042238c7a800b007c002887900f223e400288790122007c4ea89c1124e1bcc89a87070c8e192c4de8967006203d41e940058096007c03c800502da024405b83cb075d0016060804b0f1a0244002807300ea092403b80b713562fac46040738122007c018807b00e627043d78c8d1312151448c40738062007c03986ef0e0e18dc31f86b3191901ee00f80b500f30b743788994800b1bac02587db003e01e48df825312de00144e040798122007c381814e80eb02dc4868beb114d012e02581010fb6024403a825300ef10b4575407580961f6c489824511ad012e080809102121bac3e38075085e2bac66a804b096646fc3f5807700f601e2025c7c7085e33543f5807700f60264260804b1b6601e604f8249121201e4453409f80ee01ec4cd88c100f3163c2bc40758202024403a84b1083a12ea03ac0730f8e0404094810900ea050404f823700e6024403c829b08a201dc03d818f09720c947e4409f80e604a403c807301220a6c6f6407986221b040488073047601e404f8dc901e608040178d970432090203cc09100e601dc03d8079208a160c0798200813f024403984ad09722bac1208219005e044c079809f23f20e3405880da8483096400f423b86221b0400f8073193608ec12084b908a2086412cc5071241090603d8079064a3f6a11dc075046f0c947c34219803e016c048807300520c7c2f3833306ea093c4e0868f0745050608087c7064e041464d81090281063e048837f0ce905064de8249113904a6371830f064e041402387b90641042605b88830f06024403982970bca0862080c7db0f1a024405b83cb003e01cc0608101122624b42f9810912e6176424288751eea22cc018805b12ae2fac0eb41098182220c3c18128820303044418783020201ec03b87eb165e04244cd81298122007c05b814113c2141a084c09100e612cc2f98c2d02510406060807b00ee1fac597878d00ea12140808d4711750406242809100e617cc09440c1818226f408089050482237a080c9bd049201ec03b87eb165e24243ed878d012201d44898d4712020c1445340c18fd61f6c3c6801f00ee01ec03a8109018208fc46f40c180f601dc3f58b2f012217643c680b7006208dc094806313322fac45d40918182007c0cf89c701223072060c9c7003e067c060809190b621ec04840c1803e02dc1e5800f0182270453a89bc8183007c05b807b00f21bbc2ea82dd0cf226f443c868b00621e3448b89b5090a2fac46640b7816e007c0c780c112ce23e489b89b50062091408040c1831e02dc00f80c1006208ec12c86f3124d096605b801f0e0e275431b819f0b6e270211dc01f15b2234c47386f31b49030600f8953073e063c05b8c8d1242) (q (ReplayFast.packedGroup 6 0x63c002846300063a247258d7d059e00dc15888ec8087000c39a804280cf000c3554053800a000c39a86af0caa398c021c2c100571ba44a34015802a3542013c0030d5d005600280030d5e11f424086ab002a1b9c37580a1031e3bdc40280430b9607e400284630006082c0c7806b0eb248ec35786370dd21b9c0df8e4f1bc20b3c20c8257012e019c153928b09a100560d584d9000a118c00186e70dd607cc35786ab090206b405080270056063c09a8329002a03fc402818101a100560f0847f030100160c2800502ce35442368edc800b35440c2816719b63b7437486eb002a06ac0018ef701a6170435580e318ce3bac01683f3098e38b40018e8d0416014c0d5827b051a00143ac87611d861e143a587e505e6128c117874f0cc60a7c73840e39c5a000c74681ab0dd21bac1fe84b9009e36040718db50fca06943ef8ec281a71bac1438ef680cf034c03341bf80063a320dcc6190cc106b626d8830835706ac00186ab0d5e1ba439a81ad0372063c30d8e630582251a0dcc1b90dce2c5a0dcc6eb15d2000c35786e903721b9c33081bf0c46000c35786370dd629f43828879102e1aac39a834104922a6c8c182c1081e094c25d41bf8dd22c2a0dcc0030d561abc31b86e90d2e1a7432a869f02ce2c2c37386eb03722b9c47a8b130c8a0d042ca8fa113c906e63758ae9046a2c520d6c0030d561abc0d6861b031e2bd20d6caf500061cd40c78e6305821ba410641ab8a72170c0bb41918a7e00d20c7c18f04f634d20c7c0031a7a09c471e4079800601e46b982a91add010e01b80431a9106161ed835f0ff612ea028c06300a1000e3748003128d060636386cf1ac905de37486e70dd6201424482450c4e337a0b7c245157905a637486cf0e6a1b9c74e8eb110de11a2068ce311ca63b1c06882db045209c43d4889a82cf2b640b38245002232320b3d035006240cc6468167068242a44b58433052649c20b3cc9302d205bc819838902ce03d443c81770e29059e6498169191a067c0008bb10de61c1c43c87c702ce22ac7678b27168d05de648868b16a105be8198c8d001a121425481d882d305a46468c930a0e05dc0b4816f16a2291c0c0858f00c201ea0c0c169192605bc5a8838902ee291c64680f510f20cfc6388181185e25a44408773030a06262df924b115e04820c2cc8911b207da0c0c16902ee32343928181030a0e548f181d8830b05a488e8c8c83030d8c110895b223905de0b4816f09962d420b7c249191901b62ec806c82d317646cb8001006207620b3c23f15b102e62ca80b8829f09a40e3805c82470e541838944823f0c1c2b741039fea106c7f540f78a96053a078d1df0e7e0a248d540cd8e4246ca056c6f30dde422c5098bad011b152c35a408b939203d2042ca230d1627aa03ec31300fa01fe11f868b13c501f6019816d13e627c435f89fa80a30a7415080290fcd00460f482410022385432c8d011b8633d2008c48500da00343698d410d5e06042908bf70bae08b42c3801104d210b435782f51be22094028406d801a17ea034c6f51361004645880311be2004202ec00d17ee017412686650d59017613488b106d6003c02e800d00621ba41e0804121a2192420980691df6175c006826906d6434c0188c9300da07247af827908ee1e3c5808acd06f64072036c36b21a641fc184806d216101a61e080411d3e1e7c380840720fe34741e080410f3e434c578806880db09dc58b40698c0e435202ec00d14ea0d3c67a4051806205dc1008051031e1fbc4ec405182ee2b0a006c00d0722193403e874308560b5432d865904d200c4028800f06d6347402e85391cce151c46181b880bb00c4134864d0cb21214028800d05aa003c1c8807d0e8610ac1b5907f00da0dbc28f86e100ba176c36f806305a6196c034917103d6401482d833117c501b60e0837a80d3003c68e86e90e2622d430a82931f7901460188269090a00341c8836f00fa147c370805d05aa176c09286d30dbe19343a1842b0cb23a6c031865b0c6e01b48c784bd010a25d404d8d6700fe0d041ce83912442097429c816b07020b0417a80690e1621e43c6881700a230fc61281ad100e28ba034c341151224940d587950ed220643f883d1187e01a44038c5080ff01f428f800d07223a6c16a85db024a018c32687430856121425e809b0cb625d48c786e10cb200c40c881850576055435585fd011901f6006839106de3a6c16a8063090a0b4c32d86590c9a09a401886e90bf2107c2168431023e0c8402e807d10aa3ae407b89a901e20e141c3807f1cfe0a4c0b3407f870e003c1b58de30e26347483f852f111e1f741388b1680fb00c41348485001a0e441b78e9b0862107c190805d023e018c32d865900fa07ac149816080fb00c41348485001a0e441b78e9b0862107c190805d023e196c32c838b070e0ecc148807d06d60f8c0af407d8526488202ec3912022098c7218225037e0ef41c3400d8c9a01f402e8743015a01fc49c865b00ba00b4326844f0cb201f41d2803105261d0c056807f04d21a9420785dd005200942428637097e3ae404580c304c612ac0b08169001a0d2409a408b92ba0bd420783411ab6482c0fc808b1a3a29f48708c6081173fc40998c2507aa43843f68c9319d247f4661407f85860a3c355816f097d017603e84c30cb201f41d2865b0062) (ReplayFast.packedGroup 6 0x4c2a7886d03763b64261885509ee274a009cd2b00f61c842119185002629b4324906b0aae397410884b710aa138425d849b0aea1dc438b842316f60a6c3d38e3f0445004e0018d2b0132141c7c1800f020e001600280130d0628445e88bc7173e07f47f640998006108c2ab8e731cba044425b81190daa1b7c37180991d96076c3d384bb014e19f414a8e37176a205434040a781321e9c72e81190aae21f421184b702220d4473985b3014e38dc28981ad0931029e04c8e5d022204642d9868f084612ec256849b0f4e155c25b86df1d961b5437184e1020a21f41a88e7301ca399c04a8e3f0d02046c0a88139029618dc1ad884305de0edc65f824f129e332405480a7061a01ec97a83270d8202b40b78d18815b091c1d18ce4815306641228012814f01ec3e2877d235e220c2ba80f50c91026604c80a1884639cc2ab87a70606115204cc557084612dc371887d1cba0d44072809909761a0476981510272052c06280c30e62256c1e240998006108c2ab8351230a466c25b86e30dbe1b6c36a82610ae246f204bc4230d0101e67cc8639052e06cc3f2867280d710b40b3918f07b6036a02ec03f0e06059c0188079000201ac02e80f70682025c0cf8255123e0264195816c81331a2c5004097a47e426a035c03f0e06176404b8269001a053c8c388c506d60f04035878721a604dc8714097807e2bac0b3803f006201e407b80970c9a1c0c0008637015a1c1443c8817081e026403d80a71fca08fc5ae4099807e025c32685d90f0e103c2f586370e0601e400080310682059c07b806309663cdc25f88a90d4a25d41da8ef92186078c159891e812f34cc01f4079807e01dc01f80790e06000404b8c9b035241d204bc00f007e025c32691592265025e254803e80f300fc381805d001a06da01fc507004f009c62f8027001e059c03c8bdb000a2df419b80030de6198c0958f2110f221dc441803f047e1f6c3e8878301e20ce460b4079804e01e4049c00517b501e603c802718ea003a03cc02702ce01e40028a1101d22ee203ccc5f001e01e41c98091800636c203cc519025e003c331812b10f221dc44187c70fb61f443c18e49007e2f6c1e786f320de09bc0788c16804f251c252839f004e059c03c80910a9a2f6c53f8b0b0de60c443259137228a21e444087eb0ee63384173889f00f50246013839f1a0d01e61cf8df2804f009c001821d1d920c1c8df8d9b030e03ca013c395073e01bc0cf8bdb06221bcc8a28105004e1e4a037c00323a501ae31b8d3280cf12bc0b3404586ca073c1cb82cb008a05648f783ea80bf000c8df4015802a466a029c41502cd005600187291ea21cdc87f85cb115e0052028c231231d010e00684a8806f168c7338d69193500d60018f828057000c7a84027a27a467a002c329016a001462f40158bce00a400c8ea506ea0e6a002c0050c061bcc00a8879004d005619480b5002a29fc0028603001e1bcc3e387db1d9e04143c983af1cba04bc60b811d0336354a00ac329016a29fc002860316fa005404c802b10f2220c3e380cd0f06482415983d503f207f468392450b9500ae379802782c61c1a00ac329016a00140318c1715a62c2a002c329001e001431b8605065202d46894005865202d46898329001e21ac70f81050de602d438388810ee621e43f587db0f8e29fc3c99209065e397460b816705563384048854505ce491434b82ae8007019c00a80050006009c24686ae804f009c77b8035002a3aa4002815703c21222013cea9004e00140ae802a804f14e47548005106e05da00ac00500061cd418e80150dd21b9c26840159d5200140ab8ebd002a009c082803700863aa41b1800500de05140ae84dd0dd61b1c36787e506c20bc406381ef24ca30942e5898700063b1c74883cd1c61010e002806f1d5205140ae80030e6a1b9c4778ebd034500de3748037033e1a5c08e4037804e059c01b8ea9000a000c37486e702ba3a44786866112ea180c30d8d850016394a01bc5450069009e75480050dd6009c0b3815d02a236ec2e580f6804f009c75480511b761bac2e583d2804f00142468026805705446dd40159d5200140ae8ea900a200ac00a803700863bdc3758505251e32c2021c0510dd60f4c6dd40378dd6010c9478cb1006e06446d5405182a2001201bc005000600da021c00500063b5401bc48b0d5d00ae00a86eb1d52059c07b8ef702ba001200acea9000a05742e2400580561b3400a81ab00061aac26e800503c2169a015c6cd005600542b381ab00061aac26e80ee802b010c00186ab000a005436586c700a618c40d58037096618aa01bc02b00061aac00280150d961b1c029863104a6010c24d868f0d5e18dc0d586e90e6a1b340289247006e1704248840f09720b140c78079152e373c54c40518356000c35584dd00a6166436386cf0e6a1b9c054895907da07cc1b0836b02d1010e0d580030d5613742d280ef006f0784002402b835600ac2bf81ef0006017a015c4bb004e014c0218005002a1b2c36386310356000c35584dd05be000c0028d5100a6063c00a846300a23a1472382cf006e23b4153802a80a3000c0028663035607bc02186ab11e20bb426e8d510416121c36586cd00d62b142e582070e9e024c028406b80a6063c00284630356025c01b83f9098e01ac3ac8785025a1594253409780a6)))) (q (q (ReplayFast.packedGroup 6 0xcc007826901ea21e43e3804b0682067c381803f20d6059c1aa816d0e3e01a4028871514ea2d748d4807c80d30794007405180e61c5201fc70302e5003e019803f00d601440008079001a12a4025806b00a2003c6098a271b4e2ffa007c0330002012c01f806b00a201e4006800f01ea220c3c188790f8e067c835816700d246a40eb8c3f03fa2fba034c033000200fc035805100f2003400780f510f21f1c2fd85cd14ea4bd443b834714aa01a45314079801e03d48358167074a01cc11f8a0110f21f1c8d48b5c80e7067c042808d165a1a2c5fd405180d600fc01980511162003c07a8879102e41ac031816700f6152c403810b00fe2802028c033116201ac01f800f01ea220c3c1804b0002014461f8cb100e607f49768b5c80e727c43458a5280d7069c019403f801e03d443c803f013e1c540318faa807f00cc025800f01ea21e43e3887b0682326c0288105061a08ec01f807a80bb02cc394810e809700c4019403f806600142798da9085a14d40354033806e012c0cf801714fe00fc65c80330d6900fe025803f0066154c02e855323c6172c75781570751017600b8a7f1a2e067c1ca8391001e305c0198ce10e16271443c8877020a1fac6dc851b00f6260c04f84e102e215e433480fc807f00cc00b8a7f00ba341c002803f00e607e40fe8c5f06c6256a039c017033e341c38588810ee617ba02ec0171be5012e02f80370096047c0198017033e305c2418c5e8097129400740378002005c6b6400180f2012c2d88037000205d40cf8437162a2a6c4f3868b06e2440443c86f301ea2ac2000c08100ba176438180011b2e01ca040c8e100b901e601b88b100b900de02e8079006e2afa03cc1a700e7012c4f38da715d1017600b8b0a8097005c585803116050076835805c802f447401580170176059c28380f510ee207c43c88590f8e211402d911d054e007403c872f0822092c02585d11d82103c2e98073010236cc0608cd50066041424d83270d6e0c54075805500b214dc497408180e6012c28380f510f2216403c872f0ba2447402d88451d82103c2e980bb02ce403412584110f8e0a9c50d892b11720cea039c04b0a0e03d443c805b108a3b0420780bb02ce4034122801d0f8e4bd40828db315d1012e03c850701ea21e4122872d002e1f6c3e3911d009604ac28380f510f21f1c03992f5020a016c422801700f21cbc00e8197011e1bfc68d4073803a4474283805b01ea21e442287c70fb6005c03c872f0096334c05d81670bd21c0c49e88391806020460c80730d35020627987270dfe02a46f6808e8097012c069407980f2005c7d54079802e141c07a887900f21c543448c1e80f3141c07a88790432091400b8b14803b005c05d81670a0e03d443b807b003a01e4040808301fa17b470c4083848a2bd2040c50701ea21e43e38079048a1f6c88e804b00f6005c43b858f010203f428380f510f21f6c3e3911d0096298a040c07b0b1e17444f14079848a4474283805b01ea21e400b8079003a020c55d86890101020e03d858f13a10206045850680f3027442284c3081e3b040694075889e0f6c9334017823202ec2f4870300ea005c03c82050d5d01e6381911d017601d408c80170bd20a540688081096612c470b8ded013612e422840178e0617a488e80bb018a141c08d87251d7a005c71f92670bbe0aec14a84b109d205f200bd11d0a0e02ec184807902ce016c2f487030cc222fc04190ed081e4a8400b8245067a01ec2d281550fae040c2338325011213ac57a40c59d7a062203ac1190e4a02ec28380f510f2205c88e85e90e06041c18484cb00f201d475e809900c216fc09082bf0fe6130c76f840f0a7209147f240799f32203414b81b300f2179440d84ad0d32137a03ac3410176059c07b8507223a005c086809e802f1c94259811d0f6a499c0628017078e01d2083c0bb223a17a43818106821b141c07a8879102e09142fa8fe4820f16fc24a40d1a0a61aba05dc0bb0e4a043205dc0bb000a141c07a8879108a21ec02d911d048a10dc09586891d821b2420782cd020e0342095cae5067e278a086c0bb000a141c07a911d048a02641c8850115d221e42f4833f147d02ee88e82c7223a001428380f510f202741cc88830f06205c0828e0105ea02ec0fc8217042a0f541a08c49251a30fa069c24515750316392810d1dc6491c6c484c9057a15f48e386d3018a034c1b0411d852a218a08dcc752239046639280a72239041e26182bf03cd03fe294807a81fb1bc44cf408f89e63a9c6d980470f72103c5b3808f0bed03e629e816681e303c415b81ae81e31cbc15a8e070ed21fc407e83d4802b154c00a408f8b9a023a077c729014d013e28a804e81d3059c2af896324963b7c4df80f881cb279c10184e315e9038e09f849102cd036e03d8727093d012e02592f48007000c19140d3800608ca068c0031ba5033600182e2818f000c47f40b5800615ea056c003244502a60018242814f000c8bb40a18006395204cc0030e6d025e00186e4800b352c8b980050aae1e9c0508e370f5e025a009c3131841001604c8d2b06e6108c8c282110e860c5c2ab84b709c245cc00984bb0936029c03780a90a0e0012054c3c10b4a01ec53680411a32405c2fa90fa814f108c25d87a71a56155c25b887d1da61b6c8f182bf1f61004e02f8d2b0846) (q (ReplayFast.packedGroup 6 0x19c00081f500be08fc6bb820d000e00fc78e8357027a2c8a01fc05f007d019e03381268027004c00b805f02fd015e8c1876700a6277a022c31306222e5a00bc001072e01a481d84a520c601141b68215022a0fc400082e506d2073c1a591ef002e015c0af40698002418c32f80010da2411a033d1a50001015e00083d9201e208c213876f00ae015476b85a880bf02dc000405b889e019a02bc1ed0362077a025cf5f219e031c05f90cb23d64322021c0010ca6112201cc40d000100de0a880568067197c0004031a22a447c0638f78804f00042c386fb00ad00560088001802a009c0218000805f0f6c007401d893616ec047400f801a03fa000c02f001e0074034834100021c8c38b876d00e6460c29d806a801f003c02f8076805f00c4013c0bb048a01f200ec00f003a103c791401d801e103c04d81650a41003e007801580f208fc03e400f80d200ac04580150002003c3648819003a012c3d08080803b000400e400f80560004007801d811a03ba007cc13006202ec12280388003000405d868d00f200ac03b800101761a2400e87250e5616fc04c809d011201cc034831309c61b148d44001801e00743458001090a01e2000c069006201ac018802700e61cbc29d806909c6000401b810b243a01da013c00f003a1a2c0158078801f00c4470856312ba2ebc0368027001e01d4017805b14ea257404e8093012e027c019810b03160a14041402f8bb2023c2c1829b10ae1c9404c837f018a10c4017405b81aa0a6488c402780d201b40188baf11c225742ec805b0102009c7c8851080b71cbc2718001011a487402d823f0071000600080638a163aec18640338e5e1cac03f8033004e312408580c0805f021403d8063005d03b6491807a818b023c25d408d81da01a2028cf291fea03147f5404b8096042c0284085810a023403d40ef802a3a1a076c10b006d004e0fa80130062026a075caa50c7a2f1a072c00d0a350356035859b00e5034e21f816681a310e40b340c788da059a062c46f02cd02fe2398166817b11ac0b340a988ea059a053c46502cd028e2388166812f110c0b340958a82059a048c565032901ee2b3807a811f12cc03d408d896a01ea042c4f900f5018e27d807a80ab1c9c03d404f87fe013a020c3fb06b100d602a80be802b02340488553011e01ec77f87271d4e018401a84f3015200545f2800510fa26148ba81670082052c2e540618aa6466a01ac061013600c40464015806a018c03d858f010a024400a808c80c300ac030807b011f163c01b4061813a02340488133000a023c0308097003a059c04e8031024202ec67a868f0d4a32a40f38850812301a42ca8036811f030c39d4041878201041d5408d80d6164c01b406f95d203945584057867a059a026c6ab09b6038a009c3071d1e004c05386ab009a48dc04a87e501e6170c1ee8159014501363e48013802609641838269009a0234037404d80ae004c1ca830704d2013401682c10d561abc01a86c2811b015c009856280df1aac35781b901c5015e44f805700de1694046839523c60d8c759406f8246015e44f839500de478c0488035003a004c3e4834b00f60e5418383cb054e48dc21380bd12ea3b4c051833505f20e9c1ee82cf00ae12749518281020101be44f807b00260e54183826900de1aac35782f31026198434e803501324b8c1a592371dae25d42d4406f87d2366c1ca814d02b60b22009c01300de0072009c4a5018e030c1838fb10d561374009806301d9004e13480bb0eca0014062809d0ba21c7c099808f0d0e03bc00940c7860e1aac062866305be064a062c65523b503060fe80f08003000465740bb80023462009c0010025027e000883a813b000468e409b8002134204bc0010261024e00085bc811f0004338408d80021922045c0011d6902260008e608083000402040858002232a041c001179102060008c0480ff000466b407d80022c5a03cc001170901de0008c2080e70004674406b8002343a034c0011985016e0008b3480a300045fe404b8002289201cc001157900de0008a88806700045b240278002298200ec0011a3d005e70980fb04b607c401c879a801f107c817400d89e601ea000c001001a132c007400d8002003c3818baf006d000600780170bb23dd400b8027001a005c0188017004e09a400081670c96003c00b81b7003a476443c881701ee0d04445840f0bb200cc658800102ce192c0078017036e00748ec88810ee621e440b80f7068217644458787081e1c0c0198563187e071488d404781aa042200bc017001e01bc0134017802e012c02d804714fe32e411e86b4808f012c07a88790f8e016c02884ff003a005c3818d1314fe305c62f8ce125ea0414002804702ce198422785450886438c88d815b248a07f48344051801e07fc013404b802e024a019c8690a1201ec27084c8804f00dc013823f0001009e018800f0bb23dd403b870306aa13c200ec01d14ea005c00787af004d007600e831b063200cc007403f800e042c38740338b7e38fc34b90a30d55007600787af001e084c39286ff018e00742ef809714ea00cc2ef86ff0d2e188473a87790d56062c27e82e10c5a130a019c00f04261c9437f80c70bbe3b2c00e809709ee1a5c31086ab0d220dd417084e8803b16fc007c00f074a00ca007c00f003a00ca007c001047e) (ReplayFast.packedGroup 6 0x45c00d8067003a053409d807102a2019417a80cd00823cc47a38f4d03fa282c767833110690106063827120aa42342da80412129012600d803d002205440aa802700ce007403880651eee013488680490a2a09ec13890c3019a424a026c01100360554207804c80f300f400d801102a20554013801d00e213fc8578f77009a012613d82712186424c332889900924a62026c03d002201dc00a804c80ef006c0a880e3007200fa026c03d003600440a880e30072112400d807102a201e4026802b00ed01e6027808d221a43e403c90af01050236027808d220a02fc7b5408d80f2014c03d403d811a01bc019803c811b0044045c1510035017602a8072800f001c02e4089800e04da000c2eb0001021e0bc8000810b001c4104083800e1b72040c0070ef501fe677800080fb001c41f407b800e04ba03cc0071dd101de0038e1480eb001c5834073a38a0002038c367000101be2b0800080db156c000406b8abe0002034c5870001019e386800080b71bf400040558df60002028c007187d013e00383c08093193c000404588b20002021c007173900f624c849707f600040da87b2803f050c00040118002002c32f8ff5003a004413f8f288023001c0088ff5003a09f47f08e15212e3af406f8bf304e63f5a008c0010022002c353801f069e136c7f98feb0a4615847f8401f80023fd400588dd0002001c0218cf521ae004400f800b00360d9c2b091c511223fc436b8fd7033a1ac429d803c808700040d0800a807b001c1e086dd1fcd004600e8ff5000209f47f0800b0022006c1b3856105d6339444c80eb04a23f5a00fc0010aaa002e000801b007a3fd43888149008601147f580c71e5209d44ba8935028a3f547c380af01663f04293800b01ca146c92581c309ee225c92a8ff31f9616d42c5400b8002006c01e8ff5029201147f580c71e52010c0a28fc104ea3f540e889751f0e0d9c49c8fe100b201247eb82cf04de002c00f898e8093000449a80b100920994135864f2531011602191eb000200f43298ff48087000400d803d1fea05243888fe9017e029c7948feb12ea10346ec84bc807b006c0218637007a0fec6c186a6807b18dc00d8feb00a202f401e40439fd202a40518f29007b05747f84023800e312200dc001225e0004008894700460a9c00d90b5007a3eb406782c300863d8c0a3815302b2406c7f1905d14d2021c194876b05d21d2c83f82cf02f5010e13d80ca807b0a9c4ba80011ec60a343b0874b04f60f5c8d2822f05f6429c1678e6320fd006e00d8fad00020afc7558822803700041538023007a469418483010086051c0a98159254a01c480d8fe320ba436400c801b01ce1efc133844f0ec641fc86e83f50281010e00080230ab23d8c06582ff20fe099c016929900b5008e000840d21d2008c02180451ec5010e00080230e36010c22780b31f99008e87490dd018e3d8c4ba8001000e43a405e90ed018e3d8c05390d9127242d4067801108b2008c49a82750dfa02c405780b320ba172c583826b0b5a04d486690eb20360a2c16884cd0a4a04a2022c0bf23d64362007c00100aa003c2cb800119de0074027800f002a0184072800d022203b425b8005011e45f448184b900aa019c17a8105003a001c0228327048a1f1c62f812f1065019e00080670df62024450802f004d019e05082c2805f000400383c10e1a41fc0528245025d005e424802e801f013c02a800f011e005a007c00f03f6087c0c140178002001c030887d002e208a030c5590001013e000800d23210076000801d0022251a00ec007159e013c581806913ce07f4033806115d22bd447d80010ab200148cd80950bce0a5400e858280d300046ed80678002018457480671a9a279a033c00700022c540088b0b0d1210dc0308ae9009e2c0c56787f9005633bc410406180020184085804f1606004457a921d157e018e015894680c32bd44f3804f1606138c29d801500c21c742808393013101865858063009e2c0c2c88e6f081e3c8c4a3404f800201842af804f0986103425d89751bb2038a030c00111f60632027c0011de6103c027906100dd013e0008007159e3bcc5588005212210b457a802313ce2c2c1248a9b00562afc1e0882100ce04140278ecf1c8201840b581710d1201ec0478b1480cf00048cf80e51dbe13842c78171012215442bb904d0a4a4002030c001043e001447d8061003201c42af87cb0e8a01a42c7800d096e103c0338ec10bee447458a85cd011e0a542c140698002087c00288fb00c20064038855f01d21f2c3a2919d081e1ae4033c637004d018e000868d0d122a6c6ed8b1480bf341c1228b0280af2c0c0008011048a341a01fd1eb1631005e092839a80272ba40008011048a32e2003c00106d2001c57a800700be2ba40008013000e017c0fa83411e2a005c01f801100ad00fe0318007002e20743be920913cd004e0008063000e017c0fa8341039e14e4009803e80c70004003805f03ea0d040e7853900ce01a40098cb1154e138c09e806280d3019c0038ab1000201a4003813d002e01ac4f391a9157d01ae003805f15d101a60008017000e017c0fa83411e2a1f343b6801515d2015e00081cf0a72015a033c001000e017c78a8017039e14e44ec8adb154a04f455a851100a60054577403fa0b232c2003c001002200041228f15002e))) (q (ReplayFast.packedGroup 5 0x14ec670400f8006002465c80250016036c5ed82850622041426580030dee32e427287210682345c2ea86931dde1dc43ec400d8006004c085801d0016002400a802517b61bdc12882f7005601ea005c015128d0026122801c800f000c0094005800633941a38f1c8007000c00a80628007009400280270005001601785b1000602040058005011202540308019007e039414c803d2231000e0028061000601a436a80550036146a001c02f0b62013c0068003000e0a647e24007809e039400b808b0011000e007802f010200342d882990b36004400192a10156001c1bb4003805e020404a859b0b620a6400680111e16008c027816110ce030c0014011805e020404a8f0b004600a404585151efa021472d80ad019a09ec30f8010801b00bc2d8804f096e003414c8fc5010202542cd911e805f00bc00a807b048a0212017c031004f013c030800b005e00fc01380088063492c02b402f803237aa00dc037003500b61f0801a805304ec00d402782ae006a012c0710035008e033801a8033053400d401184be210441e8f728017006c0ad80388007000c0048031007a0202004cf6b21fa031c8824007805a02c405980070022005401c845b001601d4135802702a2051400c843b0046172c00440198022006401c80b301be009c0a28151001601d4016845b01ae001c0578029004a146c92580e5038616b492a8685097e1aac12982a300fa0f7c7e28a58804f00e400880df0162002c13580d7008a1b5c36984bf0d56094c11c400b80b601c402240098022035c00380c9044e002c004906d201241547cf9065004e077407382db0076044c06880348013004406b80df00123e8c7db8fa91f120cc41e68051215e010a004c00b0032001c0d28009004e444c71180d300b2011a013c0f9012a32c2004c01101be074c1be8009205a405485783cd00a1008e88290fd014e43e2008c039016600b422d8011002a4a64071401180fe02bc0148135000e05840828010800f00b40599175000e0374013400781ba038c00380152531001e00a803901b2001c07080b3016200a48f184bf0d561a8c33e808f0046146c36a804500e200ba01ec59b00ad00be01c802901b2001c8f184bf016202cc07086ab0d4619f404780230a3609ac8bd4023815e037407080b1029a06f402292550dae016c3cd838d04d600bc042804a8023006c008814d02aa172c00a805f00f2008c01e8049012a327a011c049007a006c008815102aa009c03b80110a2a00f404a80230036019c00e814d00e205440268065018e09ec02090bb0c3e09b2032c0651e8e3d6c13783cd1e9a02d47b5404d8022145401e80950046) (q (ReplayFast.packedGroup 3 0x2c00080031a1601b401989928003000400180150016017468940018006002c002802500de00045ef4005800600cc00f80030016001c03986d1000a127c1248b7e800700540048e59001a00e40168002801b002c0048d128007003453f802500060034009810b0b2a002c0078bdb24121f343b6850b09c63382007c5390072344a006c00d0006002c0128236801b00e40358003002600e429c808700a60914006800f13c617c405c400f8006014c1a080390a721c7c34480b9111239ba006c003068200844f1862906220094556400b802a003c006800b0012072c53f400f801a002453f80091a0e000c0048cb9001e) (ReplayFast.packedGroup 0 0x300ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39273 : (runProg 6 (evenMask 217) (s39273,get4 s39273 0) p39273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h40 h63 h64 h76 h84 h90 h102 h104 h107 h110 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39273 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7179,(R u1 Z5 1)⟩,⟨(R Z779 u12 12),(R (R Z4936 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5551 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2612 u82 82) u118 118),(R Z6256 u28 28),(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R Z7593 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z989,Z5047,Z989,Z989⟩,⟨Z1852,Z5687,Z1852,Z1852⟩,⟨(R Z2766 u118 118),(R Z6496 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u65 Z431 65),Z4199,Z7779,(R u65 Z431 65)⟩,⟨(R u120 Z1212 120),(R Z5176 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2140,Z5838,Z2140,Z2140⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6682 u40 40) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z629,(R Z4590 u107 107),Z629,Z629⟩,⟨Z1487,Z5308,Z1487,Z1487⟩,⟨Z2339,(R (R Z6082 u40 40) u104 104),Z2339,Z2339⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7258,(R u65 Z27 65)⟩,⟨(R u76 Z803 76),Z4973,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,(R (R Z5586 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2651,(R Z6312 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),(R Z4050 u84 84),(R Z7643 u28 28),(R u7 Z304 7)⟩,⟨Z1073,(R Z5090 u84 84),Z1073,Z1073⟩,⟨(R Z1893 u38 38),Z5761,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2863,(R Z6538 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z509,Z4347,(R (R Z7844 u40 40) u104 104),Z509⟩,⟨(R u121 Z1280 121),Z5215,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u110 110),(R Z5915 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6726 u40 40) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z657,Z4643,Z657,Z657⟩,⟨Z1555,Z5438,Z1555,Z1555⟩,⟨Z2429,Z6128,Z2429,Z2429⟩,⟨Z3472,Z6942,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7332,(R u1 Z44 1)⟩,⟨(R u18 Z877 18),Z4995,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1771,(R Z5617 u107 107),Z1771,Z1771⟩,⟨Z2675,(R Z6410 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z330 71),Z4099,(R (R Z7718 u40 40) u104 104),(R u71 Z330 71)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z5117 u84 84),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z5785 u63 63) u127 127),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2946 57),Z6580,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4419 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1370,Z5243,Z1370,Z1370⟩,⟨Z2247,(R Z5990 u28 28),Z2247,Z2247⟩,⟨Z3321,Z6782,Z3321,Z3321⟩⟩,⟨⟨Z695,(R (R Z4707 u63 63) u127 127),Z695,Z695⟩,⟨(R Z1601 u127 127),(R (R Z5472 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2487,Z6168,Z2487,Z2487⟩,⟨Z3548,(R (R Z7048 u40 40) u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R (R Z7456 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z5027 u107 107),Z958,Z958⟩,⟨(R Z1817 u107 107),(R (R Z5646 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2716 u84 84),Z6452,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4154 u84 84) u107 107),(R Z7751 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R Z5151 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6638,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4498,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,(R Z5278 u107 107),Z1393,Z1393⟩,⟨(R u76 Z2288 76),Z6028,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3357,(R Z6841 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R Z4916 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R (R Z5505 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u121 Z2547 121),(R (R Z6214 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,(R (R Z7123 u40 40) u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,(R (R Z7197 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z787,Z4956,Z787,Z787⟩,⟨(R u65 Z1703 65),Z5562,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6268,Z2623,Z2623⟩⟩,⟨⟨(R Z269 u38 38),Z3873,(R (R Z7607 u40 40) u104 104),(R Z269 u38 38)⟩,⟨Z1046,(R (R Z5056 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1859,(R (R Z5692 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u62 Z2777 62),Z6510,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u26 Z450 26),Z4223,Z7791,(R u26 Z450 26)⟩,⟨(R u120 Z1224 120),(R Z5181 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2157 u58 58),Z5845,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6690,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z638,(R Z4599 u107 107),Z638,Z638⟩,⟨Z1497,Z5421,Z1497,Z1497⟩,⟨(R Z2346 u110 110),Z6096,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3441,(R (R Z6912 u40 40) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R (R Z7273 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u18 (R u1 Z814 1) 18),Z4979,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1752,Z5591,Z1752,Z1752⟩,⟨Z2658,Z6324,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z317 7),Z4061,(R Z7648 u28 28),(R u7 Z317 7)⟩,⟨(R u18 Z1077 18),(R Z5096 u84 84),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u102 Z1898 102),Z5768,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R (R Z6550 u28 28) u40 40) u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4375,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1341,(R (R Z5221 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2202,Z5962,Z2202,Z2202⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6743 u40 40) u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z675 u30 30),Z4650,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1574,(R Z5445 u107 107),Z1574,Z1574⟩,⟨(R (R Z2450 u107 107) u127 127),Z6136,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3498,(R (R Z6987 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R (R (R Z7357 u28 28) u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z5012 u107 107),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1787,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1787,Z1787⟩,⟨Z2682,Z6424,Z2682,Z2682⟩⟩,⟨⟨Z334,Z4115,(R Z7733 u28 28),Z334⟩,⟨(R (R Z1128 u82 82) u118 118),(R Z5122 u84 84),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u7 Z1992 7),(R Z5791 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6592,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4434 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1375,Z5250,Z1375,Z1375⟩,⟨Z2254,Z5998,Z2254,Z2254⟩,⟨Z3325,(R Z6808 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4720 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1605 u127 127),(R Z5479 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6182,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3566,Z7062,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3830,Z7472,(R Z163 u12 12)⟩,⟨(R Z967 u84 84),Z5031,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,Z5665,Z1822,Z1822⟩,⟨Z2725,Z6464,Z2725,Z2725⟩⟩,⟨⟨(R u1 Z392 1),(R Z4166 u84 84),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6652,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4512 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1439 76),Z5285,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2299,Z6044,Z2299,Z2299⟩,⟨Z3376,(R Z6847 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),Z4922,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u128 128),Z5514,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2560,Z6222,Z2560,Z2560⟩,⟨Z3613,(R (R Z7147 u40 40) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R Z7238 u28 28),(R u1 Z18 1)⟩,⟨Z794,Z4960,Z794,Z794⟩,⟨Z1715,Z5568,Z1715,Z1715⟩,⟨Z2637,Z6278,Z2637,Z2637⟩⟩,⟨⟨Z287,Z3877,(R (R Z7618 u40 40) u104 104),Z287⟩,⟨Z1051,(R Z5061 u84 84),Z1051,Z1051⟩,⟨(R Z1866 u104 104),(R (R Z5704 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2837,Z6518,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z470 76),Z4239,(R (R Z7810 u40 40) u104 104),(R u76 Z470 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2162 u58 58),Z5855,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3117,Z6704,Z3117,Z3117⟩⟩,⟨⟨Z647,(R Z4614 u107 107),Z647,Z647⟩,⟨(R u126 Z1535 126),Z5425,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2360 62),Z6106,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3451,Z6925,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3742,Z7294,Z35⟩,⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1757 102),(R Z5608 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2663,Z6334,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z321 71),Z4082,(R Z7688 u28 28),(R u71 Z321 71)⟩,⟨(R u18 Z1088 18),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u102 Z1903 102),(R (R Z5773 u63 63) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2938 57),(R Z6558 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4387 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,Z5229,Z1358,Z1358⟩,⟨Z2209,Z5970,Z2209,Z2209⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z6759 u40 40) u104 104),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z679,Z4666,Z679,Z679⟩,⟨Z1580,(R (R Z5453 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2454,Z6144,Z2454,Z2454⟩,⟨Z3505,(R (R Z7017 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3786,(R (R Z7388 u40 40) u104 104),Z88⟩,⟨Z926,Z5016,Z926,Z926⟩,⟨Z1791,Z5630,Z1791,Z1791⟩,⟨Z2695,(R (R Z6432 u40 40) u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z339 7),(R Z4130 u84 84),(R Z7738 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5131 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5796 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R (R Z6610 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4462,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1384,(R (R Z5257 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2280,(R (R Z6010 u40 40) u104 104),Z2280,Z2280⟩,⟨Z3333,Z6816,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),(R Z4907 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6194 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7073,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3840,(R (R Z7481 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R u18 Z973 18),Z5036,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1832,(R (R Z5671 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2735,(R (R Z6474 u40 40) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u84 84),(R Z7763 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2105,(R (R Z5822 u63 63) u127 127),Z2105,Z2105⟩,⟨(R u57 Z3021 57),Z6664,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,Z4566,Z609,Z609⟩,⟨Z1461,Z5292,Z1461,Z1461⟩,⟨Z2308,Z6056,Z2308,Z2308⟩,⟨Z3385,Z6865,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4927,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u128 128),Z5527,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u18 Z2573 18),Z6232,(R u18 Z2573 18),(R u18 Z2573 18)⟩,⟨Z3618,(R (R Z7163 u40 40) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7245,(R u65 Z22 65)⟩,⟨Z798,Z4966,Z798,Z798⟩,⟨(R u102 Z1739 102),Z5577,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2645,Z6300,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z291 102),(R Z3903 u84 84),Z7627,(R u102 Z291 102)⟩,⟨Z1064,(R Z5069 u84 84),Z1064,Z1064⟩,⟨(R Z1870 u104 104),(R Z5755 u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2854 120),Z6528,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u76 Z481 76),Z4322,Z7827,(R u76 Z481 76)⟩,⟨(R u121 Z1274 121),Z5208,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u110 110),(R (R Z5862 u63 63) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3121,Z6715,Z3121,Z3121⟩⟩,⟨⟨Z652,Z4623,Z652,Z652⟩,⟨(R u126 Z1546 126),Z5431,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨Z3458,Z6933,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R (R Z7302 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R Z859 u82 82),Z4989,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1766,Z5612,Z1766,Z1766⟩,⟨Z2668,Z6348,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z326 71),(R Z4088 u107 107),(R (R Z7707 u40 40) u104 104),(R u71 Z326 71)⟩,⟨Z1104,(R Z5109 u84 84),Z1104,Z1104⟩,⟨(R u102 Z1957 102),(R (R Z5778 u63 63) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2942 57),(R Z6566 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4405,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1364 u28 28),Z5235,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨Z3317,Z6767,Z3317,Z3317⟩⟩,⟨⟨Z686,Z4687,Z686,Z686⟩,⟨Z1585,Z5467,Z1585,Z1585⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z6152 u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3525,(R (R Z7028 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R (R Z7439 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z5022 u107 107),Z940,Z940⟩,⟨(R Z1813 u107 107),Z5636,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2703 120),Z6440,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4138 u84 84),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z6620,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4478 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1389,Z5273,Z1389,Z1389⟩,⟨(R u76 Z2284 76),Z6018,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3351,Z6832,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4912 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,Z5495,Z1634,Z1634⟩,⟨(R u121 Z2538 121),Z6204,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,Z7105,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R (R Z7583 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z980,(R (R Z5041 u63 63) u127 127),Z980,Z980⟩,⟨(R Z1839 u40 40),(R Z5678 u107 107),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2744,Z6486,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7771 u40 40) u104 104),(R u65 Z424 65)⟩,⟨Z1203,(R Z5166 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2126 121),Z5828,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R (R Z6675 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z623,Z4575,Z623,Z623⟩,⟨Z1476,Z5299,Z1476,Z1476⟩,⟨Z2320,Z6072,Z2320,Z2320⟩,⟨Z3413,(R (R Z6875 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z758,Z4931,Z758,Z758⟩,⟨(R u1 Z1672 1),Z5546,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z6244,Z2589,Z2589⟩,⟨Z3641,Z7170,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R (R Z7183 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),Z4952,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5555 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6260,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R Z7594 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R (R Z5050 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1853,Z5688,Z1853,Z1853⟩,⟨(R Z2767 u118 118),Z6500,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z436,Z4206,Z7780,Z436⟩,⟨(R u120 Z1217 120),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2141,Z5839,Z2141,Z2141⟩,⟨Z3071,(R (R Z6684 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z631,(R Z4594 u107 107),Z631,Z631⟩,⟨Z1490,(R (R Z5309 u63 63) u127 127),Z1490,Z1490⟩,⟨(R Z2342 u110 110),(R (R Z6084 u40 40) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7261,(R u65 Z28 65)⟩,⟨Z804,Z4975,Z804,Z804⟩,⟨(R u102 Z1749 102),Z5588,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2652,Z6314,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z4053,(R Z7644 u28 28),(R u7 Z306 7)⟩,⟨Z1074,(R Z5092 u84 84),Z1074,Z1074⟩,⟨(R Z1894 u38 38),Z5762,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2877 u127 127),(R Z6542 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z512,Z4350,(R (R Z7845 u40 40) u104 104),Z512⟩,⟨(R Z1282 u90 90),Z5216,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2194,Z5956,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6732,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z659,(R (R Z4646 u63 63) u127 127),Z659,Z659⟩,⟨Z1556,Z5441,Z1556,Z1556⟩,⟨Z2431,(R Z6130 u28 28),Z2431,Z2431⟩,⟨Z3488,(R (R Z6966 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3764,(R Z7333 u28 28),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u26 (R u18 Z878 18) 26),Z4997,(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨Z1773,(R Z5618 u107 107),Z1773,Z1773⟩,⟨Z2676,(R Z6412 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z331 71),Z4102,(R (R Z7723 u40 40) u104 104),(R u71 Z331 71)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5118 u84 84) u107 107),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R Z5788 u63 63) u127 127),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R (R Z6582 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4422,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1372,Z5245,Z1372,Z1372⟩,⟨Z2248,(R Z5992 u28 28),Z2248,Z2248⟩,⟨Z3322,(R Z6783 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z700 u110 110),Z4715,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1602 u127 127),(R Z5473 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6172,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3550,Z7055,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3820,(R (R Z7463 u40 40) u104 104),Z141⟩,⟨Z961,(R (R (R Z5028 u63 63) u107 107) u127 127),Z961,Z961⟩,⟨Z1818,(R (R Z5649 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2719,(R Z6456 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4156 u84 84) u107 107),(R Z7752 u28 28),(R Z386 u104 104)⟩,⟨(R u71 Z1161 71),(R Z5152 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z5809 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6642,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4506,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),(R Z5279 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2289 u107 107),Z6032,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R Z4917 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1644,(R (R Z5508 u63 63) u127 127),Z1644,Z1644⟩,⟨(R u121 Z2548 121),(R (R Z6216 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R (R Z7222 u40 40) u104 104),(R u1 Z15 1)⟩,⟨Z788,(R Z4957 u107 107),Z788,Z788⟩,⟨(R u65 Z1704 65),(R (R Z5565 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6272,Z2632,Z2632⟩⟩,⟨⟨(R Z270 u38 38),Z3874,Z7608,(R Z270 u38 38)⟩,⟨Z1047,(R Z5058 u84 84),Z1047,Z1047⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨(R u62 Z2781 62),Z6512,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u26 Z459 26),Z4225,(R (R Z7798 u40 40) u104 104),(R u26 Z459 26)⟩,⟨(R u120 Z1228 120),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2159 u58 58),(R (R Z5846 u63 63) u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6692,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z641,(R Z4600 u107 107),Z641,Z641⟩,⟨Z1498,(R Z5422 u107 107),Z1498,Z1498⟩,⟨(R u62 Z2351 62),Z6100,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z6919,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7275,(R u65 Z32 65)⟩,⟨(R u18 (R u1 Z817 1) 18),Z4981,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1753,Z5592,Z1753,Z1753⟩,⟨Z2660,Z6328,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z318 71),Z4062,Z7659,(R u71 Z318 71)⟩,⟨Z1079,(R Z5097 u84 84),Z1079,Z1079⟩,⟨(R u102 Z1899 102),Z5769,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R (R Z6552 u28 28) u40 40) u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4381,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1352,Z5222,Z1352,Z1352⟩,⟨Z2204,Z5964,Z2204,Z2204⟩,⟨(R u62 Z3181 62),Z6745,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z676 u30 30),Z4651,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1577 u63 63),Z5447,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2451 u127 127),Z6138,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3500,Z6988,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R Z7359 u28 28),(R u65 Z66 65)⟩,⟨(R u26 (R u18 Z884 18) 26),Z5013,(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,⟨Z1788,Z5626,Z1788,Z1788⟩,⟨Z2686,Z6426,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z335 7),Z4116,(R Z7734 u28 28),(R u7 Z335 7)⟩,⟨Z1129,(R Z5123 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z5792 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6594,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4446,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1376,Z5251,Z1376,Z1376⟩,⟨Z2256,Z6002,Z2256,Z2256⟩,⟨Z3326,Z6811,Z3326,Z3326⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4731 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1606,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6184,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3568,(R (R Z7063 u40 40) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z164,Z3833,(R (R Z7474 u40 40) u104 104),Z164⟩,⟨(R Z968 u84 84),Z5032,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1826,Z5666,Z1826,Z1826⟩,⟨Z2729,Z6466,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z396 1),(R Z4167 u84 84),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z5817,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6654 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,(R Z4554 u107 107),Z599,Z599⟩,⟨(R (R Z1442 u84 84) u90 90),Z5286,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2300,Z6050,Z2300,Z2300⟩,⟨Z3378,(R (R Z6851 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4923,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u128 128),Z5517,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2566,Z6224,Z2566,Z2566⟩,⟨Z3614,(R (R Z7153 u40 40) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,Z7241,(R u65 Z19 65)⟩,⟨(R u76 Z795 76),Z4961,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1720,(R (R Z5571 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2638,Z6284,Z2638,Z2638⟩⟩,⟨⟨(R u102 Z288 102),Z3878,(R (R Z7623 u40 40) u104 104),(R u102 Z288 102)⟩,⟨Z1054,(R Z5063 u84 84),Z1054,Z1054⟩,⟨(R Z1867 u104 104),(R (R Z5707 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2848 u56 56),Z6520,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z473,Z4246,(R (R Z7823 u40 40) u104 104),Z473⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5188 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2166,(R (R Z5856 u63 63) u127 127),Z2166,Z2166⟩,⟨(R Z3118 u128 128),Z6708,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z649,(R (R (R Z4618 u63 63) u107 107) u127 127),Z649,Z649⟩,⟨(R u126 Z1536 126),Z5426,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2364 62),Z6108,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R (R Z6927 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,Z7295,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4985,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5609,Z1758,Z1758⟩,⟨Z2664,Z6336,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z322 71),Z4083,(R Z7690 u28 28),(R u71 Z322 71)⟩,⟨(R u18 Z1089 18),(R Z5105 u84 84),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u102 Z1905 102),Z5774,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2939 57),(R Z6560 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4391,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨Z2210,Z5972,Z2210,Z2210⟩,⟨(R u126 Z3199 126),Z6760,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z680,(R (R Z4670 u63 63) u127 127),Z680,Z680⟩,⟨Z1581,(R Z5464 u107 107),Z1581,Z1581⟩,⟨Z2455,Z6148,Z2455,Z2455⟩,⟨Z3519,Z7019,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z7412,(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z5017,Z928,Z928⟩,⟨Z1792,(R (R Z5631 u63 63) u127 127),Z1792,Z1792⟩,⟨(R u120 Z2697 120),Z6434,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4131 u84 84),(R Z7739 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5132 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z5797 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R (R Z6612 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4467 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1385,Z5269,Z1385,Z1385⟩,⟨(R u76 Z2281 76),(R (R Z6012 u40 40) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3337,(R Z6819 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),(R Z4908 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5489,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R Z6196 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,Z7075,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z194,Z3841,Z7574,Z194⟩,⟨(R u18 Z974 18),Z5037,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1833,(R Z5673 u107 107),Z1833,Z1833⟩,⟨Z2738,(R (R Z6476 u40 40) u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),(R Z4183 u84 84),(R Z7764 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z5824,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6668,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z618,Z4567,Z618,Z618⟩,⟨(R Z1469 u30 30),Z5294,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z6058,Z2310,Z2310⟩,⟨Z3386,Z6866,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),(R Z4928 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5528,Z1659,Z1659⟩,⟨(R u18 Z2576 18),Z6234,(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3619,(R (R Z7164 u40 40) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R (R (R Z7252 u28 28) u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z799,Z4969,Z799,Z799⟩,⟨Z1740,(R (R Z5580 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2646,Z6304,Z2646,Z2646⟩⟩,⟨⟨(R u102 Z292 102),Z3918,Z7628,(R u102 Z292 102)⟩,⟨Z1067,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1067,Z1067⟩,⟨Z1871,(R Z5757 u107 107),Z1871,Z1871⟩,⟨(R u120 Z2855 120),Z6532,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z484,Z4330,Z7828,Z484⟩,⟨(R u121 Z1276 121),Z5210,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u110 110),(R (R Z5865 u63 63) u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3123 u128 128),Z6716,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z653,Z4627,Z653,Z653⟩,⟨(R Z1547 u90 90),Z5433,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2402,Z6120,Z2402,Z2402⟩,⟨Z3469,Z6937,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z7303,(R u1 Z40 1)⟩,⟨(R u26 (R u18 Z866 18) 26),(R (R Z4990 u63 63) u127 127),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨Z1767,Z5613,Z1767,Z1767⟩,⟨Z2669,Z6404,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z327 71),Z4091,(R (R Z7713 u40 40) u104 104),(R u71 Z327 71)⟩,⟨Z1105,(R Z5111 u84 84),Z1105,Z1105⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5781,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2943 57),(R Z6568 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4407,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1365 u28 28),Z5237,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2243,Z5984,Z2243,Z2243⟩,⟨Z3318,(R Z6769 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z689,(R (R Z4690 u63 63) u127 127),Z689,Z689⟩,⟨Z1590,Z5468,Z1590,Z1590⟩,⟨(R Z2477 u64 64),Z6154,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3545,(R (R Z7029 u40 40) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R Z7444 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R Z5023 u107 107),Z941,Z941⟩,⟨Z1814,(R (R Z5637 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u120 Z2704 120),Z6444,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4142 u84 84),(R Z7746 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z5802 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z6632,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4486,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1390,Z5275,Z1390,Z1390⟩,⟨Z2285,Z6020,Z2285,Z2285⟩,⟨Z3352,(R (R Z6834 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R Z4913 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z5498 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6206,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z7112,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,Z7584,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u18 Z982 18),Z5043,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R Z1843 u40 40),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2745,Z6488,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7773,(R u65 Z427 65)⟩,⟨(R Z1205 u56 56),(R (R (R Z5171 u63 63) u84 84) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2128 121),(R (R Z5831 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),(R (R Z6676 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,Z4583,Z625,Z625⟩,⟨Z1478,Z5301,Z1478,Z1478⟩,⟨Z2332,Z6076,Z2332,Z2332⟩,⟨Z3415,(R (R Z6876 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z768,Z4932,Z768,Z768⟩,⟨(R u65 Z1689 65),Z5547,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u118 118),Z6248,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3642,Z7173,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7192 u28 28),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),Z4953,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5557 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z6262,Z2619,Z2619⟩⟩,⟨⟨Z247,Z3866,(R Z7596 u28 28),Z247⟩,⟨Z1032,Z5052,Z1032,Z1032⟩,⟨Z1854,Z5689,Z1854,Z1854⟩,⟨(R Z2769 u118 118),Z6506,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z440,Z4215,(R (R Z7787 u40 40) u104 104),Z440⟩,⟨Z1222,(R Z5178 u84 84),Z1222,Z1222⟩,⟨Z2151,Z5841,Z2151,Z2151⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6686 u40 40) u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z632,(R Z4596 u107 107),Z632,Z632⟩,⟨Z1495,(R (R Z5312 u63 63) u127 127),Z1495,Z1495⟩,⟨(R Z2344 u110 110),Z6086,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3427,Z6894,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z7262,(R u65 Z29 65)⟩,⟨Z808,Z4977,Z808,Z808⟩,⟨(R u102 Z1750 102),(R Z5589 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2656,Z6316,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z314 7),Z4054,(R Z7645 u28 28),(R u7 Z314 7)⟩,⟨Z1075,(R (R Z5093 u84 84) u107 107),Z1075,Z1075⟩,⟨(R Z1895 u38 38),Z5766,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 Z2911 120),(R Z6544 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4366 u63 63) u127 127),(R (R Z7846 u40 40) u104 104),(R Z514 u12 12)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5217,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2196,Z5958,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6733,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z663,(R (R Z4647 u63 63) u127 127),Z663,Z663⟩,⟨Z1558,(R (R Z5442 u63 63) u127 127),Z1558,Z1558⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6132 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3489,Z6968,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,Z7337,(R u65 Z62 65)⟩,⟨(R u26 (R u18 Z879 18) 26),Z5000,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1779,(R Z5619 u107 107),Z1779,Z1779⟩,⟨Z2680,Z6416,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z332 71),Z4106,Z7727,(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),(R Z5119 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,(R Z5789 u107 107),Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6584 u40 40) u104 104),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z580 76),Z4430,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1373,(R (R Z5246 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2250,Z5994,Z2250,Z2250⟩,⟨Z3323,Z6786,Z3323,Z3323⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4718 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1603 u127 127),(R Z5474 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6174,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z160,Z3823,(R (R Z7469 u40 40) u104 104),Z160⟩,⟨(R Z964 u84 84),Z5029,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,(R (R Z5652 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2722,Z6460,Z2722,Z2722⟩⟩,⟨⟨Z387,(R Z4162 u84 84),(R Z7753 u28 28),Z387⟩,⟨(R u71 Z1163 71),(R Z5153 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6644,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4510 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1427,(R Z5283 u107 107),Z1427,Z1427⟩,⟨Z2295,Z6036,Z2295,Z2295⟩,⟨Z3373,(R Z6844 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),(R Z4919 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1646,Z5509,Z1646,Z1646⟩,⟨(R u121 Z2550 121),Z6218,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,(R Z7133 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,Z7224,(R u1 Z16 1)⟩,⟨(R u76 Z790 76),Z4958,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1706,Z5566,Z1706,Z1706⟩,⟨Z2634,(R (R Z6274 u40 40) u104 104),Z2634,Z2634⟩⟩,⟨⟨(R Z272 u38 38),Z3875,(R (R Z7613 u40 40) u104 104),(R Z272 u38 38)⟩,⟨Z1049,(R Z5059 u84 84),Z1049,Z1049⟩,⟨Z1864,(R (R Z5697 u63 63) u127 127),Z1864,Z1864⟩,⟨(R u62 Z2790 62),(R (R Z6514 u40 40) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4227,(R (R Z7808 u40 40) u104 104),(R Z462 u12 12)⟩,⟨(R Z1229 u84 84),(R Z5183 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2160 u58 58),(R (R Z5849 u63 63) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3106,Z6694,Z3106,Z3106⟩⟩,⟨⟨Z644,(R Z4602 u107 107),Z644,Z644⟩,⟨Z1499,Z5423,Z1499,Z1499⟩,⟨(R u62 Z2354 62),Z6102,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z6920,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R (R Z7283 u40 40) u104 104),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4982 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1755 102),Z5596,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2661,(R (R Z6330 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z319 71),Z4067,(R (R Z7668 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u18 Z1082 18),(R Z5098 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u102 Z1900 102),Z5770,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6554 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨Z519,Z4383,Z519,Z519⟩,⟨Z1353,Z5225,Z1353,Z1353⟩,⟨Z2207,Z5966,Z2207,Z2207⟩,⟨(R u62 Z3182 62),(R Z6754 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z677 u30 30),Z4654,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1578 u63 63),Z5449,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6140,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3501,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,Z7366,(R u65 Z68 65)⟩,⟨(R u18 Z887 18),Z5014,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1789,Z5627,Z1789,Z1789⟩,⟨(R u120 Z2693 120),Z6428,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4119 u63 63) u127 127),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5125 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5794 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6596,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4450,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1377,Z5254,Z1377,Z1377⟩,⟨Z2259,Z6004,Z2259,Z2259⟩,⟨Z3327,(R (R Z6813 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z705,(R Z4904 u84 84),Z705,Z705⟩,⟨Z1614,Z5481,Z1614,Z1614⟩,⟨Z2507,Z6188,Z2507,Z2507⟩,⟨Z3569,Z7069,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3835,(R (R Z7479 u40 40) u104 104),(R u76 Z182 76)⟩,⟨Z969,Z5034,Z969,Z969⟩,⟨Z1827,Z5667,Z1827,Z1827⟩,⟨Z2731,Z6468,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z398 1),(R Z4170 u84 84),(R (R (R Z7761 u28 28) u40 40) u104 104),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z5819,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,(R (R Z6656 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z605,(R Z4555 u107 107),Z605,Z605⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,⟨Z2302,Z6052,Z2302,Z2302⟩,⟨Z3382,(R (R Z6858 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z4924,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u128 128),(R (R Z5520 u63 63) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u18 Z2567 18),Z6226,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3615,Z7155,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R (R Z7243 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),Z4964,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1726,Z5573,Z1726,Z1726⟩,⟨Z2642,Z6288,Z2642,Z2642⟩⟩,⟨⟨(R u102 Z289 102),Z3879,(R (R Z7624 u40 40) u104 104),(R u102 Z289 102)⟩,⟨Z1056,(R Z5066 u84 84),Z1056,Z1056⟩,⟨Z1868,(R Z5753 u107 107),Z1868,Z1868⟩,⟨(R (R Z2850 u56 56) u63 63),Z6524,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z477 76),Z4247,(R (R Z7824 u40 40) u104 104),(R u76 Z477 76)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2171,Z5858,Z2171,Z2171⟩,⟨(R Z3119 u128 128),Z6712,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z650,(R (R (R Z4619 u63 63) u107 107) u127 127),Z650,Z650⟩,⟨(R u126 Z1541 126),Z5427,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2367 62),Z6110,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3454,Z6928,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7298,(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4986,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨Z2665,Z6340,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),(R Z4086 u107 107),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u71 Z324 71)⟩,⟨Z1092,(R (R Z5106 u84 84) u107 107),Z1092,Z1092⟩,⟨Z1914,Z5775,Z1914,Z1914⟩,⟨(R u57 Z2940 57),(R Z6562 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4397,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1360,Z5233,Z1360,Z1360⟩,⟨Z2212,Z5978,Z2212,Z2212⟩,⟨(R u126 Z3206 126),Z6761,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z683,(R (R Z4671 u63 63) u127 127),Z683,Z683⟩,⟨Z1582,Z5465,Z1582,Z1582⟩,⟨Z2461,(R (R Z6150 u40 40) u104 104),Z2461,Z2461⟩,⟨Z3521,Z7024,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R (R Z7418 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R (R Z5020 u63 63) u127 127),Z935,Z935⟩,⟨Z1794,Z5632,Z1794,Z1794⟩,⟨(R u120 Z2698 120),Z6436,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4133 u84 84),(R Z7740 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5133 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5798 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6614,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4474,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1387,Z5270,Z1387,Z1387⟩,⟨Z2282,Z6014,Z2282,Z2282⟩,⟨Z3339,(R (R Z6824 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z714 7),(R Z4909 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6200,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R (R Z7077 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,Z5038,Z976,Z976⟩,⟨Z1834,(R Z5674 u107 107),Z1834,Z1834⟩,⟨Z2740,Z6478,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z421 65),(R Z4184 u84 84),(R Z7765 u28 28),(R u65 Z421 65)⟩,⟨Z1182,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z5826,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6672,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z620,Z4570,Z620,Z620⟩,⟨(R Z1470 u30 30),Z5296,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2316,Z6060,Z2316,Z2316⟩,⟨Z3388,(R (R Z6869 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),Z4929,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R (R Z5531 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u18 Z2579 18),Z6236,(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3620,(R (R Z7165 u40 40) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R Z7253 u28 28),(R u65 Z25 65)⟩,⟨Z800,Z4971,Z800,Z800⟩,⟨(R u102 Z1743 102),Z5582,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2647,Z6308,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z293 102),Z3923,(R Z7633 u28 28),(R u102 Z293 102)⟩,⟨Z1070,(R Z5088 u84 84),Z1070,Z1070⟩,⟨Z1885,(R Z5759 u107 107),Z1885,Z1885⟩,⟨(R u120 Z2857 120),(R Z6534 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4334 u107 107),(R (R Z7835 u40 40) u104 104),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),Z5212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,(R (R Z5868 u63 63) u127 127),Z2186,Z2186⟩,⟨Z3124,Z6719,Z3124,Z3124⟩⟩,⟨⟨Z654,Z4635,Z654,Z654⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R Z2425 u63 63),Z6122,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3470,Z6939,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3760,Z7320,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u26 (R u18 Z873 18) 26),Z4992,(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨Z1768,Z5615,Z1768,Z1768⟩,⟨Z2670,Z6406,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z328 71),Z4094,Z7714,(R u71 Z328 71)⟩,⟨Z1110,(R Z5113 u84 84),Z1110,Z1110⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z5782 u63 63) u127 127),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z2944 57),Z6572,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4408,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨Z2244,Z5986,Z2244,Z2244⟩,⟨Z3319,(R (R Z6774 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z690,(R (R Z4691 u63 63) u127 127),Z690,Z690⟩,⟨Z1591,Z5469,Z1591,Z1591⟩,⟨(R (R Z2479 u40 40) u64 64),Z6160,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3546,Z7032,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R (R (R Z7448 u28 28) u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R Z5024 u107 107),Z942,Z942⟩,⟨(R Z1815 u107 107),Z5639,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2706,Z6448,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z365 71),(R Z4150 u84 84),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5149 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5803 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),(R (R Z6634 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4490,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1391,(R (R Z5276 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u76 Z2286 76),Z6022,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3353,Z6835,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R Z4914 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,Z5501,Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z6208,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R (R Z7113 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R Z7588 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u18 Z983 18),Z5045,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1847,Z5680,Z1847,Z1847⟩,⟨Z2761,Z6490,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),Z4195,(R (R Z7777 u40 40) u104 104),(R u65 Z428 65)⟩,⟨(R Z1206 u56 56),(R Z5172 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2131 u107 107),(R (R Z5834 u63 63) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3048 121),(R (R Z6678 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z626,(R (R Z4586 u63 63) u127 127),Z626,Z626⟩,⟨Z1479,(R (R Z5302 u63 63) u127 127),Z1479,Z1479⟩,⟨Z2334,Z6078,Z2334,Z2334⟩,⟨Z3417,Z6878,Z3417,Z3417⟩⟩,⟨⟨Z774,Z4933,Z774,Z774⟩,⟨(R u65 Z1692 65),Z5549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u82 82) u118 118),Z6252,(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,⟨Z3644,Z7176,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3653,Z7193,(R u1 Z12 1)⟩,⟨(R u76 Z785 76),Z4954,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z6264,Z2620,Z2620⟩⟩,⟨⟨Z268,Z3868,Z7603,Z268⟩,⟨Z1044,(R (R Z5053 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1858,Z5691,Z1858,Z1858⟩,⟨(R Z2770 u118 118),Z6508,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4219 u107 107),(R (R Z7788 u40 40) u104 104),(R u26 Z446 26)⟩,⟨(R u120 Z1223 120),(R Z5179 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2154,(R (R Z5842 u63 63) u127 127),Z2154,Z2154⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6688 u40 40) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z635,(R Z4598 u107 107),Z635,Z635⟩,⟨Z1496,Z5418,Z1496,Z1496⟩,⟨(R Z2345 u110 110),Z6092,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3428,(R (R Z6896 u40 40) u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R (R Z7267 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z811,(R (R Z4978 u63 63) u127 127),Z811,Z811⟩,⟨(R u102 Z1751 102),Z5590,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2657,Z6320,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z316 7),Z4055,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u7 Z316 7)⟩,⟨Z1076,(R Z5095 u84 84),Z1076,Z1076⟩,⟨Z1897,(R (R Z5767 u63 63) u127 127),Z1897,Z1897⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6548 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4367 u63 63) u127 127),Z7849,(R Z515 u12 12)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5218,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2198,Z5960,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z665,(R (R Z4648 u63 63) u127 127),Z665,Z665⟩,⟨Z1564,Z5444,Z1564,Z1564⟩,⟨(R Z2449 u107 107),Z6134,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3491,Z6978,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R Z7353 u28 28),(R u65 Z63 65)⟩,⟨(R u26 (R u18 Z881 18) 26),(R (R Z5001 u63 63) u127 127),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨Z1782,(R Z5621 u107 107),Z1782,Z1782⟩,⟨Z2681,Z6422,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z333 71),Z4107,Z7728,(R u71 Z333 71)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z5121 u84 84),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5790 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6586,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4431,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1374,Z5248,Z1374,Z1374⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨Z3324,(R (R Z6788 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4719 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1604 u127 127),(R Z5475 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6176,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3564,Z7061,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3824,Z7470,(R Z162 u12 12)⟩,⟨(R Z966 u84 84),Z5030,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1821,(R Z5663 u107 107),Z1821,Z1821⟩,⟨Z2723,Z6462,Z2723,Z2723⟩⟩,⟨⟨(R u1 Z389 1),(R Z4163 u84 84),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6648,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4511 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2297,Z6040,Z2297,Z2297⟩,⟨Z3375,(R Z6845 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,Z5513,Z1649,Z1649⟩,⟨(R u121 Z2551 121),Z6220,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,(R (R Z7140 u40 40) u104 104),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,Z7225,(R u1 Z17 1)⟩,⟨(R u76 Z791 76),Z4959,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨Z2635,(R (R Z6276 u40 40) u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u102 Z286 102),Z3876,Z7616,(R u102 Z286 102)⟩,⟨Z1050,(R Z5060 u84 84),Z1050,Z1050⟩,⟨(R Z1865 u104 104),(R (R Z5701 u63 63) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2825,(R (R Z6516 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z467 76),Z4231,(R (R Z7809 u40 40) u104 104),(R u76 Z467 76)⟩,⟨Z1235,(R Z5185 u84 84),Z1235,Z1235⟩,⟨(R Z2161 u58 58),(R (R Z5852 u63 63) u127 127),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3107,Z6702,Z3107,Z3107⟩⟩,⟨⟨Z646,(R Z4603 u107 107),Z646,Z646⟩,⟨(R u126 Z1530 126),Z5424,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2358 62),Z6104,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,Z6923,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7290,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4983,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1756 102),(R (R Z5597 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2662,(R (R Z6332 u40 40) u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z320 71),Z4074,(R (R Z7680 u40 40) u104 104),(R u71 Z320 71)⟩,⟨(R u18 Z1083 18),(R Z5100 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u102 Z1902 102),Z5772,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6556 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4385 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1355,Z5227,Z1355,Z1355⟩,⟨Z2208,Z5968,Z2208,Z2208⟩,⟨(R u62 Z3191 62),Z6757,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z678 u30 30),Z4658,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1579 u63 63),Z5452,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6142,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3503,(R (R Z7011 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R (R Z7378 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z917,Z5015,Z917,Z917⟩,⟨Z1790,Z5628,Z1790,Z1790⟩,⟨Z2694,(R (R Z6430 u40 40) u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z337 7),(R Z4123 u84 84),(R Z7737 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6600,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4453,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1379,Z5256,Z1379,Z1379⟩,⟨Z2279,Z6008,Z2279,Z2279⟩,⟨Z3331,Z6814,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z707 7),(R Z4906 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5487 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6192,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7072 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3839,(R (R Z7480 u40 40) u104 104),(R u76 Z185 76)⟩,⟨(R u18 Z971 18),(R (R Z5035 u63 63) u127 127),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨Z2732,Z6472,Z2732,Z2732⟩⟩,⟨⟨(R u1 Z401 1),(R Z4171 u84 84),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u1 Z401 1)⟩,⟨(R u71 Z1172 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z5821,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z6660,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z606,Z4562,Z606,Z606⟩,⟨Z1459,(R (R Z5291 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2306,Z6054,Z2306,Z2306⟩,⟨Z3384,(R (R Z6864 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),Z4925,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1657 u128 128),Z5526,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2572,Z6228,Z2572,Z2572⟩,⟨Z3616,(R (R Z7158 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7244,(R u65 Z21 65)⟩,⟨(R u76 Z797 76),(R (R Z4965 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1734 u38 38),(R (R Z5576 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2643,Z6292,Z2643,Z2643⟩⟩,⟨⟨Z290,Z3881,(R (R Z7625 u40 40) u104 104),Z290⟩,⟨Z1058,(R Z5067 u84 84),Z1058,Z1058⟩,⟨(R Z1869 u104 104),(R Z5754 u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2852 120),Z6526,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4251 u63 63) u127 127),(R (R Z7825 u40 40) u104 104),(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,(R (R Z5859 u63 63) u127 127),Z2177,Z2177⟩,⟨(R Z3120 u128 128),Z6713,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z651,(R (R (R Z4620 u63 63) u107 107) u127 127),Z651,Z651⟩,⟨(R u126 Z1542 126),(R (R Z5430 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2370 u38 38),Z6112,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3456,Z6929,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3757,Z7300,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u65 Z856 65),Z4987,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5611,Z1765,Z1765⟩,⟨Z2666,Z6344,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z325 71),(R Z4087 u107 107),(R Z7693 u28 28),(R u71 Z325 71)⟩,⟨(R u18 Z1095 18),(R Z5107 u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1923,Z5777,Z1923,Z1923⟩,⟨(R u57 Z2941 57),(R Z6564 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4399,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1363 u28 28),(R (R Z5234 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2213,Z5980,Z2213,Z2213⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6764,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z684,Z4686,Z684,Z684⟩,⟨Z1584,Z5466,Z1584,Z1584⟩,⟨Z2467,(R (R Z6151 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3524,(R (R Z7027 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,Z7421,(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z5021 u107 107),Z938,Z938⟩,⟨Z1797,Z5634,Z1797,Z1797⟩,⟨Z2700,Z6438,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z361 71),(R Z4135 u84 84),(R Z7741 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5136 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5800 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6616,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4475,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨(R u76 Z2283 76),Z6016,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3341,(R Z6829 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R Z4911 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1633,(R (R Z5493 u63 63) u127 127),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z6202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R (R Z7102 u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,Z7581,(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,Z5040,Z977,Z977⟩,⟨Z1838,(R Z5676 u107 107),Z1838,Z1838⟩,⟨Z2741,Z6484,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7768 u28 28),(R u65 Z422 65)⟩,⟨Z1193,(R Z5165 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2119 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R (R Z6674 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,Z4574,Z621,Z621⟩,⟨(R Z1472 u30 30),(R (R Z5297 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨Z3412,(R (R Z6874 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z754,Z4930,Z754,Z754⟩,⟨(R u1 Z1668 1),Z5544,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2581 u58 58),Z6242,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3632,(R (R Z7166 u40 40) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7254 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),Z4972,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1744 102),(R (R Z5583 u63 63) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2649,(R Z6310 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z294,(R Z3939 u107 107),Z7639,Z294⟩,⟨Z1072,(R Z5089 u84 84),Z1072,Z1072⟩,⟨Z1888,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1888,Z1888⟩,⟨(R u120 Z2858 120),(R Z6536 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z493,Z4342,(R (R Z7843 u40 40) u104 104),Z493⟩,⟨(R u121 Z1279 121),(R Z5213 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2187 u110 110),(R (R Z5871 u63 63) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z656,Z4636,Z656,Z656⟩,⟨Z1554,Z5437,Z1554,Z1554⟩,⟨(R Z2427 u63 63),Z6124,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3471,(R (R Z6941 u40 40) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3762,(R (R Z7327 u40 40) u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 (R u18 Z875 18) 26),(R Z4993 u107 107),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1770,(R (R Z5616 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2674,Z6408,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z329 71),Z4098,Z7715,(R u71 Z329 71)⟩,⟨Z1116,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1116,Z1116⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5784,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z6576,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4415,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2245,Z5988,Z2245,Z2245⟩,⟨Z3320,Z6780,Z3320,Z3320⟩⟩,⟨⟨Z692,(R (R Z4706 u63 63) u127 127),Z692,Z692⟩,⟨Z1600,Z5471,Z1600,Z1600⟩,⟨(R (R Z2480 u40 40) u64 64),Z6162,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3547,Z7035,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R Z7449 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5025 u107 107),Z943,Z943⟩,⟨(R Z1816 u107 107),(R (R Z5642 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2709 120),Z6450,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4151 u84 84),(R Z7750 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5150 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u104 104),(R Z5805 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2961 121),(R (R Z6636 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4494,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1392,(R Z5277 u107 107),Z1392,Z1392⟩,⟨(R u76 Z2287 76),Z6024,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3355,(R Z6839 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R Z4915 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R (R Z5502 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u121 Z2544 121),Z6212,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,(R Z7118 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u18 Z986 18),(R (R Z5046 u63 63) u127 127),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1848,(R (R Z5686 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2764,Z6492,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),Z4197,Z7778,(R u65 Z430 65)⟩,⟨(R Z1207 u56 56),(R Z5173 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2136,(R (R Z5837 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u121 Z3059 121),(R (R Z6680 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z628,(R (R Z4587 u63 63) u127 127),Z628,Z628⟩,⟨Z1481,(R (R Z5306 u63 63) u127 127),Z1481,Z1481⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨Z3422,Z6880,Z3422,Z3422⟩⟩,⟨⟨Z778,Z4935,Z778,Z778⟩,⟨(R u65 Z1694 65),(R (R Z5550 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6254 u28 28),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3645,(R Z7178 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39273 ok39273)
