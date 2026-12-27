import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s24310 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7113965592) (lf 548869) (lf 548869)) (node (lf 12550856883) (lf 9150566955237920948296) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568218308758) (lf 6494001586253917896712) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3514795)) (node (node (lf 918828892453707908) (lf 9150503880653881835548) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953575607) (lf 1130496974085505032) (lf 12953575607) (lf 12953575607)) (node (lf 6778806307) (lf 8560172045895129923620) (lf 6778806307) (lf 6778806307)) (lf 3506491)) (node (node (lf 119859250954395) (lf 954865381221548084) (lf 119859250954395) (lf 119859250954395)) (node (lf 1646665) (lf 1130525562327777302) (lf 1646665) (lf 1646665)) (lf 58830516477995) (lf 3424613)) (node (node (lf 7046832165) (lf 8486484158687564480566) (lf 7046832165) (lf 7046832165)) (node (lf 114912724033677) (lf 1103486374122078256) (lf 114912724033677) (lf 114912724033677)) (lf 958549) (lf 94561490010123))) (node (node (node (lf 872488965) (lf 1116998268757737496) (lf 872488965) (lf 872488965)) (node (lf 105015777091751) (lf 1008918473428697164) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 5534689831825006821388) (lf 50033349713947) (lf 50033349713947)) (lf 3326223)) (node (node (lf 1812127763) (lf 1008900880973856812) (lf 1812127763) (lf 1812127763)) (node (lf 17248559295) (lf 1130531058946473992) (lf 17248559295) (lf 17248559295)) (node (lf 56631493189671) (lf 8781559999676346351658) (lf 56631493189671) (lf 56631493189671)) (lf 3211591)) (node (node (lf 14832345229) (lf 109957874253876) (lf 14832345229) (lf 14832345229)) (node (lf 14027399367) (lf 1103473179177041956) (lf 14027399367) (lf 14027399367)) (lf 15906480301) (lf 3441009)) (node (node (lf 24741897609229) (lf 900822186766958650) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 138001461477438) (lf 6375989319) (lf 6375989319)) (lf 1693419988264583272) (lf 136347495333899))) (node (node (node (lf 73735) (lf 119853881704472) (lf 73735) (lf 73735)) (node (lf 136352328261814) (lf 9150593986731289870426) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 6493992581253686394892) (lf 15101305037) (lf 15101305037)) (lf 3293467)) (node (node (lf 46731190542357) (lf 9150449846254446313516) (lf 46731190542357) (lf 46731190542357)) (node (lf 13624713411) (lf 1103512759985618956) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1044949475108126800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440973)) (node (node (lf 6644129827) (lf 119853881704500) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 1103478676869480486) (lf 58829979639883) (lf 58829979639883)) (lf 7449747505) (lf 3219847)) (node (node (lf 6936768500368374268044) (lf 102261695742010) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15034097864) (lf 1130534361105285182) (lf 15034097864) (lf 15034097864)) (lf 2105533) (lf 116554944118795))) (node (node (node (lf 352267) (lf 1116978477548339228) (lf 352267) (lf 352267)) (node (lf 12953559227) (lf 137999716098084) (lf 12953559227) (lf 12953559227)) (node (lf 23623114846) (lf 855785094336987158) (lf 23623114846) (lf 23623114846)) (lf 3440941)) (node (node (lf 12282159251) (lf 8486484153190006341676) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289283) (lf 1130531059751780372) (lf 117111747289283) (lf 117111747289283)) (lf 8121032777) (lf 3473755)) (node (node (lf 11544076450) (lf 864791191127326774) (lf 11544076450) (lf 11544076450)) (node (lf 59928820162629) (lf 1103509463195516966) (lf 59928820162629) (lf 59928820162629)) (lf 2056437) (lf 102258473893899)) (node (node (lf 1071961176731369638) (lf 9150593972437638709312) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1531287650685304852) (lf 1130525565817438282) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 17249018081) (lf 85768618082328)))) (node (node (node (node (lf 286739) (lf 100062672109592) (lf 286739) (lf 286739)) (node (lf 12550824083) (lf 109958277136456) (lf 12550824083) (lf 12550824083)) (node (lf 1843401) (lf 8560081958509419560968) (lf 1843401) (lf 1843401)) (lf 3227913)) (node (node (lf 647199) (lf 9150539909450900865052) (lf 647199) (lf 647199)) (node (lf 175926223028272) (lf 138001058430984) (lf 175926223028272) (lf 175926223028272)) (node (lf 126459072495778) (lf 828759099599880230) (lf 126459072495778) (lf 126459072495778)) (lf 3309887)) (node (node (lf 15944730714125) (lf 1116994970222805044) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874311) (lf 1130494776270176282) (lf 57729796874311) (lf 57729796874311)) (lf 13355929156955920744490) (lf 3359079)) (node (node (lf 1400875) (lf 1008906379203444790) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1103490772168654896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 991351) (lf 94565113888775))) (node (node (node (lf 1409392645) (lf 109957874253848) (lf 1409392645) (lf 1409392645)) (node (lf 105015642742935) (lf 1117004865827799116) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 6272559594774731063308) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211543)) (node (node (lf 10403094675) (lf 8264961094718503436332) (lf 10403094675) (lf 10403094675)) (node (lf 12953526449) (lf 1130484879725854732) (lf 12953526449) (lf 12953526449)) (node (lf 128108608643239) (lf 8560226095687728234544) (lf 128108608643239) (lf 128108608643239)) (lf 3342663)) (node (node (lf 6375596059) (lf 954875276826345524) (lf 6375596059) (lf 6375596059)) (node (lf 128106595147913) (lf 1130500274499485732) (lf 128106595147913) (lf 128106595147913)) (lf 909419) (lf 3359091)) (node (node (lf 11068532857727317475340) (lf 8043699252721969889338) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523156041) (lf 138003608961118) (lf 44535523156041) (lf 44535523156041)) (lf 16712016057) (lf 1008906378532012043))) (node (node (node (lf 1122313) (lf 7114358808) (lf 1122313) (lf 1122313)) (node (lf 34638576050203) (lf 1117012562409242714) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 828753600833699860) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 83418980732527781374738436) (lf 8043699245025388494892) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161600707) (lf 1130493676355878932) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 8560226106682844512324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211601)) (node (node (lf 15235063971) (lf 1117015860944044084) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1103486373450989606) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1657385143260282928) (lf 3441021)) (node (node (lf 8707709974640019669132) (lf 900825485704495168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 1130525565414785092) (lf 6107586579) (lf 6107586579)) (lf 1941725) (lf 1117012562409111563))) (node (node (node (lf 42334217805837) (lf 8043618171436002656284) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953559197) (lf 138003608412254) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 828753601236353050) (lf 1843423) (lf 1843423)) (lf 3391797)) (node (node (lf 153933305774088) (lf 1008900881645305900) (lf 153933305774088) (lf 153933305774088)) (node (lf 918844288368394372) (lf 1130493676490096662) (lf 918844288368394372) (lf 918844288368394372)) (lf 136904835915977) (lf 3277151)) (node (node (lf 6912663591) (lf 900819988146356278) (lf 6912663591) (lf 6912663591)) (node (lf 100344827885064449117683724) (lf 1103478677137915946) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023651) (lf 123151744958475)) (node (node (lf 401453) (lf 7822338331533634011208) (lf 401453) (lf 401453)) (node (lf 117112149942421) (lf 1103512764549021776) (lf 117112149942421) (lf 117112149942421)) (lf 3187075) (lf 918828887084204056)))) (node (node (node (node (lf 1204357) (lf 981886979388424216) (lf 1204357) (lf 1204357)) (node (lf 11363716796102272647188) (lf 1117002666804592712) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711950549) (lf 936849886690279432) (lf 16711950549) (lf 16711950549)) (lf 3195149)) (node (node (lf 5435957261) (lf 1008892085149630492) (lf 5435957261) (lf 5435957261)) (node (lf 106115691421881) (lf 1103490769484300296) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304280612) (lf 891813892429758502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 1279038238836817932) (lf 1008911876090232884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 1130507970409906202) (lf 44535120437257) (lf 44535120437257)) (lf 7315742797) (lf 3391851)) (node (node (lf 10994736881380184383498) (lf 1035927976967716918) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8707854109071898083468) (lf 1103496269726875696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798647) (lf 109955995041803))) (node (node (node (lf 11074084997) (lf 1008918473160097816) (lf 11074084997) (lf 11074084997)) (node (lf 9076626847213796245654) (lf 981901274113589332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 7231790286609372577804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326231)) (node (node (lf 14161207443) (lf 7379535393577343860780) (lf 14161207443) (lf 14161207443)) (node (lf 9445602264933595545776) (lf 1130494775330652172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805324288167) (lf 891820490707484740) (lf 135805324288167) (lf 135805324288167)) (lf 3162443)) (node (node (lf 15101075613) (lf 1117004865827602484) (lf 15101075613) (lf 15101075613)) (node (lf 128106595131529) (lf 1103489671851704356) (lf 128106595131529) (lf 128106595131529)) (lf 7449960551) (lf 3375481)) (node (node (lf 130303739125901) (lf 954865382698156090) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 138004682702958) (lf 6510223433) (lf 6510223433)) (lf 25502318700) (lf 1116994970222805003))) (node (node (node (lf 4899151881) (lf 7527046286976412385308) (lf 4899151881) (lf 4899151881)) (node (lf 1414162721943142426) (lf 1117015860944126048) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338079) (lf 891813891221798932) (lf 6510338079) (lf 6510338079)) (lf 3260711)) (node (node (lf 954848892909928580) (lf 9150503889449974857772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 1130500273425743892) (lf 1613893) (lf 1613893)) (lf 7047274569) (lf 3391829)) (node (node (lf 15235113123) (lf 136347495776308) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 1103490771497566246) (lf 13691871426) (lf 13691871426)) (lf 974947) (lf 3359103)) (node (node (lf 1564849) (lf 954868680830386240) (lf 1564849) (lf 1564849)) (node (lf 1794259) (lf 1130514570432561222) (lf 1794259) (lf 1794259)) (lf 7986864223) (lf 136347495727115))) (node (node (node (lf 95118293049477) (lf 7822284264148849655836) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362592315) (lf 1130484879457419272) (lf 4362592315) (lf 4362592315)) (node (lf 15101305041) (lf 8560036937906308562980) (lf 15101305041) (lf 15101305041)) (lf 3522869)) (node (node (lf 85231410240267290920763402) (lf 1116987273641803820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 1103478675795738646) (lf 1630279) (lf 1630279)) (lf 136355080093896) (lf 3408225)) (node (node (lf 126456052375714) (lf 918834386655871030) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082885) (lf 1130511270018580522) (lf 114912724082885) (lf 114912724082885)) (lf 2056403) (lf 85765396856843)) (node (node (lf 4362477585) (lf 9150503904843137646664) (lf 4362477585) (lf 4362477585)) (node (lf 1728711) (lf 1103512766159634536) (lf 1728711) (lf 1728711)) (lf 3252619) (lf 94565113888792)))) (node (node (node (node (lf 1597587) (lf 1116994970222805016) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 9150539935839179931724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8560172030501967134728) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 10035389090457605734408) (lf 819749693805723692) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953575609) (lf 1103496267042521096) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 1044936279760633894) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 12684861595) (lf 918844280247222324) (lf 12684861595) (lf 12684861595)) (node (lf 12101532530700077006856) (lf 1130517866014703642) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 892973) (lf 3539307)) (node (node (lf 102266125508770) (lf 8043645209526441345082) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449747535) (lf 1130531061630828592) (lf 7449747535) (lf 7449747535)) (lf 2023655) (lf 123151745187851))) (node (node (node (lf 13221601413) (lf 116555346771992) (lf 13221601413) (lf 13221601413)) (node (lf 12886417590) (lf 116555346903124) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 8191020978444014092300) (lf 14832853205) (lf 14832853205)) (lf 3162395)) (node (node (lf 1220629) (lf 9150422824656682041388) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 1130507969470382092) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 1044942878038360132) (lf 135805726941351) (lf 135805726941351)) (lf 3293515)) (node (node (lf 15033958556) (lf 116555346772020) (lf 15033958556) (lf 15033958556)) (node (lf 15638012041) (lf 1103512761596231716) (lf 15638012041) (lf 15638012041)) (lf 7449976913) (lf 3473785)) (node (node (lf 103915728511117) (lf 981886980462428218) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329734856) (lf 1103496270666399806) (lf 123159329734856) (lf 123159329734856)) (lf 2056381) (lf 954875276826345483))) (node (node (node (lf 13422895236) (lf 900805692213329948) (lf 13422895236) (lf 13422895236)) (node (lf 9224227824150620029082) (lf 1117019159479009382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321435) (lf 8560172037099036901396) (lf 15101321435) (lf 15101321435)) (lf 3195179)) (node (node (lf 116558702747780) (lf 954857686116761644) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 1130514567077117972) (lf 55531042086981) (lf 55531042086981)) (lf 860261) (lf 3539285)) (node (node (lf 6778363941) (lf 8486340043499488362550) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 1103496269055787046) (lf 1679437) (lf 1679437)) (lf 811059) (lf 3473791)) (node (node (lf 1958059) (lf 981890278997311552) (lf 1958059) (lf 1958059)) (node (lf 14698569875) (lf 1103509465343000646) (lf 14698569875) (lf 14698569875)) (lf 210014640652382) (lf 900805692213133336))) (node (node (node (lf 94568470126724) (lf 7822320292945868685340) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228341791) (lf 1130493675550572552) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 8560081973902582349860) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 102814874558611) (lf 100062269456436) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736546106338197510) (lf 1130512368188047382) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 59930564976683) (lf 3514795)) (node (node (lf 3288653833) (lf 954863183674900534) (lf 3288653833) (lf 3288653833)) (node (lf 121509793849485) (lf 1130525563669954602) (lf 121509793849485) (lf 121509793849485)) (lf 1728691) (lf 954848888546885643)) (node (node (lf 3691421747) (lf 9150539933640156676168) (lf 3691421747) (lf 3691421747)) (node (lf 1630359) (lf 6125057697579801018376) (lf 1630359) (lf 1630359)) (lf 3350935) (lf 109955995041816))))) (node (node (node (node (node (lf 548871) (lf 136347495333912) (lf 548871) (lf 548871)) (node (lf 12282388643) (lf 1008916274405441608) (lf 12282388643) (lf 12282388643)) (node (lf 1843413) (lf 828753600028393480) (lf 1843413) (lf 1843413)) (lf 3383707)) (node (node (lf 253969) (lf 8043735265026314502172) (lf 253969) (lf 253969)) (node (lf 12819325111) (lf 1103478674856214536) (lf 12819325111) (lf 12819325111)) (node (lf 7181492323) (lf 8560226089090658467876) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 981886983818403986) (lf 981886979388424244) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 44535120453701) (lf 1103509462121775126) (lf 44535120453701) (lf 44535120453701)) (lf 13355938164705535475786) (lf 3457381)) (node (node (lf 7046733833) (lf 981884781439172662) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323533) (lf 1130507971886301232) (lf 130306155323533) (lf 130306155323533)) (lf 958517) (lf 837764092583575559))) (node (node (node (lf 1409359877) (lf 918844280247222296) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091735) (lf 1008918473831350348) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 5682263784414951669772) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457297)) (node (node (lf 3422773267) (lf 94565113954348) (lf 3422773267) (lf 3422773267)) (node (lf 106115557171377) (lf 1103512759717183496) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 1044936280431722544) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)) (node (node (lf 8117414155484147122316) (lf 1035937872303685684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107132035271) (lf 1130494776941264932) (lf 128107132035271) (lf 128107132035271)) (lf 15906472108) (lf 3457393)) (node (node (lf 26941055082509) (lf 900822187169611834) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 134704134553680) (lf 7449731143) (lf 7449731143)) (lf 1693419988264583272) (lf 837769590141796359))) (node (node (node (lf 188423) (lf 1117012562409111576) (lf 188423) (lf 188423)) (node (lf 16644571321) (lf 119853881786458) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 828753600296828940) (lf 15101304989) (lf 15101304989)) (lf 3326235)) (node (node (lf 46732801155093) (lf 8265042159511796252716) (lf 46732801155093) (lf 46732801155093)) (node (lf 14161584323) (lf 1130534357749841932) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 1071984267011932264) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457357)) (node (node (lf 11208532131) (lf 1117012562409111604) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1130500274633703462) (lf 58829979607107) (lf 58829979607107)) (lf 7047094321) (lf 3375485)) (node (node (lf 8707709976289488486564) (lf 1116994970223149114) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1103490773510832196) (lf 1728595) (lf 1728595)) (lf 2007277) (lf 1117009263874179079))) (node (node (node (lf 614411) (lf 8043600157037493141532) (lf 614411) (lf 614411)) (node (lf 12685107373) (lf 138000118751274) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818512) (lf 1044936278686892054) (lf 193520556818512) (lf 193520556818512)) (lf 3457325)) (node (node (lf 12215050386) (lf 981879283881033772) (lf 12215050386) (lf 12215050386)) (node (lf 117111747289221) (lf 1103512760522489876) (lf 117111747289221) (lf 117111747289221)) (lf 991337) (lf 3490139)) (node (node (lf 94569074278532) (lf 9150449851752004452406) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 1130531060959739942) (lf 44535388872717) (lf 44535388872717)) (lf 2007267) (lf 112155286503435)) (node (node (lf 1450033) (lf 105560230625344) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 1130534361910591562) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249018049) (lf 85769020735512)))) (node (node (node (node (lf 548883) (lf 1116992771199516696) (lf 548883) (lf 548883)) (node (lf 837769598262853778) (lf 1117002666804543560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2040033) (lf 855785093397463048) (lf 2040033) (lf 2040033)) (lf 3260681)) (node (node (lf 9961593097067841011718) (lf 8265123215508996046876) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 21475369022) (lf 1130507969201946632) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 8560081975002093977638) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 900825483422728244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453641) (lf 1130496975293464602) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 3408231)) (node (node (lf 58827831877675) (lf 9150593966940080570422) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 1130512369932877872) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147447) (lf 94565113888779))) (node (node (node (lf 4630618117) (lf 1117002666804314136) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 1117004865827848268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 6493920523659648335884) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227927)) (node (node (lf 14161191059) (lf 819749696892747820) (lf 14161191059) (lf 14161191059)) (node (lf 141300197695665) (lf 1103472078054785036) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 882809992917844030) (lf 131407277777095) (lf 131407277777095)) (lf 3408201)) (node (node (lf 4228112407) (lf 981896874993221684) (lf 4228112407) (lf 4228112407)) (node (lf 14027399365) (lf 134702523777060) (lf 14027399365) (lf 14027399365)) (lf 7449960527) (lf 3391859)) (node (node (lf 11068532859376786243596) (lf 9150503897146556252218) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 134705745166440) (lf 53331750395977) (lf 53331750395977)) (lf 9445854497302812360888) (lf 918836583665713163))) (node (node (node (lf 1677860873) (lf 136347495727128) (lf 1677860873) (lf 1677860873)) (node (lf 32439015923739) (lf 123152416669792) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 7231916391796985692180) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 117108525670547) (lf 8265060173910305767468) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235342531) (lf 1103473178103300116) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 8560226107782356140102) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 12013854883) (lf 7114358836) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1130507971215212582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1657384043480219696) (lf 3473789)) (node (node (lf 8707709976289488437388) (lf 9150485886046581620800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1103509465208782916) (lf 1745107) (lf 1745107)) (lf 1941693) (lf 123152416636939))) (node (node (node (lf 80999653353768227677749252) (lf 837755299309240348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12684992669) (lf 138004682154094) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 882806692369694746) (lf 15101321425) (lf 15101321425)) (lf 3424565)) (node (node (lf 1269787) (lf 9150593961442522431532) (lf 1269787) (lf 1269787)) (node (lf 954873085387358340) (lf 1103473178237517846) (lf 954873085387358340) (lf 954873085387358340)) (lf 136355080093896) (lf 3318163)) (node (node (lf 10847144912192639614982) (lf 9150485880549023481910) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124497688531386380) (lf 1130500274902138922) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023635) (lf 6711083019)) (node (node (lf 4362477613) (lf 8043699260418551283784) (lf 4362477613) (lf 4362477613)) (node (lf 14832803989) (lf 1130534362313244752) (lf 14832803989) (lf 14832803989)) (lf 3195139) (lf 981879282806915096)))) (node (node (node (node (lf 1335429) (lf 102261292744728) (lf 1335429) (lf 1335429)) (node (lf 1387172460461588500) (lf 8043735291414593568844) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711852233) (lf 1044936277747367944) (lf 16711852233) (lf 16711852233)) (lf 3244301)) (node (node (lf 3288473609) (lf 9150593952646429409308) (lf 3288473609) (lf 3288473609)) (node (lf 106115691421873) (lf 1130512367248523272) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678058756990325784612) (lf 909828290939273254) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473729)) (node (node (lf 156132597465100) (lf 105559827677236) (lf 156132597465100) (lf 156132597465100)) (node (lf 57729259970569) (lf 1130511268944838682) (lf 57729259970569) (lf 57729259970569)) (lf 7315742765) (lf 3441003)) (node (node (lf 10994736881380117200906) (lf 1116992771199942710) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465227) (lf 1130517867491098672) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 112155286732811))) (node (node (node (lf 13221568645) (lf 112156897542168) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651826838) (lf 9150566961834990714964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 7305577262904345001996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408153)) (node (node (lf 12013756563) (lf 7527109346167288709164) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 1130496974353940492) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 909834889216999492) (lf 128108608413863) (lf 128108608413863)) (lf 3195211)) (node (node (lf 1573020) (lf 981901273039798324) (lf 1573020) (lf 1573020)) (node (lf 15638077641) (lf 1130514568150859812) (lf 15638077641) (lf 15638077641)) (lf 7449960527) (lf 3408249)) (node (node (lf 103915728511141) (lf 9150539925943575281722) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750363153) (lf 1130511271360757822) (lf 53331750363153) (lf 53331750363153)) (lf 2105595) (lf 954873077803057163))) (node (node (node (lf 79791760533807327459983364) (lf 9150359765465805717532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015911276715) (lf 126450951569508) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087631) (lf 936849887495585812) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 116558702747794) (lf 8043735273822407524396) (lf 116558702747794) (lf 116558702747794)) (node (lf 46734412161093) (lf 134702523645972) (lf 46734412161093) (lf 46734412161093)) (lf 860263) (lf 3424597)) (node (node (lf 1351717) (lf 7379535399074901999670) (lf 1351717) (lf 1351717)) (node (lf 14631403723) (lf 1130512369261789222) (lf 14631403723) (lf 14631403723)) (lf 974931) (lf 3383707)) (node (node (lf 1958065) (lf 9150539929242110165056) (lf 1958065) (lf 1958065)) (node (lf 1728707) (lf 1103496271203270726) (lf 1728707) (lf 1728707)) (lf 7986864191) (lf 136347495776267))) (node (node (node (lf 112710479093893) (lf 8043645193033766928412) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362592311) (lf 1130485978969063432) (lf 4362592311) (lf 4362592311)) (node (lf 1843409) (lf 828759099465662500) (lf 1843409) (lf 1843409)) (lf 3359031)) (node (node (lf 85232590831888008332066826) (lf 900819985864507444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027628456416746422278) (lf 1130500273559961622) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 136355080093896) (lf 3440993)) (node (node (lf 3288653861) (lf 9150503894947532996662) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323595) (lf 1130512369530224682) (lf 130306155323595) (lf 130306155323595)) (lf 2056371) (lf 837755296490422283)) (node (node (lf 12953460909) (lf 8043735289215570313288) (lf 12953460909) (lf 12953460909)) (node (lf 1827015) (lf 5460866824533992112136) (lf 1827015) (lf 1827015)) (lf 3260675) (lf 1116987273641295896)))) (node (node (node (node (lf 1597603) (lf 954868679756480536) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 8265123241897275113548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 7674737322161552801800) (lf 52232909905995) (lf 52232909905995)) (lf 3244303)) (node (node (lf 1204243) (lf 864785690750517292) (lf 1204243) (lf 1204243)) (node (lf 141300197744825) (lf 1130517864806744072) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616135) (lf 1071957877524906022) (lf 61029942616135) (lf 61029942616135)) (lf 3195205)) (node (node (lf 86322065875085) (lf 954873077803057204) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512069) (lf 1130525562596212762) (lf 13490512069) (lf 13490512069)) (lf 7315693645) (lf 3285391)) (node (node (lf 1417261) (lf 864793390150582330) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1103512762401538096) (lf 5302214727) (lf 5302214727)) (lf 16577781943) (lf 6711312395))) (node (node (node (lf 11074183301) (lf 1117009263874179096) (lf 11074183301) (lf 11074183301)) (node (lf 136352328261814) (lf 1117009263874310228) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 8559955859918876213260) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 29139004465171) (lf 8043645201829859950636) (lf 29139004465171) (lf 29139004465171)) (node (lf 5570650179) (lf 1130512367516958732) (lf 5570650179) (lf 5570650179)) (node (lf 131407143297191) (lf 936857586492899398) (lf 131407143297191) (lf 131407143297191)) (lf 3342667)) (node (node (lf 2885984291) (lf 1117009263874179124) (lf 2885984291) (lf 2885984291)) (node (lf 8560226109437932765320) (lf 1130534359360454692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976881) (lf 3506553)) (node (node (lf 130304007577741) (lf 9150566947541339553850) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329734856) (lf 1130517868430622782) (lf 123159329734856) (lf 123159329734856)) (lf 2105589) (lf 981896874993221643))) (node (node (node (lf 1638537) (lf 981870486713958428) (lf 1638537) (lf 1638537)) (node (lf 9224227824150619963546) (lf 137997837049864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15034212570) (lf 8560226080294565445652) (lf 15034212570) (lf 15034212570)) (lf 3244331)) (node (node (lf 84022336846697872777953286) (lf 9150539918246993887276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042021381) (lf 1103503964429336596) (lf 55531042021381) (lf 55531042021381)) (lf 66527500738633) (lf 3359067)) (node (node (lf 6778429477) (lf 837769593363054646) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921925) (lf 1130517866820010022) (lf 44535388921925) (lf 44535388921925)) (lf 679987) (lf 3506559)) (node (node (lf 1564839) (lf 9150566950839874437184) (lf 1564839) (lf 1564839)) (node (lf 1744981) (lf 1103512763877933126) (lf 1744981) (lf 1744981)) (lf 210014640652350) (lf 918820090991050776))) (node (node (node (lf 112160656171140) (lf 900805694092541980) (lf 112160656171140) (lf 112160656171140)) (node (lf 11732417495893935570974) (lf 1103473177297993736) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6913040483) (lf 8781442902787499622436) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 120409073885339) (lf 100062672109620) (lf 120409073885339) (lf 120409073885339)) (node (lf 15503794375) (lf 1130514567211335702) (lf 15503794375) (lf 15503794375)) (lf 61030076801099) (lf 3539297)) (node (node (lf 7046832167) (lf 9150539923744552026166) (lf 7046832167) (lf 7046832167)) (node (lf 130305886871693) (lf 1130534359763107882) (lf 130305886871693) (lf 130305886871693)) (lf 9224480056518695862450) (lf 981870486713761803)) (node (node (lf 3959857203) (lf 8265123239698251857992) (lf 3959857203) (lf 3959857203)) (node (lf 14967005383) (lf 6493992579054663139336) (lf 14967005383) (lf 14967005383)) (lf 3416479) (lf 112155286732824))))) (node (node (node (node (node (lf 155659) (lf 981884780365135896) (lf 155659) (lf 155659)) (node (lf 12282388627) (lf 1008916274808094792) (lf 12282388627) (lf 12282388627)) (node (lf 1745097) (lf 8560036922513145774088) (lf 1745097) (lf 1745097)) (lf 3178761)) (node (node (lf 647185) (lf 954848889621086236) (lf 647185) (lf 647185)) (node (lf 105565935583414) (lf 1130500272620437512) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007363) (lf 8781650068370359042084) (lf 15504007363) (lf 15504007363)) (lf 3211583)) (node (node (lf 119859250946194) (lf 1008908577555300404) (lf 119859250946194) (lf 119859250946194)) (node (lf 57729259987013) (lf 1130534358420930582) (lf 57729259987013) (lf 57729259987013)) (lf 13355938164705535475754) (lf 3506533)) (node (node (lf 7046832137) (lf 9150566945342316298294) (lf 7046832137) (lf 7046832137)) (node (lf 121509793800333) (lf 1103489672657010736) (lf 121509793800333) (lf 121509793800333)) (lf 2040053) (lf 837764092583575563))) (node (node (node (lf 2483101701) (lf 954873077803057176) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 9150593979034708475980) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 6051198665889813790732) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 5570256915) (lf 1116987273641361452) (lf 5570256915) (lf 5570256915)) (node (lf 12953559225) (lf 1130534357481406472) (lf 12953559225) (lf 12953559225)) (node (lf 108203214782563847118798886) (lf 8781541988576371720240) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743)) (node (node (lf 2080595991) (lf 109958276907060) (lf 2080595991) (lf 2080595991)) (node (lf 15638012103) (lf 1130496975964553252) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 3482023)) (node (node (lf 59926403915789) (lf 9150485882748046737466) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 138002669437008) (lf 7449862223) (lf 7449862223)) (lf 206716307161204) (lf 954863182198259723))) (node (node (node (lf 319495) (lf 123152013983768) (lf 319495) (lf 319495)) (node (lf 1531963) (lf 1117012562409193562) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 7674737324360576057356) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 46732801187861) (lf 900814490185564204) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235326147) (lf 1130485979774369812) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 7674737355146901635140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125)) (node (node (lf 11476967587) (lf 123152013983796) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 134702523793446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1657385143260479568) (lf 3391869)) (node (node (lf 8707655931444491223180) (lf 1035930175990972474) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 1130514570298343492) (lf 6107603027) (lf 6107603027)) (lf 2007261) (lf 1117009263874179083))) (node (node (node (lf 1155085) (lf 819740900799725596) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 138000521404464) (lf 12685107357) (lf 12685107357)) (node (lf 23623114832) (lf 8560226081394077073430) (lf 23623114832) (lf 23623114832)) (lf 3522861)) (node (node (lf 13745439023113) (lf 9150566939844758159404) (lf 13745439023113) (lf 13745439023113)) (node (lf 954875284611965122) (lf 1130534358286712852) (lf 954875284611965122) (lf 954875284611965122)) (lf 860233) (lf 3539291)) (node (node (lf 11074289796) (lf 8265042165009354391606) (lf 11074289796) (lf 11074289796)) (node (lf 12249124497688531386436) (lf 1071947978631921702) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2007219) (lf 116553869885451)) (node (node (lf 4362477613) (lf 1116998268758032448) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650685190164) (lf 1130525566220091472) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 17248821441) (lf 1116978477548142616)))) (node (node (node (node (lf 548899) (lf 864793387331960856) (lf 548899) (lf 548899)) (node (lf 1387172460461703204) (lf 1035937872572366920) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2040009) (lf 882806691161735176) (lf 2040009) (lf 2040009)) (lf 3326217)) (node (node (lf 1140957193) (lf 981870487385358364) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028272) (lf 1103489669972656136) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 855785095410728998) (lf 59930162274341) (lf 59930162274341)) (lf 3375425)) (node (node (lf 156132597514260) (lf 954868679756480564) (lf 156132597514260) (lf 156132597514260)) (node (lf 57729259986953) (lf 1130500273828397082) (lf 57729259986953) (lf 57729259986953)) (lf 893035) (lf 3424615)) (node (node (lf 10994520700901422022666) (lf 100062672486454) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898132620) (lf 1103492971191943216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974951) (lf 1116987273641295883))) (node (node (node (lf 9463472261) (lf 954875276826345496) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925158) (lf 8265123246295321624660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 828743704692031500) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 10403111059) (lf 819749697295401004) (lf 10403111059) (lf 10403111059)) (node (lf 17248559289) (lf 1130493675819008012) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777063) (lf 891817192172601406) (lf 131407277777063) (lf 131407277777063)) (lf 3424585)) (node (node (lf 6375596055) (lf 1008918473160097844) (lf 6375596055) (lf 6375596055)) (node (lf 15638012101) (lf 138001058660388) (lf 15638012101) (lf 15638012101)) (lf 909415) (lf 3424627)) (node (node (lf 97318390292645) (lf 8043735281518988918842) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448841) (lf 138004280049768) (lf 5436448841) (lf 5436448841)) (lf 2056411) (lf 954865381221548043))) (node (node (node (lf 40133852274697) (lf 136347495776280) (lf 40133852274697) (lf 40133852274697)) (node (lf 1414164371814629418) (lf 1117015860944076896) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338139) (lf 855785094202769428) (lf 6510338139) (lf 6510338139)) (lf 3211559)) (node (node (lf 117108525670533) (lf 918828888695078956) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235375299) (lf 1130494775867523092) (lf 15235375299) (lf 15235375299)) (node (lf 7047274597) (lf 8781695128555888640080) (lf 7047274597) (lf 7047274597)) (lf 3342673)) (node (node (lf 15235080355) (lf 136347495727156) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1103489671985922086) (lf 120410282221763) (lf 120410282221763)) (lf 974965) (lf 3506557)) (node (node (lf 1450155) (lf 8043699256020504772672) (lf 1450155) (lf 1450155)) (node (lf 14698586323) (lf 1103512763743715396) (lf 14698586323) (lf 14698586323)) (lf 1810621) (lf 1117015860944044043))) (node (node (node (lf 81000833945388945089052676) (lf 837755299711893532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564735) (lf 1103458883646619656) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 6494001601647080685604) (lf 17248821471) (lf 17248821471)) (lf 3473717)) (node (node (lf 50031738724379) (lf 94565114347564) (lf 50031738724379) (lf 50031738724379)) (node (lf 954875284410613892) (lf 1130494776001740822) (lf 954875284410613892) (lf 954875284410613892)) (lf 16644907238) (lf 3342687)) (node (node (lf 127005875298467) (lf 8265060179407863906358) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124496039062568972) (lf 138001058709546) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023603) (lf 7113736203)) (node (node (lf 4362477585) (lf 918844281857867848) (lf 4362477585) (lf 4362477585)) (node (lf 14295802005) (lf 1103509466953613406) (lf 14295802005) (lf 14295802005)) (lf 3219847) (lf 1008900880973791256)))) (node (node (node (node (lf 1597573) (lf 1035930175722176536) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 954875277900152908) (lf 1499191) (lf 1499191)) (node (lf 16711950537) (lf 7305793433487435923464) (lf 16711950537) (lf 16711950537)) (lf 3326221)) (node (node (lf 5435957257) (lf 85769021325340) (lf 5435957257) (lf 5435957257)) (node (lf 12953575613) (lf 1103492968507588616) (lf 12953575613) (lf 12953575613)) (node (lf 107598678076771388835266596) (lf 936849888703545382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)) (node (node (lf 10537361557) (lf 105560230330420) (lf 10537361557) (lf 10537361557)) (node (lf 57729796874249) (lf 1130512368456482842) (lf 57729796874249) (lf 57729796874249)) (lf 893029) (lf 3457387)) (node (node (lf 12550774955) (lf 7379562422871689527354) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 1130525564072607792) (lf 5436465223) (lf 5436465223)) (lf 2040055) (lf 116553870114827))) (node (node (node (lf 10000375941) (lf 981901273039798296) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 1008922871475208276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 7453151215494289850380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490073)) (node (node (lf 14161240211) (lf 8043618180232095678508) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 1103478675124649996) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 936856486981271620) (lf 131407143526567) (lf 131407143526567)) (lf 3244363)) (node (node (lf 1835164) (lf 1008922871206674484) (lf 1835164) (lf 1835164)) (node (lf 14027399305) (lf 1103496268921569316) (lf 14027399305) (lf 14027399305)) (lf 1958118) (lf 3424633)) (node (node (lf 97318390243469) (lf 981886980059775034) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1130512370872401982) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056429) (lf 981894675969933323))) (node (node (node (lf 1122436) (lf 837755296490618908) (lf 1122436) (lf 1122436)) (node (lf 102816351084699) (lf 1117019159478976612) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087583) (lf 1044936278552674324) (lf 6376087583) (lf 6376087583)) (lf 3326247)) (node (node (lf 116558232961156) (lf 8265096202707324796972) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505183301) (lf 1103486372243030036) (lf 55530505183301) (lf 55530505183301)) (lf 8121032805) (lf 3473749)) (node (node (lf 3557072931) (lf 8043618185729653817398) (lf 3557072931) (lf 3557072931)) (node (lf 119860459299010) (lf 1103492970520854566) (lf 119860459299010) (lf 119860459299010)) (lf 974899) (lf 3408255)) (node (node (lf 1400999) (lf 8265123235300205346880) (lf 1400999) (lf 1400999)) (node (lf 1728659) (lf 1130517868967493702) (lf 1728659) (lf 1728659)) (lf 7986733119) (lf 837755296490422296))) (node (node (node (lf 112711552835717) (lf 864776897476165660) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362592287) (lf 1130488177992351752) (lf 4362592287) (lf 4362592287)) (node (lf 2105569) (lf 7010555471708161441828) (lf 2105569) (lf 2105569)) (lf 3408183)) (node (node (lf 85232590957989897477251082) (lf 981884780365135924) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217785703672605851654) (lf 138001058545686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16644907208) (lf 3473761)) (node (node (lf 2617548809) (lf 8043735279319965663286) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082829) (lf 1130514568553513002) (lf 114912724082829) (lf 114912724082829)) (lf 1859795) (lf 900805692213133323)) (node (node (lf 12886352044) (lf 954873078876897352) (lf 12886352044) (lf 12886352044)) (node (lf 1826967) (lf 828743704423596040) (lf 1826967) (lf 1826967)) (lf 3285391) (lf 102258474123288)))) (node (node (node (node (lf 106663500726404) (lf 981890277923356696) (lf 106663500726404) (lf 106663500726404)) (node (lf 101717107957927) (lf 981896875664425036) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 8560181037701221892104) (lf 52232909905947) (lf 52232909905947)) (lf 3260687)) (node (node (lf 1543675923) (lf 900814488306352172) (lf 1543675923) (lf 1543675923)) (node (lf 12953575601) (lf 1130525561388253192) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616103) (lf 8781559997477323096102) (lf 61029942616103) (lf 61029942616103)) (lf 3342661)) (node (node (lf 10537312397) (lf 981894675969933364) (lf 10537312397) (lf 10537312397)) (node (lf 128106595147973) (lf 1130531060154433562) (lf 128106595147973) (lf 128106595147973)) (lf 7315693613) (lf 3375473)) (node (node (lf 26941055131685) (lf 9150449853951027707962) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1130534360165761072) (lf 6375989323) (lf 6375989323)) (lf 2023607) (lf 7113965575))) (node (node (node (lf 13221666949) (lf 1008926169741606936) (lf 13221666949) (lf 13221666949)) (node (lf 136352328261814) (lf 1117009263874359380) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 8781316788803793485836) (lf 14832853149) (lf 14832853149)) (lf 3244315)) (node (node (lf 46732801122323) (lf 864785693166534700) (lf 46732801122323) (lf 46732801122323)) (node (lf 6644392003) (lf 1130514566540247052) (lf 6644392003) (lf 6644392003)) (node (lf 135805189808295) (lf 1044943977549987910) (lf 135805189808295) (lf 135805189808295)) (lf 3375437)) (node (node (lf 2886000675) (lf 1008926169741606964) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1103475378334548006) (lf 1663051) (lf 1663051)) (lf 7449944145) (lf 3539321)) (node (node (lf 103915460010125) (lf 1008908577824047162) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027423944) (lf 1130525565012131902) (lf 14027423944) (lf 14027423944)) (lf 2105581) (lf 112157300195339))) (node (node (node (lf 106507) (lf 85768618278940) (lf 106507) (lf 106507)) (node (lf 9224218816401005428890) (lf 137998105485324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 6493992586751244533782) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 10256524826167014998022) (lf 8265123224305089069100) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97926090784102505085681668) (lf 1130525562193559572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8121032805) (lf 3391835)) (node (node (lf 55528894341157) (lf 9150422830154240180278) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 1103503965637296166) (lf 44535388921869) (lf 44535388921869)) (lf 13651122103079349665842) (lf 3539327)) (node (node (lf 1958055) (lf 1008911876358930496) (lf 1958055) (lf 1958055)) (node (lf 46734814781461) (lf 1130534361642156102) (lf 46734814781461) (lf 46734814781461)) (lf 210014640521278) (lf 981870486713761816))) (node (node (node (lf 112161729912964) (lf 900805694495195164) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115691405495) (lf 1130494775062216712) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 936849888569327652) (lf 7181475939) (lf 7181475939)) (lf 3440955)) (node (node (lf 102265051635858) (lf 1116992771199516724) (lf 102265051635858) (lf 102265051635858)) (node (lf 15503777987) (lf 1103496267982045206) (lf 15503777987) (lf 15503777987)) (lf 61030076801067) (lf 3375461)) (node (node (lf 7046750217) (lf 8265123229802647207990) (lf 7046750217) (lf 7046750217)) (node (lf 121510062301381) (lf 134702523875376) (lf 121510062301381) (lf 121510062301381)) (lf 991349) (lf 1008892084880637963)) (node (node (lf 3557187603) (lf 981894676641169480) (lf 3557187603) (lf 3557187603)) (node (lf 14161600663) (lf 828752500516749320) (lf 14161600663) (lf 14161600663)) (lf 3449251) (lf 119852807651352))))) (node (node (node (node (node (lf 286731) (lf 100062269456408) (lf 286731) (lf 286731)) (node (lf 12550824099) (lf 9150593976835685220424) (lf 12550824099) (lf 12550824099)) (node (lf 2040021) (lf 828759097586614280) (lf 2040021) (lf 2040021)) (lf 3211529)) (node (node (lf 647179) (lf 954848890023739420) (lf 647179) (lf 647179)) (node (lf 1581121) (lf 134702523547656) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 828755801064947750) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 1286173) (lf 102261695397940) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1130493676758532122) (lf 40136939708425) (lf 40136939708425)) (lf 13355938164705535279146) (lf 3539301)) (node (node (lf 1333122667527831560) (lf 1008906378800791606) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 130305886822541) (lf 1130511270421233712) (lf 130305886822541) (lf 130305886822541)) (lf 2007253) (lf 94564711235595))) (node (node (node (lf 4630585349) (lf 1008916274136809496) (lf 4630585349) (lf 4630585349)) (node (lf 100617327796375) (lf 112157300392012) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224209946) (lf 6124985642184786214924) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162391)) (node (node (lf 10134659219) (lf 8043600165833586163756) (lf 10134659219) (lf 10134659219)) (node (lf 12953559217) (lf 1103463281961631756) (lf 12953559217) (lf 12953559217)) (node (lf 128108608643271) (lf 8781560002974881234992) (lf 128108608643271) (lf 128108608643271)) (lf 3293511)) (node (node (lf 4228112411) (lf 1117002666804314164) (lf 4228112411) (lf 4228112411)) (node (lf 13490512009) (lf 1103478676735262756) (lf 13490512009) (lf 13490512009)) (lf 7449960551) (lf 3539313)) (node (node (lf 11068532859376786292772) (lf 7822338323837052616762) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 134705074077790) (lf 1712209) (lf 1712209)) (lf 17249018041) (lf 981884780365135883))) (node (node (node (lf 581639) (lf 123152416636952) (lf 581639) (lf 581639)) (node (lf 34638576115739) (lf 1035947768177016922) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 828752501322055700) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 83417800140907063963435012) (lf 9150485875051465343020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13624729795) (lf 1130488178797658132) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 8560181070686570725444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178833)) (node (node (lf 12013838499) (lf 123152416636980) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 138001058676774) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657385143260479536) (lf 3416479)) (node (node (lf 8707709976289488486540) (lf 900825485301841984) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1103496271069052996) (lf 6107586627) (lf 6107586627)) (lf 2007229) (lf 1008926169741606923))) (node (node (node (lf 24740152582149) (lf 7822257242551085383708) (lf 24740152582149) (lf 24740152582149)) (node (lf 12953559213) (lf 138001460928574) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 6493992588950267789338) (lf 15101321425) (lf 15101321425)) (lf 3375413)) (node (node (lf 153933305790484) (lf 1008900881242652716) (lf 153933305790484) (lf 153933305790484)) (node (lf 7822338331541218279556) (lf 1130488178931875862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121032777) (lf 3211615)) (node (node (lf 11544076420) (lf 900819987743703094) (lf 11544076420) (lf 11544076420)) (node (lf 12248998395249496195084) (lf 1130534359494672422) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2056439) (lf 119852807421963)) (node (node (lf 3288702993) (lf 1116998268758081600) (lf 3288702993) (lf 3288702993)) (node (lf 14295916693) (lf 1103509466014089296) (lf 14295916693) (lf 14295916693)) (lf 141303889002688) (lf 94561490010136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865381221548056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387172460461703188) (lf 9150620998433449492552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101239497) (lf 891813890416492552) (lf 15101239497) (lf 15101239497)) (lf 3178765)) (node (node (lf 3288473613) (lf 9150566931048665137180) (lf 3288473613) (lf 3288473613)) (node (lf 21475369008) (lf 1130511267736879112) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304280644) (lf 882806693175001126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 156132597514252) (lf 981890277923356724) (lf 156132597514252) (lf 156132597514252)) (node (lf 57729796874309) (lf 138001058578458) (lf 57729796874309) (lf 57729796874309)) (lf 7315742821) (lf 3359083)) (node (node (lf 10994736873683535806474) (lf 1116992771199893558) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854107422429315212) (lf 1130514568956166192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974903) (lf 102258474123275))) (node (node (node (lf 10000343173) (lf 981896874993221656) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925142) (lf 981901273710936148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 7010429357724455305228) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293463)) (node (node (lf 12013723795) (lf 9150404810258172526636) (lf 12013723795) (lf 12013723795)) (node (lf 17248559281) (lf 1103473177566429196) (lf 17248559281) (lf 17248559281)) (node (lf 135805324288199) (lf 936853188446388286) (lf 135805324288199) (lf 135805324288199)) (lf 3457353)) (node (node (lf 6375858207) (lf 112157300195380) (lf 6375858207) (lf 6375858207)) (node (lf 13490495625) (lf 1130507971080994852) (lf 13490495625) (lf 13490495625)) (lf 909391) (lf 3252619)) (node (node (lf 95119232770189) (lf 954865382295502906) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 134706147819630) (lf 6510223437) (lf 6510223437)) (lf 2056379) (lf 981886979388424203))) (node (node (node (lf 4899086345) (lf 6862963500321660567580) (lf 4899086345) (lf 4899086345)) (node (lf 1414164371814629402) (lf 9150621011627589025888) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338127) (lf 882806691967041556) (lf 6510338127) (lf 6510338127)) (lf 3227943)) (node (node (lf 85771907383428) (lf 918828889097732140) (lf 85771907383428) (lf 85771907383428)) (node (lf 8338874188302428700867) (lf 1130496974890811412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7047274597) (lf 3375445)) (node (node (lf 12013887651) (lf 1117019159478976564) (lf 12013887651) (lf 12013887651)) (node (lf 119860459299010) (lf 1130511269750145062) (lf 119860459299010) (lf 119860459299010)) (lf 958563) (lf 3539325)) (node (node (lf 1450151) (lf 9150503900445091135552) (lf 1450151) (lf 1450151)) (node (lf 14295916739) (lf 1130534361507938372) (lf 14295916739) (lf 14295916739)) (lf 9445858999802391134396) (lf 7114358795))) (node (node (node (lf 81000834017446539126980612) (lf 9150422815860589019164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35738356244535) (lf 1130480481410842632) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 828753601907441700) (lf 1843421) (lf 1843421)) (lf 3506485)) (node (node (lf 50031738740763) (lf 1116987273641754668) (lf 50031738740763) (lf 50031738740763)) (node (lf 954875284611965060) (lf 1130496975025029142) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638249672) (lf 3375457)) (node (node (lf 15503646887) (lf 918834386253217846) (lf 15503646887) (lf 15503646887)) (node (lf 12249124497688531337228) (lf 1130507971483648042) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2056419) (lf 774704900767711243)) (node (node (lf 532529) (lf 918844282260521032) (lf 532529) (lf 532529)) (node (lf 9003002017000365523092) (lf 1130534363252768862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907) (lf 94564711235608)))) (node (node (node (node (lf 1335443) (lf 102261695397912) (lf 1335443) (lf 1335443)) (node (lf 34638307581975) (lf 954875278302806092) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475966664) (lf 7674728314962298044424) (lf 136354475966664) (lf 136354475966664)) (lf 3162383)) (node (node (lf 5436219409) (lf 1116978477548732444) (lf 5436219409) (lf 5436219409)) (node (lf 106115691389105) (lf 1130514566271811592) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304034852) (lf 999900283486847014) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3547567)) (node (node (lf 10537361549) (lf 1116998268757737524) (lf 10537361549) (lf 10537361549)) (node (lf 12101532530700077023300) (lf 1130514567479771162) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 893005) (lf 3506539)) (node (node (lf 102815948431523) (lf 7822284280641524072506) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1103509463866605616) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 119852807651339))) (node (node (node (lf 11074117765) (lf 116554944118808) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 9150593983432754987092) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 7674512144379207122956) (lf 15101305051) (lf 15101305051)) (lf 3522841)) (node (node (lf 7748434236364146507923) (lf 837764095804915756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 1130500272888872972) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 999906881764573252) (lf 127008828350631) (lf 127008828350631)) (lf 3260747)) (node (node (lf 1835200) (lf 116554944118836) (lf 1835200) (lf 1835200)) (node (lf 128107132035209) (lf 1103509463061299236) (lf 128107132035209) (lf 128107132035209)) (lf 7449976937) (lf 3449251)) (node (node (lf 130304007577765) (lf 8486484160886587736122) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 1130514569895690302) (lf 123709085556937) (lf 123709085556937)) (lf 2056413) (lf 109957874253835))) (node (node (node (lf 13422895236) (lf 864776894657495068) (lf 13422895236) (lf 13422895236)) (node (lf 9224227824150620029098) (lf 136347495776356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913153249393756454942) (lf 1071957876316946452) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457321)) (node (node (lf 954848892909928580) (lf 954857685714108460) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 1130507970007253012) (lf 55531042054213) (lf 55531042054213)) (lf 7047258185) (lf 3490133)) (node (node (lf 3557138469) (lf 837769592960401462) (lf 3557138469) (lf 3557138469)) (node (lf 14631395522) (lf 1130514568285077542) (lf 14631395522) (lf 14631395522)) (lf 811091) (lf 3441023)) (node (node (lf 1564843) (lf 981890278594658368) (lf 1564843) (lf 1564843)) (node (lf 14698569923) (lf 1130525565549002822) (lf 14698569923) (lf 14698569923)) (lf 7449862207) (lf 864776894657298456))) (node (node (node (lf 112711552966797) (lf 9150449837458353291292) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341815) (lf 1103472077786349576) (lf 4228341815) (lf 4228341815)) (node (lf 17248821457) (lf 7674638258362913259556) (lf 17248821457) (lf 17248821457)) (lf 3424567)) (node (node (lf 85232590957989897410068490) (lf 1008906378532012084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736546106405347334) (lf 1130507970141470742) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 61030211084363) (lf 3490145)) (node (node (lf 7046750245) (lf 954863183272247350) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 1130517867088445482) (lf 112713566560397) (lf 112713566560397)) (lf 1859763) (lf 918820090991050763)) (node (node (lf 1466419) (lf 954873079279550536) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 8559955857719852957704) (lf 2023623) (lf 2023623)) (lf 3318163) (lf 105557411659800)))) (node (node (node (node (lf 1089541) (lf 105560230330392) (lf 1089541) (lf 1089541)) (node (lf 101717107957911) (lf 9150566957436944203852) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 8560226073697495678984) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 1812111379) (lf 981879282806980652) (lf 1812111379) (lf 1812111379)) (node (lf 141300197744817) (lf 1103509461182251016) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273252903) (lf 8560226090190170095654) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 12684861581) (lf 1008916274136809524) (lf 12684861581) (lf 12684861581)) (node (lf 110514274869385) (lf 1130534358689366042) (lf 110514274869385) (lf 110514274869385)) (lf 7315497005) (lf 3408241)) (node (node (lf 26941055131661) (lf 7527172404258653405242) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 134702926594110) (lf 7449731147) (lf 7449731147)) (lf 2039929) (lf 7113965579))) (node (node (node (lf 13221798021) (lf 119853479051288) (lf 13221798021) (lf 13221798021)) (node (lf 16644513974) (lf 1008926170010091610) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 6051225687487578062860) (lf 15101305045) (lf 15101305045)) (lf 3277083)) (node (node (lf 29139004497941) (lf 864785693569187884) (lf 29139004497941) (lf 29139004497941)) (node (lf 13356277955) (lf 1130525561656688652) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 1071965575314260038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391821)) (node (node (lf 3422904355) (lf 119853479051316) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 1130496976098770982) (lf 58829979623499) (lf 58829979623499)) (lf 7449944113) (lf 3187075)) (node (node (lf 130303739076749) (lf 1008908578226700346) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097868) (lf 1130531062570352702) (lf 15034097868) (lf 15034097868)) (lf 2105565) (lf 981901273039798283))) (node (node (node (lf 221195) (lf 85769020932124) (lf 221195) (lf 221195)) (node (lf 9224227823600260169882) (lf 137999045009434) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556818512) (lf 828753600967917590) (lf 193520556818512) (lf 193520556818512)) (lf 3309867)) (node (node (lf 10256632915856606773254) (lf 981879283478380588) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926681079912863791333380) (lf 1103509461987557396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258185) (lf 3440987)) (node (node (lf 94569074278532) (lf 8043645207327418089526) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1130525563401519142) (lf 42336231399437) (lf 42336231399437)) (lf 2023669) (lf 85763786211339)) (node (node (lf 1958079) (lf 1008911876761583680) (lf 1958079) (lf 1958079)) (node (lf 1531287650685304900) (lf 1130517869235929162) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 210014103650366) (lf 1008892084880637976))) (node (node (node (lf 112161730035853) (lf 9150485866255372320796) (lf 112161730035853) (lf 112161730035853)) (node (lf 12953575611) (lf 1103475376321282056) (lf 12953575611) (lf 12953575611)) (node (lf 6778806339) (lf 1044936279626416164) (lf 6778806339) (lf 6778806339)) (lf 3473723)) (node (node (lf 119857237680274) (lf 900822184887795764) (lf 119857237680274) (lf 119857237680274)) (node (lf 126457260597442) (lf 1130517865746268182) (lf 126457260597442) (lf 126457260597442)) (lf 61030076604459) (lf 3391845)) (node (node (lf 3288637449) (lf 981884781036519478) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323589) (lf 138001058758704) (lf 130306155323589) (lf 130306155323589)) (lf 958565) (lf 1116978477548142603)) (node (node (lf 3959873587) (lf 981894677043822664) (lf 3959873587) (lf 3959873587)) (node (lf 14966907031) (lf 8560027915313891016712) (lf 14966907031) (lf 14966907031)) (lf 3482023) (lf 6711312408))))))
set_option maxRecDepth 524288 in
private def p24310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe746ee4d0382fe2c8a043c08703be37422f8c5830be1021e0ef8de7010d180600880548be307ec3004087810e16b42d785f111c622dc0bc8de901de29d4556cd33002e00440b145f18a5235a2043c1e3010d17b606d80a1013a2b1a0d1c1a3155a2aca2f4c5ad16ea344c5b940879ba235a46f38d5b0b5e16b414c81d7050a04cc10a8107010e17b46bb80771b0a0d4c2f485f10126363c5408a751a0613fc0f689d88be336446d245e99b222c5c57d8a970142024c6cb40878b5a02140438399073e0e941d18ddb1bc617a430785f10c9f2f7c6798be08be316b41a98abb06b2008403645ed8b5e0a64142821503ae01142d685ed067a0d5c6e980191a663644045861b0be2193c0bc8a811bb6367609e84a302d517b62f68179152d362e397864e8bdb16bc14c8285042a075c6ad804500c617b46c28d8b09fe36746d2c17914e629d40508d969b3b16b40498d8f14ea340c0f388e29b172bbc6ce8da51b1517b603180451bd6022c30c861b0bda17c432c862b1be22bbc6ce8d8b022a37ba6f8c063027a13fc0bc818f033e29ba6f7caef159e2a046f6c0e501b537ae049808f14dd37a60b9817914f1068e0d1819f1649379e14c813300aa37966dd80111a65182639786089bc7011430b808b073e0e8c0bc8ddb8b5a2a5c6898a929ba3356c0ed8de31bb635a42d68aed1ba204b45af8cf30a822d6a6f1c06103ae2cfa6e8c1db15da37446b48ddf0b5e0a6414282151b2d378602180dc9bbf16b41cf83a31bbb2d5c6898b529b2f010c6cb4ddb8126023c53e8d631561374604d80a11ba1376604b808a8c030834300824e9baf1d4c33c4dd588e604da6e9c093011e363c6d58a6e9ba334cc5844abb8b5a344c1a98abb06ea2f526c5c0631b16365a6d2c1d7012e024c0478b7715022acc14c802d00ae01f41db8136975316b45878da517512ab60ce8aac9b9f00bc02b4da59b4a35ca6e6cb5709462f426e5c7410c2133962ae85b119ca1ca26e4c6030bb9371e66b86fc9b8b2f541ff8be49acf15746b386fc9b8700dc03c4dc18e8219626dfc6170e7e183a6dec02d00f136ee2dc85b71b7300b401781229b6f0e7c1d18bd08bf31aa404585f90c4136d62f88db38c36022a6d8c08b05ea186c6d7c72f0d4536b632986eb0d4d369e2518da69b5716b46b24da9823a04ca6d3c2b905f13696098845a9b4716b41cf83a31b432e3c6898b8a9b3f344c5eb4d9d813602846998b0a99f700c467d4ba58a822e926cdc02f00a93666397862a9b2f022c30d85f10c56037a6cac5411535364e2a08afe9633150458c4d9180be01845854d8f812e024c54d4d8d961a04945794d8b961604945774d55823a3552313c73f0c4d362638d863e9b072dfc0bf8a889afb16bc14b8221050935a66b481d1173935a66be8d690b7216d40f181d7038535f66be8d69036a2e746c18aa503b6361e0bc8b669b0b045c6b94d839afa00dc02a4d81806e35fe0a181649afb35a46bdc1d11aed35e63a0863a9aef16e42da8d7583ae071a34fc73f0d3d1ade1ca80470252022c30d85f10d460bca2fac63b0e821862001c0f30c7618fc2f685f50c321adc0458003068935ce2d785ad020135c60458d6f8c3617c431580dc9adb029c0714d6b8c5a1c6c32846258e8218926b4c1db03a22d9c5ce817302c22cea6b3c7530e5135961ba83528bef17dc3294d63805a01526b0c7551abf1d1c3884d5d8446038a6abc5af0b5a355a0b3ccf317dd05860b0801302cd356e2d782231ab30a641424d57815a04126aac03500f1354e2d683a1073a35465ee8d1317c51c8e2a385ff8bfe1c8a6a7c03300b135362ed86038ea2180c3a1c7430b6134ce2d785ad0209336e2c48cda9a3f0ec42708d1e8bf7093c33c867b0c0617ec33387310cea08342d181770431180669986788297052c0a6857a8b4b0f8436b85a50c021cea6a5c0ed0219352639886030ea2351e2c485dc9a8b1ccc69ac7470cd117f639a85fd0d220a22231c5b108c634d43a24d43829200726a0c6030d1934fe2c785dc9a7b180c346828a9a771a34339c7530ce534e622f8d378da234d63a386f08cd719ac14585fd0d2134ce3a986669a63083c684c5b11a1219aa697c57d0b491cb6396855c9a5b191c369c7370da518d630086349a5700ec0b14d298d9e1b6e3a986da9a4f191c692c7370cd5348e13485ce9a4317642a287510ea61c7268fc5a11a3b117c68dc7350e6e1bca68cc58f04e6086268bc25903ae343a1fdc3ff07f602da68ac2c7069d344e1638356819f029c0674d11819e005c0b2425d8b5e098c12e4d0f8b5e0972686c2670b9d12be38d862c894f129c257857a9a1716c43808d098e6e1d220a4c147029215ea683c33500ad341619780569a0710646798cf49a03029c0684cff88820e4267ec8c104c6267267dc33700b133e623583c086630cc402c4cf7876a1a7c39f86c688e311dc23885ce99eb2a5c20f8a9c99e30b046784cf388d6116a678c371069d33be2d882890e8a1d1c3474ced889209ac2e74ceb8892173a674c42319cf16c436d8ce58ea61d0a671c511067e141a670c57d0b46124439986ff8e8e1bfa66fc5b10cc61c943a5442b88a610ac1cf85d899bb0cfc2144cdb8b4633662ed873119af1d4c3a84cd58afa162c2d24cd38a2e0d92668c1eb0a32069a2d0c57d0b41333e1d683b11449) (q (ReplayFast.packedGroup 6 0x1d466df808a82bf00dc0d7814502bd1cd630c808a8beb092404585f501e11b765b58249170519ee209828e835b16bc0d681988bdf1824309442b849206321e3c061031901262fd82230092355c2dc85730ace16d46c28d7b078d04062be8e18809310ac0248b2d0446355c024842b15d216b42d78101022a2b2407282231bc62c9440087f11bba1f8a215caad04450f260f2828e878f08d40ea81cf038d09e613882888093060c1e4857d1c321cd439b869102fe054c1118d570bf601242158d850cb6378c13c8157051e24546ee82a916d509e611181531b0a196c2d685af03060f242be8e190e621d4c3a887330e8e1b7433d8589004a010445188e30f1622dc0aa81fb049e094413c818f078e012c3f843c982fe054c1118d570bf601242d78d85085617bc0ab865b116e23c41e48237117d196e2dc85b50be3072c0e681c88bdf17ec2d78951120e384411b8915051e09c434786950e8e1a5c33d875d049e15542ee442b8ae6159c11781d11b050f2613885f0878f196c32c872f0e8217bc30c808b08560f1c1e4800e8be307ec2f8824f02fe35024d8c7470cf519a601d81648447088c56389bf0cd22c341118ac702fe05e45838b09102f00ec6bf466984462b1c6cd8a750cd237d433485fb0ae6159c40b82a9045d205e33485fb0ae6159c40b8961855208b2334c5fb03a219a440b85730ace08b4584817d163a16a412148178bf60894587466983a2073c6fb46158d9a1a2c30a41b5836a370a111cb0f0cd22c1c1118a750bdb00c402a44139c061a42111c4130bda17ec2d78907122a200413880e51622088c57344138bda2c3c1218817082629d240bc6690bda17ec12187e301ca2b9c11285a9161205f458e47e38b5e205c40f82710be119a62f685fb0b5e19a45878243082629d40bf8175161a2c246be822516222b9c072881704e2207a209c0b90b6e15842b888390fc60fbc2098d4e907336ec02a46698bda17ec2d78907122a2c3c13882431622088458481770b522c722f6c5ed14ea2c3c3348b0705522c340c08b1d0edb0ce402d46698bda29d441c80548bdb17ec58782370172297c2d78961102e1db4400884d0bda1d1c39984e31c3117b60fd804114be17ec10a86690cf60834127825102aa055c0ba8279031e2c2432d82250e5e2b9c31585ec92c3039457382250552221e5848179161920e605c85b90b6e15842b8803f006e0fbc09187e3100224e4060885e8fc71f8c05f80c3110d1f8e41c80c50fc523ee1838b128b47168c436c5b10e661d1c3a246578cda1c9432b45fb91f621b413b85fa91f716b44c189b10bf637c46fd85af11f62b1c080813116fe262247dc5fb10da258447d8df11bf603946ff82a9158a2b9c5868179030a038c5848b1d002e0fd40b884ad1bf12b162d689830b5e355c08081311312113422d8b0091f723ec2fd85ad130637c46fd85af14ea04040988989089a116c54e48fb936221b42fd85b70ac215c44b08055006200cc1f7898d11f625e40ad80c3159126c62d685af175217ec6f88dfb136226fe6cd8a7493632c3c1548b0d030a2c742d4823e92c309dc404486d92c22b145738d6d12c22b14573886d07ea2c6a436cac5158e16b42d789b90bf637c46fd844d137e205c2018131136203044364ac5958a02a46994ac592c22b14203823f1bfd2b162d789b11aae258456289070b5e030c40b45a58afa0f142d24d1b9a3611824b0c5af12b617ec10b8df11bf625845878b09055207746fe49618b5e16b44b08ba981520454081496192c216bc2d689b9020204c44df8b7f889a116c56e49618b5e241c40b85b70ac215c405c80e5018626c41f78407080a08fc6a78a888bf717ec4b08b11174208e415485af120e16e42da8b831c26361459781cb02ae22da4b0c1db03a2258470b8b4716fe05cc59649618b5e356233cc5af052e0a122fdce1b1c1217ec33c829912c119e62fd88fb1c1217ec4b081fb049e19e43a987311c3a264c7058ba89c3b160c2c485a309ba263270dc5fb11f6299c2fd81fb049e19e43a98667041a056c4c64e198b12168a70bcb0f03a234cc6c28017002235dc0af4e15802e00440b24e138b7216b42da85af03c604146c280170022057c02a81c7151605e40ea8b4a9ba337445a14e0f8e8e1b722fdc1ff0bf6383c2c1824f0cf21a0c3a986970cce1d74106815b14ae34fc2d68a43089a102c5254e0f8bf625447088d3f1c1e1d52708c5ad1282113420589468bf7163c2be85fb1c1a168c3998e0f8e8e19ec5d64e0d89ba252a2fdc57d03fe17ea704ce091a7b07fc69e4e0b8b5a260c226840b1311382647d8e0783f634f669e824e9c0b07bc1444d3d9a7a19e2701c7370e69380630f808a9bff2bd46ab8b0e8da31d1c3684df38b0607ec1074df1850e16bc6f98df09bf716bc6fd4dfd963e2c342d685d716362c666798b189bf737cc4cd4df9963e175c58d4df796122c442b985670b5e2b9c11a82171be6256a6fac297161d37ce13b827112c135061448d410cf137c6139895a9bdf07ec1064de7976e0e7c5e04de38b5e066400b8d329bbb06241548d8503462adc0d08b289b4b16b42d780a90236040a5d6c1ff04ee093a5d2c57d03f6093c33c87530e62168a585cb0b09fe2c5a043c1df03b635a40438b4702e605e40bd8b2d15122eb467d8ba499eb33d453a4d5b8742) (ReplayFast.packedGroup 6 0xc2c0e98e53177a04a47284e5383a60c2c1ca805f0082049c728c08b0c361cbc3518dcd85e20bcc17b82b3057239246e68be29c9f07345b74e4d83be2f02725c3f3176937fe2d68cf31775369e0ef8dfe82830e8c17885ad08b601046d382b3057239246e6814105ed39262d683569b4f0e8c2d6845b00820be42518da69c8f15045c54e458a822e0a0b1c1631c8716b4720c46908b538fe2d68cf3172538f62d68cf31c7707345bb4e39839a2dea09fc63b0cb21acc09f4e37873207746a84e338b5a074c714ccf31c51377618883b495f306441fa8af897bb16b46ee4b7f87e62f4257fc3f317b92986530853494d3371457f4a6182f229760be8b7e8323049c02f8a6882830c2c2338bde827f0924093805f084235ec27f8347032606441ac851f001204ec0a0813f0336174c078810700d2339452e8a611c4b00dc04047118e221d1c3aa85d89c27119c5f54e1187e62dca705c3f316a537766798bd49b4f119c5ad42bb85720104045861b0e5e1a8c15d4ba980be049c020808b0c361cbc3518b75167e369c5b983ff1751369e0208da69b6b33cc5f54b1d96f607545b3817516392f3e0ee81d303b238ba5d4caef14d3028410b8d9682c736d40b18a69179e2f245de8ba91bb92f26705805f024e2f22705c08d012a384a5e4cbef0b5a344c5eb83a30082022c30b873f0c1e2f245ca854117ca36ac5a78abe979316b46898bc917de2f5c1d180410116186c39786a3039e2fbc5eb83a300822d7c25182f6979f058c5bc81d5179d2f262d68d1317ae0c1c1858bc919e22f92534cdb502c62fbc5f08a6901262e540e88bbd039a2de427f8249039e02545f28bef1c1614b42b785670b5e271402784c10646268a705cb5f17de15bc2b385af17ae13246dbc4a3138929a60b18be114d22ef46db8ddd83b62d7a6dbc163175307445d44a699b6a058c5f7839f00be0104093808b0c321d0431d86590d6636dc0ea8a6916f136de6da816317de0e7c02f81270082022c30c87410cb22d7c6db8b7909fe092409e81929b6f058c5e7cb5f039a2ea60bc8b948d6f13ec67242bb89460be20b1cdb51c66058c15d86b7179e023404a81db17512f3e0b18db51c660aec35b8bc1158e04a402f80410b5a022c30b873f0c1e2f3c0ed8b830a822d3c5d44bcf839e0aea35bc12900be073c71d81cf0bae2b1c020808b0c361cbc35186170e7e1b1c30785ad1a262f745ce86b70b5a38445a7c19f1b6e38d215dce331b6a2f3c15d8093011a02545d481d11c710aee6da8e33179e2f042d6835705820acc6898ac70252017c020808b0c361cbc35182bb03a238945a784a31ba10aee6da8bc1008237745a582bb17652f3e2d6835705820acc6898ac70252017c0208bcf0116023404a85d71c212f3e2eb861b0e5e1a8c5638041179e2f726e8cdd1168d1ade020830b0b5a113417983b505660d641aa416382c61adc0ea81db16dd1ade0b186b703ae07346ffcb4b1b7f05e45c14bc19ad22f0235bc16316de074471741639c6636d4563812900be01042dc85ad0b6a0d4c1ab83590036005415982c11bfe07540e78dbf16e22dac35b80270126382c04580650c2e071c39f860f00de058c0d14dff9bfe073471b4e3b8126025471cce311b562e4a71bcdb50bae2d9c0bc8b9c9bff36d46ff4e35804201ba719c41f1c662edc0ed81d11c4538ce20f8db51c65387e0498e1e9c67175c5f14db59b6a074c0ee8b951c5705e45af4e278726010415c830b05e936d671381dd03a6107c094805f0b5a38ac68983531b560dc41ab82b31c6214d424c8e25169f01041d08db5169d38c6049808d156d2d3e02086a305ea0c1c5a78179170d38be5b58e2d82f22cfa715c1dd03a6388a713c1dd03a6107c2d68e231a260d5c1598e271c532d6c0bc8b929c4f1adc712cb5302f22e2a711cb8f1c4305e45ab4e1f83a22e3a70ec00b05e5386e0ce80868d6f017c04a830b0d6d38662eb8b789c2f11cc1e04e13957e36ac5f24e11958636ac5f54ba9977a2eec55c841f1751382e5bc8ab316ee107c6d58b749bfb2c146fe8bc09c132dbc5bc8dff8bae2dea6fec0a1049203da6fdcaf715f635ec1a54b138bae2c4a310c621011535f62eb8be094d3092427f841f084235ec0c88193068e29a42e98d7c9bef2f742eb8bd69beb2c141cf8afa9aa316b46a84ddd8b5a2ed45de8d13083e2eda6dfc5e9083e2de26dbc35906a5369607280dc95bb2c0456e8abf014204240784d9f8092360e5858b1e869713fc1a54d7f85e2159c2b884008c1318243654d7d828204fc28f8ce49af70924005800d01ee0d0c0c94bcf85e60c1c5e748fb85660b0447d82f29ab7344c5f04d539b6e2f741cd8be29a83185c0454ba99b562eda5bfcb9909562e2a5b6cd1317692b266cf8be08ba3175c5b742bb89462b22125c4ff1372063c1a4834b0496174415d42bd89fe26e215dc51f05760af46724b2d96da06b4596472b8e8e1cac2ae46538ca61bac31780de8a5714ac4c14b25849209ea58ecb7b035a2cea589c4ff17c12c3e0108023156236945664ae98082009c189805295cf16b46ad4ac9860e0bd2563c3a51aa52b165c1821715e5187e30f818d0cbf1bac32f4aad955a2c7a0d6c14503592ab61248b7a8fc7049c02f87e294bf05944dfc145038d1aa634586a8917f047406747e384f603c434486eb0c81))) (q (ReplayFast.packedGroup 6 0x298402f80410a02022c30c87410d66185c39f860f02c616b45338bbb178217545db8dab169e2ae2533c6dd09420294530805f00821404045861b0e5e1a8c30c87410cb218ec0b185ad0b5e09244dc80f701ea002c004809f020e06340cd819f033a299429882f894cb2b945618b3b007601e236ec4a1028207545b786dd16f6058c7088a6a8dbb05040ea80a516ee2dbc2508b7b14c2017c020808b0c321d0435985ad19e6175c53344a183ba05062808df502821b745328b671c162be20a0c5670dba15bc17884c902c616b40a084a11695050605286dd14c2017c020808b0c361cbc3518a6516ce050457cc5d716bd29960bc85008dbb029436e8a61824e37fc12546dd8dba14040b1805f0082022c30c87410c7619640bc8b4b049203dc07a8009020e06340cd819f033a2ac46e18b228dbb356c280c0a50146058c2d68b930a021b745ce81db168623845c5852b03ae2dac27f817d17320c8c4ff8051108123860ed8b43173a16e42d6856f0ace16d42d782f10946132452389b716da062427f818b171e23846d581c68dbb140413685251c991406051850114c2028c5c1812700be0104280808b0c361cbc35186190e821acc0528b930b5a1b740ea8af919e6299a36ecb9d028237da280c0a31706049c532816300be01042d685af011618643a0863b16262e2c29581d907e62dac36e850117292c4e0518b83024e058c02f81d916d61b746be80f701ea0c1c04d809f020e2e1c568803d07da0342052c0a302c616b42b985670b5e02941ca839907262ec46a88e3703be14ac5898d1307fe2edc5ab8bd7179d2c4e1ca8b1297af08d457d8b1d8492085c4aa452b8b5a3682052c52b163a35a42a080a4965b05e46e840a5814a028c2958b1d03b635a4723805f01d601045a18b2d011604a46c683ff17292cb630c87410d662cb45b6c1d716d52cb62d68d13171e058c02f84ff06960d2415b817d075a2e1c5cc831d13fd2c765b685410a562f5c0ea805f00822db45968127011618643a086590c7603ac58e4bd796da15042958d8716d92c765bd8aad16392db6051852b014a29865c18b8b173a0fcc6d3452b83be0774052852b024e04941258bb507fe2bda295c0a5014614ac5308b4a8a57017c02080a50a56022c30c87410cb218ec5b6824916392db60528d5b0a552c4e0bc8b528a57028c0ee8a611685029605181630b5a15bc2b382f117ae14ac0ed8d69099215040528b428a57028c5eb81631b9a07542958b6d17ae37340ea816301462c4a6e6c0a317ae017c0208dcd0116049c7228bc09b9b186c39786a31b9937de5c18b9d1b4f175c5ca4bd783be028c0ee8bd7024e369a5ebc30b00be01045eb808b0c321d0431d86591afa2c741248df582f22d2a6bec05f0082028c045861b0e5e1a8c30c87410c7606240b186dd1af92f5e5eb8d5b83b238b25ebc0a3179307645b54b6d824e2cb2589c52b00be010404586190e8218ec32c8b13163a0924596c54117812c760b1805f01ee00240f4818c8a5716b42d786dd0a562e72589cb6b0a822dea57ccb830bae2e72051c1cf014517462e88b7a94d7175c15ec5ad0b5e2f5c5bc8bef1a26092415e8be094cf058c02f8bef16f22f245f085d585720d2a295c5291371092e09381291779028e0e881630b5a028c12581d31bce14ac5b6424b95f2028c1258dff1779092e0518a671696058c02f80410b5a16bc09481d31782022c30c87410cb21acc2958bb51a262edc0e68b6f027a092a295cbc11ca22d2a250c0a51781028e57c81630b5a15cc2b380a30baa074c5358bdd1a260ffc11a8df50942377c10b852a94d716b422d83a31c2517562d681d3158e2fbc1d1839f1ab637da051c12715f2017c02080a303a6022c30d872f0d4612840a08e0b01462be4093805f0082074c045861b0e5e1a8c25081410b5a112c0c88cf314d112862d68db48147074c72a812700be01040e9808b02c616b42d780a305e2344c2508e5704922c4c4dc44a1824e017c020808b0c321d0435986590c76058c58e8d51049204f46bd834501ea06341ac8069020e066c03f8ac28147058c2d6856f0ace13246fb80a3014b128c70e40a38c321d0432c863b024e058c02f85ad0b5e2fbc5358b1d049204f44dc80f7031a26dc2ea80a50146144c2508ce48a0326e427cc0f709f214042ea80a50146339257ccaf916962cb40b181d31782392c728c5ad0ade159c17884a3099238762948a4697531d043594af995f20e541cc839303a6354257cc127165a058c02f80410b5a074c04586190c361d04397863b0cb21acc3518dcd15f22bfc7058d1307fe06446fd81cd17512be60e9805f024e0104045861b0e5e1a8c6e68af916a53736020830b1b9935f670e80f6965b0e9c0b1805f008216b47288bb1165a2ef45a58bb50252344c5db81d31782022c30c87410c761acc72c8e5a976316b41cb839315912cb672881d31bee395402f81270082022c2d68d130c321d04359863b024e058c02f8b2d1cba092407a810717620d2c6be4bb19ca62ec272ece5716392cb630c87410c76049c0b1805f001603dc07981750492041c7298b2c9cb70d2c7274e598b5a344c5db816300be16dc2da82b300160adc0798bb302fa05d40838bbf165e0c7401f81b5071a0ba272bc5d7039a2de272acb5f0bae2d9a729c2a90265394602f8041072a) (q (ReplayFast.packedGroup 6 0x107c0068a7d1516296c09e824909f2064a024cd91001a16b45408b75167e01140e98b7b073e013c04580491c11013e5ba8b7b073e2cfc022861b0e5e1a8c2e8804f16f10126679804916ed013e1ff8b730572058c17c40498122358c559400d801a076c027400d8b5a16bc00680dd01b5003600680490146013c0eb81df035a35a471784ff1c41036e06d80a383a2013e00685ad0b5e013c5888105003215c4006804f0092028c5a581d516de13fc0ee8bc08147028c6df804f8146013c0a081d503ba23842d68d13001a16bc07a85ad0b5e03740068041161a364458f80930746022c30d872f0d4623ec72441418146013c2d685af01b6037608280a580320d5a027c00d0092037402781d51022355c29980dd009e075440885ad0b5e0414054809b0146221c6ab81410082029457d8ad916ea03940308167011638dc563864e82cf01046b740a581ba013c0ea88110b5a16bc08280a90136028c4438d570082018c052808b073a0e7c1c98db517dd0296006804903aa1284020861b0e5e18ac05284ff0bd1029630d872f0c5601044db404f81ba028c00685ad01b6355c052812b009e2bcc5828cf31b2502960518141014a388429540a581ba028c0a080db014a059c1ce839f07260af45f541679bc6066c03185ad0b5e0414054809b1ae6041c4438d570082022c30b861b0e7e1cbc307862b02ce05e4587806b156206bc681416780822bcc5688349168502960b38aff0149050606e80a3001a01240a081d51022355c4438533102216b42d781050152026c6ab82f11aa6003402480410576018c045861b0e5e18ac25086b309fe26de6d28ae48d6701042f4cda5159d12862508b04857701045ba8afb15b201840728d70835b2e3c5b584ff173905062d68e4101ba028c0d682f11aa600342d68b1f161a2c5c58481411632013a0a0c063001a2c3404982ba81bb077447080a301b6355c44385ad0b5e041405481d9013601040a085e9167e2bb45668b5700c2039406e862d0e3618744db808a8bd314d42f481790d6526de05185ad072638a2359c0a314b9050605185e902822d0c5a98535095606145b141418146036c6ab88870b5a16bc082809b02f2028c5c78ac515e605040318d968bd307742f488e10146221c0ec86b31c45238600685ad1c82013a443cd851c611ace15c839b00c616b42d781050152026c6ab80410116186430d87410e5e17ac3158e2f0d662bb46d28acc8d6716b42d781050152026c020813d001e008c0bc8ad08bd3077405180db801a221a051c00d009216b42d781d301462c445e081050032036c27f857186ae2eda06dce4f0147073c00685ad0b5e028c06d8d1301eb0d5c58a80190209036e05181d3001a012407a81cd01b62bfc2b884ff16fd15c66ab8b7515de04ac0b340db839a16b42d781050152026c6ab800d0092010402780a502ce17a45ab8afb15b204f410b80e501b618b438d86510a4e05aa0b3c5ad0b5e0414054809b1aae0034024804100c60e7c27f8b3f159e2bbc072821701b618b438d861d011602346c28ab2814b003402785ad0b5e0414054809b1aae01045bd8bef0d660184563862d0e3618740b3808a814716b4720856703a60bc42b880a30149059e0468166902300346cf46dd80c2365a07ac00d00922c7c58480f516151ace0208b0515ca0d245b3453382562c1457d84a189fe2bba1a4c2171bd906b66ab8d7e82cf3614561416396f6128c59f40f5835a05d458340a5801a37e2051cd570801013e095812f1602355c58d400d8b5a058c0068093012a028c0528e31172636ac70f81df1ad2076c4708b431716075c5b584ff009e05f407a89fe814b0744051c00d012a024c05284a1039e0d240b1800d0126023404a80a502ce028c55c8bc1169636ac5db84ff0a020d240528bc102c60034049808d012a059c55c8dab176e13fc2d6804f02fa27fc1918bbe8a032d2c5e085ad0ade159c2648bb50946291a051c0a3069300340498095014a0d24250ce3f1bed0d26727800d012a38f40528e571c71059e2d6856f0ace16bc5c98bbb17d638ec12489b909fe14c45ef89b71a26073c26440f586462e62052c1d3001a024c5e48b830147092400681630b5a16bc0258810801b028c00680a502ce35a40ed80f502f2377a0b3c1df014905065c7839d1729029600681630b5a16bc1a484a1158e05040528249137214cc0b340a5801a128456380a50b5a379c5e08bbd1a260e8c5ee44a183ba14042d68cf30d6638ac25046b3801a12840bc8ae68bab067c45a45018692003405281630b5a15cc2b385af177607741248b5b0a022f546898bdf073a29a46e28217046a2552280c00d03ba02941d08e3317c912860ee80a3014a2e4c00685ad094214ac1ce8cf31729128600680a501460e847198b94869300342d68bcf158e050415e83a3073e33cc2d68ac8857b16b40b34141801a2b1c05285ad17d62f941d1839f17ba344c5ef40f59b462e72006c0a30a02003407a81db165903d60ef800d8a0202940b1805f008216b4530814103aa022c30c87410c76196435984a10dba175407a8bc1176a344c5db84ff06960d24005800d06b203cc0c781070336067c03f8ab881eb298402f85ad0b5e09244dc80f701ea002404f80a1020e06340cd819f033a2aec5328dfb0bae13fc15e83ff17a1175636e84a1014a) (ReplayFast.packedGroup 6 0x14ce0068aa48a57003454e4501801a2a6a27dc00d152d13e60068a9289ef003454744a1801a2a121d4c00d15010d2e0068a7c8693003453c4341801a29ca18fc00d14e10af60068a6e8577003453a4247801a2a2a0f6c00d1541079e33681e18e4a198a0d6c5210385068e29083888333114c6cb418d88d204d20b3c3eb01b1058e22d83d1086505063758688827f074400f408b8d161aea033c73f0c71007e033801f001a16b42d781050022015454b8a8b00c635cc08a81071b0a355c00685ad150a29cc6f58a6f14e2010c0958029027e01ac30887410c320af40458a9b073a33cc54e413f801a066c0cf8de31501019e0e781cd003e355c2b98567046a16b42d78105002203ac03385fa81df0034544406780aa003454b8a8109fe074c552404f82b6338200fc01f03aa013c0ee8140809f013c00f81cf1706003454581d516de2edc2dc85b70b6a17b402a8b2f038600bc0168dbb0066067456b8ab903322eca027c06702ce019c0d68249003e07540c681271b2216e42d985b50b5e0a1c15885ed00b601540e18013002200bc0168dbb01de07840f68215164a1a2434386850dd61c6c3a086410d7219740278b8f15b22af40d18109109d013e09385ad03ce35ec679804f027e0d2c6fe413f827e2e7459d813b02c507b62b78567047e05c42748327097d079e124812715ba107c2eb8dfc83c308940714067831a007c0ee806681df077400f4067801a2a142d68aa500ce03ba0d6c01f03aa06340068a8116ea2dac2dc85b70b6a17b402a81c3005e00b46dd8033159e2acc0d18b7103330e3c084835f10a106360e7801e81eb00341548a88809f0e4c1cf8bea803f013c00f8b09161a003453a85ed02e62c1a027c01f009e2d2c5c1800d151617b40b98b2e8147163c672409780620162033ccf30319013e00f8097009e16b467980f503c2028c0c68d630bda16e42da85af00cd06360068d9481eb003455280f51739013e00f800d009e2a5c5ab8b8f0bda05cc599404f803e025c027818d0332358c07741998b7216d42d780ef0bda019e0e58067033103be00680ee831b028c0068aa501eb17b40c640a3801a16bc54285ed0146004c016865b0331028e00680551509013e00f800d035a013c53e8b3f048e108415d404f803e025c0d681e7073e013c6b180f4809f011400f81ad012e049c02f80a305762acc047804f0115079e00685b90b5a16d42d78aa516f62ab45f785ed083e070c59d819d116906b60068a8516d61284123418d96ce05cc59d41638492017c32c813f031a067c561409783b2025a06ec00d1bd229f2051c01f01460aec06e84a10359028e2dc85b5038e15cc2b38235001a16b45408b6b167e2de4577841f042e058c4534097803e049c02f800d012e2a5c5ab8b75008a04f41248d6316ea2e3c0068a970b7216dc2d685b50b5e071c55e819f011e22d40c686590e821864045845317c233cc5ef838d072a22cc5e883a906c622c418f8bc4812f007c2d6809719e60d2425082bb1ac609242d68cf3024e017c00685af14fa037467a8a9d008a04f41ce80a30e821864342808b03ce07b44cc41e78492049c02f8287164a0854071809b01ee18fc38d865d03ce063215dc249003e049c02f85b90b5a16d42d781c709ee0aec0cf808f116a1e0c45b841f06822d7c045813d0c3d13de00685ad0b5e33d42ea8a6e894309242d68cf3001a16e42da85af150a2e5420f85ed03862ca445a81a1156e10860168d06869316b46798127001a2a045b58b3f16f201141ce841f1ac6003454085ad19e62de402f8ab3011e022c30e871b0dd220e409a845d08ad0d0e30e808a812f007c04b8e43048d0af61c98dd8848f358c0d6c5b90b6e16b42da85af038e0e340d682490576091c5c98be5033e107c45a42bb8b7216d40e385ad0b5e2adc55f841f02c622d2123c5ad0b5e0d7445989a9033e107c5ca41ad8b7216d40e385ad16d62acc5bc8b77083e0d7446481638bda068a04bc12700be003453e8a9b15022a1402280970726092409e808b0c321d0431d8659031a066c0cf819d14de29e401b8d5514e201e404f810701e103d60068aa501df175c54e401f839a007a033c01300a901263a8806e803f15bc2b385af003e074c0a08127024a092c5db8b4b16de2f0457b83ff09fe13245da8501094603bc4e2401f9b22003402481d3028203d400f8a8b17420aa40b3401f8ae6159c11a85af0492007c5ab8afb17c6011409e80a1042e256c298865302d5007e2b98567046a092400f85af035a09242d7821709422bd46f88162803f09242d685af0f4625544ad8341094213fc1a180a116ce04f40c880df0c5a18ac38d872f0be6197431e800f031a03c400f80670336041c03c8ac2835b2d9c27f8df1168e058e154899a81eb074c0a085730ace012411a85ad16de2dd459f8aef16f6085c1cf80f51c320644679800d150216dc2da8b7701222acc016816307120c7c02c4163805a20e403d40f596f6298c2d6856f0ace16bc5b984c902c625644c08991048e10842e984fb09ee339206ec5730ace08d400685ad0b5e29f45398a8b19ea2c72024c04903a6050407a80dd02cf20e409940dd8ae6159c06e41419b06088a07ac00d0b5a15bc2b385af14fa2a2c54b8aa5049213fc4dc8cf507fe13246db8a9281bb0aa411680db8c02038a051c6590c76)))) (q (q (ReplayFast.packedGroup 6 0x9ac2908077038d2e76139828a96d7160c5b54b999806323c1838c908e431a1c3904b9585f613122c9c5931727178c2d54b8f8bd62e2e692820c970f2be42304b8399ae176a5bfc64f07bd2d9e5b38df296f711241c64b798e6634d46f94b7796ce083a5bac49116e718ac3364b7183f202fc1074b6f83f2083a5b6c57d04ee336a55bcab70b612dae68485d496cf197439e8d2e96c715f447d4b5f88fa12425adc4d909212d5e061820f16a72cec5a54b4f81862d2e1e283e096870f8459fc20f1677197436c4b338be617fc2a247238e4617ca597c5f30c56123a596c63b0a092ca64cd85048a9317cc2ff8548964b07ec6984b23889a109258fc3d108652c7634a8756963717fc2f94a6994d217aa2d1caa507bd05462be85a2829f053c0a8857a96331bc42304b1780c2380258ac18519312c4e2c685da96230aa40fa4b0f878a1092586c47d09292c2e5828240961307ac6774b078bfe1ce2582c40b026d08e614c8238960300841ae806c95ff00ec06a4afb8c1e01aa57cc6590c212bde04a839315eb010c6b84af3807e0592577c4850b3615ea576c3a309360bd2573c50515cb09b40c4825695bb194c3ad86e10c7614a42818ad98aa21762173c40308120b9a56bc1bb00f92b466928690959f09f41008256959b138c26c894c88f711ec2484ac988c219643ad4ac78bc6173a562c5890b4902a605480fc81a7036400880d2958714a42ed4abf8c8a1bc255ec5150e852aee1d8846495730b1c17f4ab78c9604421b4c2d506d12ace2478ab18d0e1c4a53ac2110ab212521b4c3ad12b629d41b4495980ba01844ac42ef8b0617ca172c2e5002a0bba556c1f90cba0832552c64f0c212a862268460953b143c4ad4a9b8ab2123a54bc6d10dfe123c2ab83de94f3143453c4a93879a0fba547c51711c12a2e34286f08a0f144c3a186230a0d2a262ce8400950b1674117421b83f209cc10d4a818be618ec2844a7d8cfa34946f94a798a52141a539c43d14e529d631186bc94e703ec2184a71889a109a537c05f00c6172c1e28a6b8dbe29a636983e094cf16246974a658e6634ba531c3af0a2e0daa52eca5d041d298606683ee94bb15546974a5b874e117a523c3cd085d27fe07d89c587a210c24dcc2630b9d26de209828a93530314088499b8c7617ca4c8c64b0b6109463a181fb1bae09424c0c1fb04a12386031805d11c1256e0318061116925660ac81a892ab380c38948fb90da34ba470c3af06d523267018d2e916b11f428445cb878a10a21c4c5cb0b9a0e22459c03900f522c66e586a0910f189c3074851805a01ea427c0ad01c520e605680fc871f14841c7433180660cc2408c0a9022a03f23a9c09100560d8c03741b98ea6355408e8035037606e409c80d90b0e11c23d1c33500b51b3619986cc8f0712242bd47539aaa047401a81bb00f603642228587054d1d4622385ce85970b2c164857a8beb01842fa474f82421d3c153c2af054e173a3a7c11f08e207d403b83be8e0306ec380474d864e0162151c2a30b9d1d2e13b81928e930084188836300a617be2f7806c8e8f00fc1764745888a173a3a0c2b505e51cfe0fd824c8e6f0d8c036472f80360592396c20d1a6a1a3c14441bf829205920dec1bf037a173a14dc29b04851ca614d85ce8e4b375c3a1471b857e0b9a38ac01b05d11c3e09280a104651c361f682ee8473085411c4709856a0bd2381c471026d1c061c1807c838b04940508de0838307142e581c08df314542fd46f7857e0c7417546ed9a161252375c5b1058b199414542c3858a0b0c2bd46e9806e06fc1c3807c8dc7189c6f046d78c061762328c651095e037a366c5a909e51b162ce822c8467366406f422b845615b411946c39b5a0bd235fc0a101bd066609781988007018c001404980ba012235dc58b174910ae030842a8d6702546ee46b1808e3672357c03b1a211ab62d78d168d47017471a469d801a33d234dc03b01b1014e0208052892715fc24944958afe1252078c05f01e101be02e806e831f01840c740f380be03ca07bc05f01ed0bd602382f480d70174035434780c60d1a179c04705e50be602382f885ef011c17b416b808a05aa06fc04301bd0d16031834480db01740364697875e334a108c5830421083e2c1820e8427160c10943e58b020f921f1c58107c50f862c083e0841b160c106419380c2064a1efc58107bd125e2bf8496891f15fc24744918afe124234ac7370e591a2e39b870c8d131cdc35646778e6e19da343c7370e0117ee3a385fa8d0b1d1c35f46458e8e1912341c73f1a8119c639f86b08ccb1a5c34a46638d2e1a0a32ec6970ce1196e34b86648c971a5c32546378d2e18da32cc6f90ded194e37c86e28c9f1be436b46498df21b1231fc6f90c91026639280988c771c9438a46398e4a1b0a316c7250d5d18ae39287028abb1d4c2ae46238ea61c3a30fc7530e11187634586ec8c371a2c36646198d161a722f4c7410bd1185e3a0869a8b631d3c2d846118e9a16c22fdc7450b6117ce3a585b08bd71d242d8455d8e52157204cc6230131003e2f9800e8bd317ac007427b8492049c13d45d58b0637ba12cc5af04b110c62d68430886716b4219442f8b5a10ba1f7c58707dd16ae2c285aa84bf16bc12f425b8b5e096a12bc5af04ad10d62d684348ba70cf409f45d1801a376a2b8c0331a09) (q (ReplayFast.packedGroup 6 0x6844ad476b887a09943b54d7f9afe16c271cc5f30c762e9271bc261158d337e0ae8212919b143c4664aad955a16c2513c261040209f412c48cf944e147428d88ce944f23b428f8a26919b144c28888cc8353337c0d44e35818a37f2719c2730dd537f65a18dfc9bf309cc6fc4e318a22143c51442cd859a1222717c26d05112d6e5ad83e29c5b160c47d475d858e0d42162c2c50eb938ae23e850f1a161242567c47d0a1e2b3a714c5990af526e62d789b892af37cc10781f912ad2986076887a919311141718a608cfb19f42c488c89c47099c5634e218afa15fc4a64ae384e62b8a4c0c0eb1301387e00c801501a9387609180b9041d386e1d884e50a893866061820e8b4b16242d24e138b0a17842e7467b8cf634ba2d2c0c30b4922d628788b49c23188c38e4e0b8b1e09cc2ed4e09817203ac0914e018b321322592c583164937fe27085a0845f08bc07fc0ad01fd37f66978bbb8e6634d43688bba9bf7156c1f04d519aa204026fcc66b16dd2a9655283e29bef357c6fac71f0a8937c61d885449bdf11f42834ded9a4a084a263c4c70e6537ae1e28bb09a530f142e58d2907bd0f561ea80e11511013e26e804e9bd300540b24ac78b0a2b1a6a2c271138533560fc80c51a8a3352571c9b719a92b6e692820e95ab2b6c56a85d715c5379e2be85811275377e2968b128fbf030c06287de9b8b14546ddc58916c5266e53c850d1335354e2c48ce092ab255453c4bbd828a0592540c50f15012eee1f08b5b8ab6083a540c47d15012ade2c080c5156d2c362c488fa95bb145452b486d90da04024ffc5150a1a252a2fac1270be9000604a80008a0f1454283495b8a1e3712470c3a71b7518c618686308e2314a438847cb8b0e2ef23e0c50d15b91cde04887368e9302443a447bd88721ef21a2c39306891ede2248d528f67143c586479b887a27fa351c08d0d451e061bd81b10f0201f23ccc35306a20f3416083ee8f0300541a8476b81f610c42bc8d0e8d83017c030898086d7349c107436986d21e042c1850b00c6017436085f30f32160c28585f30f661f2c2018781075a142c031805d0c720db43cd836b0b0617ac701876a86d70b641b5476b8f822eec3e246c18f02142c470863905dd0dae031805d08121edc1d682d306d61b0436983e501861daa3dec0fb1b551ece031806114f2142c2c1899a8f37105420887b705b21eca3ccc63906d51e063c085830a161f3c4cd806300c229e23c0c50b0f361e6429087810f791e6e285806100ba05740d4865b0b0616c23ccc50b0f161e064ad847d0e261a1c28346bd840208b2283c15b16b50da66ef8de90a0e1e44285806300ba14843cd879f06d21e4a283cddf0a0e1e4c2908de88a0f141c3cd850b00c601741b586bd0c46379a283c79b0a0e1e4c1d784090f31141e6ef85410afe018c03085210f02141c3cf4de983d21e026f3c95b0f3d377e3cf85291bbd378e031806114f21e7a6efc50b0f361e7c4ad84d91abe1c7c2a3447b899e056428e847a9bbb050c0b84ddb8a2a123a6ecc57709892c1e2a58b0702012c2e14c8b0a9ba304f40b54dcd8076035a6e2c2d91619370e28685170a2a289a6dfc51911b1134626b84d109c229526ddc30b1989283629685291419283e27184d3141d36de49089f5018a21ea6dac4e509c6282a6d6c7210a8d36ae1e684309b4f15ec1618487890e00721a2c2b706b60d126d2c4ab05fd368e2cc84be8d1714b42ed87570cee1a2c10c85590949368609a8bb70265367e28d848e9b3b11141f74d95878a0f7a604c6f108c930166028c0902e62ffa57ccaf908c92c5e21680fe878f0f1c32f8b169b2702746f04cc7825a378260bc447182d331666283110626332a662ccc5062a331a5e1c3131785364628a85b09b1b105c6c3c445182f0f2c1f746318612305a30ecb070a890aae22b861d0c610a8e15582a29b07099407f4d7f8cba084a6bec5a11a8b35141074d7b96e6125a6a4cd4902010126015819f009135c670d83a889f7174c27d4d6f81f6080412c4c17860a305a6b4c47d0a1e1242263cd350425130e26385690985356e1838cb49aaf16242ec4d538a4201dc1c84d518e66350669a820c9a2f056c2ea4b7996f20402688ccb1181d34363358df29a0b009c02982df0c2e181a658c30b062232c2681c6050d3e0bca67ac8b100d933be2cb8237172533ae2ca85aa8e5b07e43964cdb8d1e334e0f7828e97df2dcc10646518ca205aa5f5c58d08be1bbc66b852d0bb12f961398d3f17c70a24332875c97c334d41074bdf9a4a1bca5eec43d0b9d2cee59d8df297af05e40ba8c728003182c352830b05e600040294bd584022f461318258805b00b402c434f85820d3a5e7c26519d51afe09286be97930f4c166857a978b046c0544bc18256037a567c5f30c76140a442c63b0dc121761308ace8fc321745e087e1018622125e0c0bf018a20da42ec7ff10ba030449b4bbf8b5e09842e74bbd879616742bd4bbb89aa04025dbc5e51a1929d616b8a7507c6155c2ad849516e6083a53ac6d50db218ac32e8a74976b11f42474b438aa615545a14ab987a210bc55c84008e2314342268bb50aae154c3888502976b11342868add17612ece28a84d705ae2a5a1eec55707ba125254dcd250d0e2a6c1074ab38a2a14a423e8ab30a052ec62268422974b149c24185029743) (ReplayFast.packedGroup 6 0x23340ac8529114d23362bf891109b2391a453c50f0afe06ac56747eb8a1e135c16b8b7e892b143c26c81ef1b5a2d7a230c27312f9058e0c8858504ca16bc07d843d0f361ab4225816303ee0804104833d026e178c5df8ce306f6048c13f80b904b6062445a87130c7634943ac820f1d6a23da0c8c1370b2e0644230894b131a21240fc8495080e290c5ab8a38892b165c4c6894b03f216142f188cf04ca03ec21e83d10d5a2efc219820919c60dec09180b91a6111860c881370b2e178c2c288cd08c2101c24a85830bf61d5413287eb089a3bc475a89768fd725fc41f8ed3145d125649f844d14f111862c281370bc623340c8859704ca03ec21e879b07a21ab45df844b086607dc104833d19c60dec091827f0172096c0c48d3108c1064609b85970bc616140c884950fd6233c2bf85970bd6349436989831882101c4534c41969e3b5a453c9791c7623623f5c50f0afe099420385eb1dde34946208c5d02ba229c3f58c6783f2386262ecd251716084c0fc80c3100931064698c4112e912560c8857f026e178c2c284951d46233c5c344958a1e06442bf8265080e17cc3158eef113e24cc0ac847d0a1e125416b840d1239064609b85970bc6161413280fb087a1e6c1e88bbf089610cc356850b067a07dc10480e319c60d341b9837b1d3e048c13f80b90076096c0c481d503b207346988190919b142c5e788cc919f142c5e788ce9307260c71d88e2988305747304a79929623e42948eb50eb217fc70d840d124114be34386f288c3252c47c8a791ac23ad20c8c461114607a40ac8c7b188231b463b8c7518ba319c29780910321118645a87170cb21182671c351002a101c6714ac9959217726e4cee51ac2177a56cc553031214a456c850486db0cfc1b64553889a095c687826d01d637242a984249de70ebc57c4ef18a52392e22685810bf6392c3aa8ad89ddf15fc2fd87430eaa1b6c3118e8f889a11f429485df1d1e1762776c5f30c56141a775c1890402095c770c26d161115260f785489c9711342fd87430eaa1b6c31185df164614141368e4a9be3135c6f8454989b2151a0d5c33d03d615fc2d8865b0356019466885f30c561ecc27f82d11dc21522774c5fb0d1e0f22476c50d11d93b9e16884949dcb11f42824b7382b62dca771c34d1d3d2dce5408b7316bd2fbe5f78b5e8df718dc37d4ec79d8e0a22770c3a707153b7e16b84d7078a2dfa596c5f308fa2cb276ecad1041d164624185910a4e05a42524edb84ca1ab2442c5cb110a140a76cc15d171d3b5e3f88e3b10113b5616b8e509da7030c7584ed1952e1aac18c4e43867e0b646ca8d290daa03ac31d8e431a1d3b3e36d86fc9d9b15fc715495b8b02342c4ad4ecb85b22dfa764c0c3167d336666c8d2e9d8f17fc3494b0789c607bc5834ec18a8e1c7c760871c9d8b07a42a34ec389c607a45834ec19abe335c573454983d6152275fc6db08493af636f86d31b293aee01c81229d730754110825699c7035403e48cb9196338c46e4eb7818634c275ac5290b1e176236bc58f0a521b5a759c5fb0eaa177a5cac59917293ac60fc8d309b130bec6d140f18c721b52007c0f11b12003a68ecd1d1a5d339e6738b0e80fb01f409146bd84fa1af2757c3c519b93ab6294854496470f145914dbf8a1a36fa345c58f0d153aae0fc858b04313aa60f282889d4f29041e28a369d4b0ebc1d889189d4711344a04ea1875e1512436c57d10d93a7e103820900392bde0318af69a63160c6984e9d83d623c274dc18904b53a66167801c9d2f076412b4e958e861b6c66e4e9385820d42748c58916ed2c4e19f87108c3b18740804ae7890614c45738b1295170d94545845e9d0b14347424e8f8aa609b428284251c9706247254e8d8a1a233a35ec59d0d7939be0ab820c99c714a419f8ce30aa2140c0c4826d0aae096c0758cdc97630cfc4cd85f30e86062431d8cd704ae09b42a845098e861b6c2f9863b089a29c45d880eb0aae154c2848dc9031239ba214c0eb0851154629485030aa2176a330c1eb04ca19843488cd1031238bc12b4e8b818a0432744c157150138b62c58e2c9d0f17ec347828e9d0b14644784e8391da23a4525815d1d031354670c58919c139fe0758a2691db146428a88ec8e5b07ac0ae872c99c3040467087330ab2350273ec6530a361842263c4c7020139ee2268dc89323160c4c84e7982ba39aa73bc0bf1bf139d64c2827313b539ce0ae8aac9ce301440744adb8afa2b6a734c55b1cd12f8605c8be09cdf09b412d4e6d9a3634ba735c5eb1cd3349434382111cd212521b5c1f9017e0dac0884adb9c5a17ac2aa8ada9c8339043d94e6985a202e41f74b7596ea084a733c2010506095a732c439079a398e01f803b07dd2ab62c18aac974b14c45d28d61162539866928a809cbf160c2fd45fd8bfa168272ec1e3051d396e28e85fa9cb3056c3964b7f976a2dfc3824e579a162ed272ac0c307c12f3e2d78bce9ca30f142d14a6583f21cac5324e4f85b22a5a672c15919c10f761ee8ce49c9b030c6fe4e4b81d6096a723c15d1c5539162af8563097d390e0c488b4967f2cfc1f245978402217413e8597046e07541164e4196e6084a71fc5891c592f8e5f18e0a8b4716042d147d981861f6271ec6d90c6e03a271dc15d150307e4106436d85b214442c086110bd62a04324868706da))) (q (q (ReplayFast.packedGroup 6 0x16c432e820d02ba1eca007c0bd001e111c103804f0af2058c467850911e102f6103857f02c6254433788a2801f013c10081ab040e16242bf8107048a0f7421286b711c61e2c3c488d9115a0f1422688a91a5e11fc24087330e621b447078cd71b2a0f845918d4705b602f40074425809e06ac2bc8a730896162473643dd809e06ac103858903ee15fc08382450f3e1e7445189390a3a0f744a08ea3078a383408087330e621b44707872b152e335c1f08b2308fe120416d8d47013e003e093800e87bb013c10381ab0af229cc2258d1b0ead081e38e8206869b027c3f14207869a081c0d5804f040207dc2bc816307ba22bc472844d0b1e143c20288c70a520ec426b8d2087bb111c474434d82c6081c4a182650a1e3bba103c4250356111c02782010412081c0fb857902c609943de80fb0866112c0f080cd07ba0cf422584470a1e23a400e8405069a231c2a988d091d311f428787998afe39e21eec47d0a1e0f7447e455385aa0eac54544258356111c287804f03ee15e42bf8163084a154c0ae88c10bd616c469886870cca02e414783ef05a22be42a18bb48aa7111c23e850f0afe39aa212c50f0afe058c2a941e1888e0fbc09183770f31013e0b1842503c2013c461ce8314a1013e49e847d009e23b40f0842502b623a46a984db080a230a49ec42502c623ac474c04f11da078422383cb0a11121e2cc857b090b1214243404f83c2109402788e902ba147474081aa809f11f428781ab03c2162402748fb8a1e15fc47d41e1884a251c21288a1127a16240f042e185c20fba49ec42502c625223d9ce2d11591d5e706810083c311f428781e0884b3714212471d8afe143c58646b78a3a15fc586466f8a3a2c32282c51d0a11130e2878e3e884b058c13288cf0356111c2618419079604dc212827d02c23a5c22d844d0a0a1424478815b0a523212284c57f0cdd14164a887eb1149109613283cb088e233c2bf844d0a121ab407586b702ba17ac30886530a0a109235bc44d119e099447888af08fa163c35b818904ae09b42ee87550eb2383c2ff8a7109fe10146f888c68d6f1134466450984ca1134467895111fa163c35680eb0a12062412b826d0bba1d543ac8e0f0bfe29c427f84051be2249a284c44d0a1119be0ae85eb0d0e3494109820d0172156477383ee8aa7229477489168a13254447e847d119914162ab8e68898706ac2238163119e09942bf83cb0d5a03ec4a188e51492210c0ae84c301720fbc1688d0b0f65130e72082130cda19bc3158635080a2d7c07483131401078626e8ce48357058c13281ab149a23bc51d8a570a2616040f0857903ee08044c7858f0bf61d541088a45078a142435b8e4a8423263c52b8a7308963ad20f0c1ab02c6293451d8a5711de144c13288d51de229120d5c163119e08444758949035605741008aad131506ae0d58163042223ac4a4815d14a211f4467871d0afe099446a8ea71c5617ec3a185f30bd6132c3aa86230c561a5457387b31316293c16b885d140e06240ea850505f6149426141ab82c60844475894902ba2944467871d0afe09944f088d5148207842d887430892196c36d893d031206ac687421182c6233c38e857f04ca04dc10888a511e211f44ad8579040222bc2a988e5078a1a543ab455382c6154c478495b82c6099446a88e5078a11344b280eb1646256c36f469583f2163c34a4965944e0964457826d03f2163c58e8d3e842304dc38e8211040207dc2bc8163119e15fc76c8163119e15fc132895111fa11f42c7896512860f1434a87578dbe1c4c3ab8e8e92cb058c4a8855388fa233c07d8a7308960f76132827f1d362332108c1370e3a058c467857f04ca23541088a49089a17ec3a187550db62c8c0758a2704b2264c1368d3e8423058c467821110ba06244c4421188fa058c467857f04ca25940ae85b10e8617cc32e86db0c5626240c48553130a07e42c783dd042126262bf87430c4611f44c1c5290a0925960b188cf04ca23f44a1844d12ca03ac59186530eb63ad24b2c44d08fa343c0c488cc92b71b4c5a787f2927b057466848dd92b605744a141ab81d606ac2e548d581f63b6a467c51d0a1e23c2466c5291d6a3584282471d82c628f438e8a3704ca23347778a32919b058c49d826501f6236c0ae871d155a25ec10086ac8c2b18541da48cb8aee368a0cec51d0afe17ec3a18e2b0e3e188c2a3819d1dc90f1e09e83c69153162c532471d8a3a143c46c41e194a22904475836d1449064676787b282c706440b18a4b11ce144c0f08597130e25140f5c58303f217ac6928e6e83c306440b189dd03d6261c0f08407146915765c1871c83c306440b18a4b11ce144c13285810be607844a28ee10402239c12b818902ae33420f5c1630322277447381eb149609cc2948be282c706440b189470aba165c4c488e902ba14740fc857f171d15760c8816313be23a44a3826502ba14742bf85f3155a07844c48eeb19a1058e2ae816303220994287857f0e86335c36d862311961fae0ac857f09b238aa2aec16308fa15fc0c888cd0b2e101c3f588a111ba22a446a858f03f20f142ae86fd0a0d1fae28788cf0fd60574287857f0bd6391c5c584d703f210344b247eb926a0f143f5840d123d233e206893d107a27ec516815d018629d2466c191119a228423e850f0afe3bb2466c4490322) (ReplayFast.packedGroup 6 0x33162908cec918707ec4614ca589960c346624c6d82fa06140c18c6c994715b46ec4c8b85720e6c17c44dd89ba056c2634b73803600641054b578a1e2dca559c4dd16ad0e361c8838d05a20cf4559419d8b5e161c07d819d052a0962642c07b03911c8626b872098f707f405d820e98f32a7c5f3830b17b131de0838bd698eb35042ac849298e302540498b9098bb25340ac88a4988b25140ac88a08e5f00fc39782ea91cf056c0ab88e6988315641064c078b0a13d2602c37507792f966b3848e97c70e5467b8a3697c30ddc1764bd7812228dc1ae8cf4977f04ac6c948e9812a23a25dac50f1cad236e2c588da976313544fa4b8f9112030c4304b8b85f62e0e2c28b1696ff13642718a3a8b37166c11a438b8716380417d84f495872b0c6e38d6896ef078c4c447518b0e09ac3a84b7582b235a25b1c50919912d7e0cb825c8e2b004c38a4b5782b633822d3cc050b4e05e40ba8c788b4f31c40bf8c8a8537169c14d4b2d872a0e646524b238b0e16b421c85ce8c071cac160801e8aa309dc0ff824c8a9f111c1f7454d8a1a153431d85030aa2153c301454d8eb217cc2a685da963b16042fd4b1789c62c5a47cc15702b2253244cc89911f2055c455489982b6056444c4b1789b2134c52a4b0d814203ca1a7c419069d2b66254857a85eb0ae41cd82f495a3008402948c58a3214544624a9780222a5a127c1ff049d2ab61cc83a318892a5e00c82e8858b0b146ef4a8b81820f922eecb1d0bb91b9e71e83e488af115c0798d790dcd29e629482111ad11c861d682d50a8a1c846cf4965958609b44b2498988fa18ac31d8989092129d66fb850294cb00fc3d94a4f8afe2cb2515c51b1455290629081f4947b04b46c94a3787360ae417942a1815a2c5a14ac2a1052a173a516c4391b5528460fd8e9093f7349c08649eb8c7e04324f3c26504b1277e0fd824e93bb0c1c66449b7888e348a4cec5770ad208c24c4c96302a606240e1496583c60ac2000c39500010e3e03b838e8147143c05149638a1e3b924aec50f1769256e19183bc927b0a646d448a7886e229a47dc5831c4123a6188802700a5238e2bf8e5a91bb352c6938df291b726dc2d048d583f602fc5bb48cf878a0304463c3e11a5a352a461cedd0e4522be286851714551c3e07082308ad715ac2b680b68c7b1c3c31e48ad84e223fa25cc4b90af50f8e1e283e29153081408241a79d7a37aa0c5c18b034d229e22c89c4810f128404382bc901707ec3f145d582ae17523f1c271049d1e7e250801f0f3e0d223dec2430459021e0eb8087033e0ea239bc02b0e6d1ece160801c8f3f075c6b8418f89fe063a395ce49003d19ae335820c883b26c4395841d049d1e762c18de6869b09241a6421b8b1e086a391c271051517567548ad10ba9168e2d187228f33008c029466f8cde2ff45eb8c6e8f17055c2ea478986120c54607471d84061e22337c71d0cdd1e26102801c8eaf162466c472d848603ba391c99d04ee258a38ec17f02e6300a36bcc13194605e464c46b780ee2dea128c58304a119be6448bd7180d198601e80d48b4709cc138895c892b1254644817d180d0e3e224838e8aa705a468c452383de2f92284c5a91969130e28b85b0892b05ec0c28c0289030ec41d789ea88ff07bc39144258a52348220dc15d16e90f763018ac287171664260436d9af608320cec579119203ec0ce404f809e081e201800e8323064466e419d8af23b8c21940a388fa140a027cdc5009e081c46782010aca07dc2bf800f088609942d7819d0a46173c2f2841b07160db41ee83c51ca20b64515897308fa028a1b6c93112a222941b689428837003c2bc846d14e50676007813103390e2e467857f147a25ec519847d014614a42bf85fb159e1d5420d8eb4833b003c1db88cf040215fc221838b033a0f741e286110c9e0f8406188211c66202a1eec9db11ca261473a872c833b233c48b8951114a06744a1438b919e236c49d8e7312f5013e2bf800f009e0e2c1db83dd084a28ac52482d91b2a1b4c74685ea884b013c1c583dd001e102400783b71d1a09942128e431daa27c2212c8e511ba287a1eec04f0716003c7468a3d14320edc519857f04ca2ec21dbc4590f350e2e007844304ca16bc2918e12809f081c02782db8262003a108c6ff1be9013e467857f001e235410882db13ce29242fd87431ca21a3c36d82d105ae28441db838b1d3a013a1c5c44301d6172c19e811707150b6e23e88cf0afe0b6c77688a485b7235410888cf001e110c16d83dd033b0f14294819c87bb084446a894302ba250c4218661018637b216dc40913b63b7c4e5421193a6236c51e81e18a520782103c40b001d07860ac849483573afc3a1419d914e168c245819c82c72ea4364404f84ca38bc12c400f801e013c52588e70a26058c6dd8a4c809f003c0278163017a295a027c04f017b16244768b62809f003c0b188ef129a160c289804f0af207dc100898f017a291422686d6817b003c0b181ab088e099407d821108661d545f081e0809f003c0b188ef129a160c289826511aa291422685fb0be61d0c3aa863b0db62b62007c00f009e251c0b188c2809f013c26180bc809f013c00780bd040223dc2c588fa817b058c007804f129215e405e84470a1e23ac0fb847d0f3102f638e81aa801f013c10380bd001e08040fb88ed0afe)) (q (ReplayFast.packedGroup 6 0x12c61b8c2b000a0e6405840059856037c05a8c29009630dc68d800917e6010405780611b66362c6e88215000a0744617821719e902be05a8c2d185607440bb404b9856036c61d81b7039e309c0c981cd185204f419183c1009602bc61e895b01be07d452081d1033630bc0d9864d1b82063c2158c35184630f419b84bc836707d40048bf3155205d46e88c25042a06cc6168e130475064e06d8c3b036e0c8c0578c3d039a30a4025895b06b2037c09e81d1032630bc1b9837f186a30c41cf84ff056e0d1c35a86b91b16197c3a58dd0836f31b40db41e5877a012c1e08521176d06de05b81e500122fcc5548aa702ea07d40db8c2483cb30cc61b839500122fcc1858d1b01be01040e68c29185a07440bb832919d9064e5548aa7054630b206fc0db1876074c61e81cf184e128c619849909de064c06dc00917e605f405bc1cf184d02d60e68c2a81670e541818708815f074c615800917e605e40ee8c2681070afc18e404b877a11041e04005815e30cc0258c23000a0e841cd8395187230d461b842d19e5011605b8c26800b02cc61380af186601146108083016a30f42518005185e074458840838166309c0578c33008a308404d808319f630ac0f281d3039a037c61e8c290c5e128c69040b58166309c0228c210136077c0ec8c2f185204ac10b86dc816700245f980db093201146108043039e30ac67d81d5185201840ed8c2f025636cc6d7804b184602d405980af18662aa455382f70b320c3411940db839e30ac67d80451842076c617812b03aa30a403080da846715ec2548c3a828311741da40b782f21942025c0b7009630aa05bc0b70163074c61e404b99f602dc61e80b1184e01146108125015e30cc04d81df03b230bc61482170492012c11980f707420e5420c8c3919e630da05bc0b1184e01146108141185633ec58580b717e6085c11c8c2e828302bc61980b1184e128c0228c21039a1afc61440b7815e09ec61940b1828202dc17c8017016208ca17cc0af18660e8c0ee8c3c816f076c05b414199f6073c61540b7893230bc05b8c3b095a050213dc3a304670114610805f024a026c6cb4141815e30cc61e83a3008a3084092805f0086026c00c81cf185633ec0ea87350c4230a46bc86a9049203dc20c8357186a0ae417c40b781d602bc02284cb03ba15ac46584bf0aea02da057c045184202bc0a08c27042e30bc1198bf3047307440bc8c2a8283050425d84b3039e348a119c14105f630020f2c0451842074461781cf042e309a0a0c0af042a01146108c2d0282309c10b8239185d050600b8170815f00440f280af00b22fca057c141185600640f282ff02f2309c25980ae828300640f282ff0282074c67b41e580122fcc0f28c27039e30ac19280ae83cb00245f9817d03270c9461d4141808a3084021809b0032073c0e881cd184e30bc614812b00c208cc6d98d1b186e0c8417f8499178235ac6e840db8136005c6cb80b1842a05c2057c1851875012e32081410cbe04f410b842b03ca09ea022c045187a0774613801103a630ac0bc805517e501166a080ad1846017c05880af15522a9c2588c2b039a073c6148c270326012c06d8bf302fa30ec02284a718650116613804507461cd468d8703186d012e0c984b11856073c6138045015a308c0e88c2f039a30a412480af04be350402f84b90e6a0fec61984a301b62fcc025881487f712c461580ad03a230bc05783fb0979064e0568c23096230ac0e88c2f039a30a412481cf184e04f46a0809b003237046bc819301ee13fc20c8357186912c63618c270c022fcc00b80af01622aa45538185187630b4112817109622b62585c173184a15045858c369a8302b46118127185e00240e881db17e630ac0bc8c269a5b0d5c1a8843b086112f62eb8c38897302bc05683a5074630e41fd8c32896b12dc25e857a843f12d425c4177985e04bc61c8c2f025630840938c23015a05dc1548e53043e04dc08c825708b20412588c6c318551c0e0048bf315522a9c6138175185a309458882a9036f06dc0d987029a4730ac61d853f187934862fb8dd09a3702543284d1986061d02685c371077933ee049865180122fca0c0c3331c2d05ae1c982b7068d00263b68c3b0bda30940c087a3186d001e193805a800b04ac0218217000a36cc6cb8d8b001205aa002c005000e194235fc1cf03a2309c617813d042e05ac6b586be99ef30f41cc83a3074a0e7c61b8c33187230d417d8d1308b20f0267ac0e3184133b60308db299cb150461b4c6d855230b2600c01100ad06060c08c2b03a614f461e4bfd87460bda585ccfb155b14fc61d46c382f605cc0bc8c3b184a2fcc2a08cfb186d1ac61b88e92866f10b468943299b5e0bda0bbc84f1846049c5858c2e81b7036c61d81770bda309206dc05b06020cc46188329066e30cc55684a3056a1b0c358821501b52fee53e89de863b0c746d24b319a8a2792555cb3516620d8c5554aed856a2bb254aca8d152a2f8601c858705822f8236bc6d718fe32640ba8c128daf1b5c0be817717f91b5e63781831805125624a86d694d70f14535842297f302cc07e45a78b4e30046368bf90b4e30046368bfa9803169c0c0818302ee30025fcc17b17f1306618583031831338e1e28ce18a223a5266ec3cb1c5133661d7846499a3031469849eb93d61842567c57f159d) (ReplayFast.packedGroup 6 0x1fd601b81648fcb0fb4069446788ce0ee212fc583018a35fa0d4c1a904bd140e1b0835b0a051d162c387448caf098412b41878cae061a28fc7e51452147c47747e58a3a146c46847e382b613641b647d581d6381a37cc4d90961086610c828a8def15fc37c46d98afe2ed2367c1ef0afe1454743467d84de34f231bc1ef1cb117662c58d7c8a970ebc2a5404d84ce09ac02681388b4b1434436445984de236a209c4130201108e0ea81cf03811026294822284eb14a42868b32847b006400a80d6846316246be41fd922e07f426a891283fb21b428a8912833300fc37b417782ee20d406287fc811f03b405f823c809b08c413582630816100c2d2804d011e066444785b911121f5c43741998cbe2544433408f88b22182026c5a50816100c204823104d6098c026808f0fea197c401408f811e066448487e512050666467865f1285023e49d865f1201013633e80bf11861f5473b8275009a26cc3d689ad0b1234bc748867b0e661cc439d855b03fa19147078cd70c6a044c073808f0332365c6ab839f0845013613a8e77017e230c6fe8b430f6226944dd8b4b0d9e1b6466b86370cba03a40738c7b009a06646cb85d9073e29aa3eac0bf101a1fdc14589bb0d1e1b445a5467d8fc616e406287d50cfa03b441a47e38fc620ec508880e8fc737f44218819169607ec07686cf1bae1f8a406c0bf0fee26cc46e8a328fef0a2c34786911a6a380c52e47d796762d2a2d2c403081608c4133826b0b4a098c0cd87d7121e243448b87f70fcb030456247d78b4a1f5c4ed89d319fa233c41047d78b4a16243eb881d103620341e280c5118d1f5e05f8b671bfa265a2d2c87310e221dc42b85a50fad19064c88e8a846308c44978dba88b3197c42a423d93f637ca118c26b13fe1734131894b08061024453883908b2099c1e8823d0b3a2a2455c8243046116e63f28b8f018202fc49d423190721904118423d81a60a1411e85a3189a16e43f2c83b0fca031440145b9989a20e463080e501fa300460542318b8e16e411847258e4a2eb24ffc40b129527060fd8eb6900307ec0ad880092b7056c0fd82710cd5252e13582670271202e13882c481b70b5c06d45ab89de16aa33ec67d101524be13582631296099c28a87e10a1a24ba32fc65f14cd25466fe87d592a2219c06187d492a3031405f880e846312d4118494b84ce09ac4a3c4030271250628a850d109124e628a8832925f27044f188c30445249613b8d3e8b1b0ec41d68a1a89071634241491586123062483c58719b9062e289818a919b05e458a416b86b605aa465c3951a310b8622282e0810f35dc04348a9811a2b42451c439148d01ee08e807a90bf0cd46e748158ace15bc29a84c50b5a344c0ef801e9003143c5f7474d8a1e37223a5c50f1d951cd628688cc8e1b160468446958b061a52164c2bf05920fba155c2ab1b251c262be858312851c0e01d8d428dbb00e4160837705d10a4e149829f0b9d0a066888cba8447088c14046c3801e1afe2908bce8d6b07bc7434223881a249420389390446251c1d88c091766252a316c3251b49149631686f489d313a42c9440f8a2e3a82111c469044506ae07681aa8447088c2f0828192a227fc6dd422393fe252c35a86bf0816254408087390c5a1ccc361891510023b0c451840f125e148411181310501103e7278939081e249416a805106310a0642f840b12a2200435f86b502021ce42ff85450a4a1b0c48a85871272034c0608ad315aa0a0411f422384ce11042e7813104451afe20586be8d87102c4a886b5160d064e2c081928d7f38344a846b58d6a100c49c46b78a4226e235ac801074e1adc4978441081610244a889250b1237fc399873d1c06191436886650d7e217c09889150e460f2448388a3076e1ad43db46bf8b02030435c83e116960f9445183c312820b442908431072203ac032810a8d7314642f546b585a21ad235bc517075a249420a8dbb12a11ad66ca89408447217c2d785ad1ae6088c48380ed1281197e20987228ca3248c25ec90b097a23ca326c5290a5a2962320c20117f1129636280e28907120c29884a485f307a417c462f8afe16044fa42118a2a14a4108895c8abb15742a243fb87da0fea310cb730595164626985908c0300f4386459b889628b22b5c5171de513462c08a68843334ec10c44bd84e60b1225cc58b02a112c60ad84a38b0617cc2d8862b0cba128a253c51d02ba1bfc69a84a39882124223dc5fb0d1e1c8a18ec047063910ae19983b8884f03341f68e9886db07ec1b643fb807a387c175437392320b6448d43579d6a0d1e6e3895c866f14a44b140858d42181c179808500a50ca601d8037024502a60548b1e80f700d403d432389a2283a18ecaed074617e217cc4d90a3214b46d6847a85c7143c527427b85c6367211cc5bf072108ce28a8ab2845b014460941b79d8e151a0d9c1d50b3506a66c1825683270304534417782ee220c05f893282ef0304061885a827b080445440df867e1f0421340db818a2cec1f240b78a3e01a40d440b585a20cf41c740b18b02339a025c5210d6d01162bb8569045900be1cb812f0d050026017874c800b0014022800503ba30f4672800500122fcc0258185066630ea025c1dd187a0014556804b000a00245f9817f184a02be0a18af2809730b42d484731b1a0eea002cc2b016e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a340a842ab825a0aaa460c1ef11811e0e5148a45067e295a37ec6fd1ad10ca60a4878280fb0ca403e48c183d2230233dc1ef0cf51f6616b8ed08e2b143456e4569875a15a2054c35101511bb62bf86ec83230b640c842c38e2a0b0c24447898f121f6230fc61f0e8528ae1d3838888c311844ea49159c6228aa11ec3ed04792136294884c8c63209448a8828847b08f431849f18a3214543f744cd899a1daa4bcc5ad17b910d61f98434903f333c40f49398a2e24e221bc5ad086d0b3e1a982ce880335b422d840092e332a464f8173190524be028882e906313d44184917889a29aa43ac4eb0ab920e629a8a0d1985127e27a849e9063203c0f6482387e61d7445142eb80320baa40fc9f1075e281a404c44708920b923ecc823075e209a3c4c3b1075a20c2339c67318051bee01f82e8893f0c3c119449d887e2eda24dc49b093a127c65f449b9922126c64d467399220c2c64a4631807a0baa0d0cc6f1886068464345fd80460084002458b8c6220e2189c50109ee0c0c27c430f8626162c18a830f1819162e6098311197115763c4858a892314a42ae4281850212446ad8c108b17304c660830b1979131e2908da0892332c41818c0c8627330460883131969064e28a858102b21ae4248819289270ec402880c108ca1bec074442989c615f40808e03148e17aa213cb4b1b2a02e4214426f88fa2f92103c5a5040e2024111826f1c9a25e2137c5a5040e138c08087330dfe2634559815b0a36354426389710ab202e424982d11b0d081e2d2820704de207a103c5a5040e09be271858b0b421cc433987331a6a29841114207840e138c2c585a10e6634d42d2842710e9081e497891709c6162c2d087310ce61ccc69a85a5044609bc1038e890fb109be27185fd1d1209ba103c207125f1694497822294c309cc2fe492f922e138c2c585a10e6634d439e8665125e278e6e1886c922f1694271858b0b421ccc69a89e3044623760ad8a8091b314342fd45fd8b162a042fe81731d55169627185a491371edc3d9804a8fe3056c0ac889a8fb31fc463388d88ad30ec451044b7922e1f6442c442796e2088a1f4c569096d0f3e22488dc81570fa405542e1879e0b821f3c3e7084d29762bf85ea833b11140ce4a598a1a29d222bc12908ad1c8628d8720949f145453c4a478a2a14344c6426f84de22da520c2d705aa20b2508c2fd0991121e2d6848692cb14a438f875512ca151a214c2d1085117062de85c10385283e51c8e35112927fe18d840093f3031459f44b98b3e12e23a2c5210e8918c66528631182a0c3c60d47898f1230441868cba890f0f44243472983aa1ca21ebc3d7085d274e1008ae6815702ac3304729839e070a148c2910e5119f633e801e932f241413889109313038411a45118a220cfc71c48c7829e070a21bc4370b9d1fd61e584008e4b36bc67641b3840209f4513885d01fe06ca35dc5870b5a0f342bd467d89f6021a0e4c04d039115d60e187f5038d12de2ba84b70801166e2c4844d1a3908be100827d045e289a29bc07105d1103e294840e8973203c25c44d590f62dc441444b9932e21b222cc53713f9093e2878988846712e41198a0b12d626942bf851508b221fc26a8a01049e1d0a22cc4b90466282c28a896b08b2249c4d2867d1402093c3338d16849f09dc66b8dd71a7e112c2cd824e8cfb26942bf82770b1e39ec0988a0688b312e4119896b134a272c22c867d1401116611989cb12d6116420184b88cfb148c33e844b0b3703ac5164459940e11342914233901e116425c82331b8a259c49082770d763524075859b13a5116640784b908b208cc4fd8967124209dc08086bb1a921cec075844b0cb228b409889fd1542280a119c9a1046623fa22cc9fb08b114de2268a0289ab03b439244b98972249c4b58a0b13f21454769882a897312e44fa8bb113f512e625c84d513f612e625c8967124209dc29b892116f21d5e06188288a6f38b429b8756897326844a988c70a2a12e24fdc51510d92776294876a8853112421449d394c227f24dbc0ff046926ce2bf8b2e933f161c4db46fd8dfa188c4b149978a2a25462868a089297145c28a89ec820b0414091492f9502054c72e8854903309ac40c44599342282c4e3845912cd231e46389a48fb3245c3ec48e18a3a238248bc0c501821fe248ac2d91045240619f8ace91cf17ac6928a8102a621540f18e8691c3057412f48dd8d6e013a21ac75d0869236e05f8d0c85130a240c481e31741233e2908e22885309ac03b838f02460cf4214470793ea246c37cc5150df1155e3838d6889231a1c2ab8490918f13544d048198a4201dc0e4476b8bfe14545bb85468e0f206438341978ed629cc0cb83d6911304540994877856a0b72438c17314f521be25780008d1705a4269868a90cf10e4549485784ca35ba283c6ff1a6a310428345d983f2176242ac26b00ee14840e5484387da198241dc03d1d7520e641c8c1f13ba332a41cc8e1122a3072410c3b1075e267a386c70d041e156c55245458a061512051c95d1562028a40ec8e71889206e4288dbd0882068a40cc65b0315203e26c8db4901b29142268a4c885b076c00f41a9885a04f609e81a902091536294854c9007098c12b416b89fe05aa3fec4d914511fde15a83d88e23293452b871114890f6602383a31b610f5e1ec83d70039) (q (ReplayFast.packedGroup 6 0x2b602180ad189203660728980815b04743f24043815a323c0cf80fd18be010c62180910ae2300c0728c4903a2323406c8133026e2224083846918d2325c05081a081b302b464780fd18be15c460180e518920fb401e81a9026203620d4c19f01fa317c0568c8f0ae2300c0728c4903a232340218c43012204d4083811518d202840d48c9703430e5c0d041a981220fcc6488395034103f61fc8c4301fa067c1cc80911922011c6b68c49109e31a408480e30136074464681a18bea08f207ec19f03a2068462180ad191e067c0d480fd020e3124014870f094a080c1fc8c9919220c245eb8c930f66299401986d68343310c0568c8f033e06a407e8107189200a4048805d074e0cc4601804107f20fd46488673192e0e845eb8c93058207340e88c8d0ab204bc01f868303422bea07ecc490e1e08540998287053a1af464680fd18d204241a6823d839a321a067cc03004200f41d382c1057e324c648867318ee033a0d4c0ad02d6323a0cfc0ad191e15c4337819f015a323c2b88c03191206a464982c1119a00fc196816105d22ef45d041a9833e041c62180ad191e15c46018c8901222c043098541092a36bc64d832d010613bc64884991c4d067e0568c8f0ae2300c64483a70a82150c64d8c99010619cc196819f18be039411e8c48833f0cb409a816b1892100c25b416b814e210a056c0ad06020c4402d8c02815b310c34c819f03a232341cc8c030082024402e82a1020e1cdc3078671039a074c341802f190e326c0958127192e05ac62f8c69192602b40d4884e854307446468399180601041b1809100ba0f4c36486c7175207340e98683005e321c64d812b024e325c0b58c5f18d20a8464943d38d66117409a419f8d32300c6448c4307a60d8c30986a30a82067c40a8c9a87a732246018daf119a19bc4a78c49155a232c6488b45168e150464d862d07a60fdc3814aad8032150464d862d119632424a7c0e518be232c1fc8c908d33310c02a803118de1db464c848b00b61a641938c908d330d8c01582b505be253c34c4a5d8c6603a21ccc39914ab074c64d4a119ac6310a4efcdaf0e8126061fc8c5e8c2b0d8c30a873692a7184c6d788ca929f1a7c46548f99b5e2ff243ccc890a82326a412c541191120560ec8c868fab325c39fc3f518bd1c362bf8abc871b2b8456f85ce816b11f403b838d074e02d22abc1e902b213642ab46cd8a6a330a362c1230312260225bc4b7104a21e405f891a8ba714a42868b288ab31c74362454d94aa1be44a7453f867e1532299c5830dd50a2629980b91be6199c69a8dd70d1e0a2439f4533889201dc13587d50245115e13880770e461a3c69a89b11be638244ef442d8b021c321d4c50f14b90e8e2c782771cf50af605f8aad16e10ace2768b171985092e2c18b290ab234c2124c90b0df2271a123c41f08ad085e0b08b3702e305c447c88ee82e3056c62e4049802a01640778171002a016400c801b0092085c29a881503be12ac00f87b303020c4a10bc04902e2005402c85ad0ade159c00c801b048e13ec2e98d130f661744264831309ee0c1410b4247802a016402481710b5e12841238d59003d091e29985ad0ade159c00a80190036344c3d984c9062614fc10bc6cd03d901260b8801500b216b400c801b03aa073c0ed83a90942091c00f81dd1ba60cf468987b31a660d4c29985d1062613dc15d8359008e0e8c602812700920af20b8c01500b216b4159801900362b7410b81d502e207740e781db09660ea424c8533094210b427c80610a82374c699850107b20aec679824a842f16bc00c834b1422077c0ec8247075234cc15d824901c6254c10b8340942315bc2b385331422283256ec56f0ace07b456e88150a6613045064add839e12840ee853f0a652b6628c8ec483cf34d436881e684271b4469a82131639079e107855b1ca9062e0f481570316079c3c548bd83de22f256ac57f0b06248245ec1e9117922b6456890a8bfb17f4029493798fa30440ba8c949227184c6d780b3093213b211cc5bd04711fc63f8891302ae22f246bc8d702ae24da569c03f007217c2293c1d50ae9133629384cc8727160c6bf416385d6058c1a242eb87260d6c359407d837a01f2008c01105d52b460208047181d0e8664883a1192d16ae20685aa8e231e0c3884ac5889a34e45a54ab98b5a10ec46749ed954234dc5a5470f8b3a1c3a2b4c569075e27b2559c51909a614b45594a2b85a228aa559cb1b1d892ac622689fc955b349c089404b8f6e012c168833d034d0b8e29482e29553056c0ac889c954f11f42948720816b084405a8a58954b056c766489f82b6056444f4a9382b2056c3f347f390a602fc3f9470f840a1c3a544cbc906a920ee22380cd1076153a494c2d712510d1e29485db09ae0d1a53cc14f190929d6766822294e703e468747038e06123600d8de884270314109848d16b5103e19b8e11081d29064a2884511222dc44c34631906620dc1698828827f290431840878b5a33cc00f813f010e361434e43e781960f9a18ec30506390676132819c8fc714543f14177820e05da4f1c4e313c529ae2948544948f138c5234a6984d208fc158497984d225e21ebc7b307ad29862238011019a04122cdc3b10b3516860628b43177616822a5c5170a95247e1d68ea5123d26de4db8bd0886f179421b4a478b12) (ReplayFast.packedGroup 6 0x464780091892000c601808d004e0b1c1f983f9192e317c015809d025a12bc57a860b074a2ba464d862d1931009e6018001191e0024624800319222e642fe86050d3e189c3a080890742364c39f4001804e0004621402f8bae326a014cc95012200246248029000600f4601802f19260d7458080a70c2619cc6cc806d87e600ac64b402f800200ba01ec571005f325464780030e92300c01e802f192100f64a98736805f02440048c490052000c19383f307f2325c62f802b013a18a46e586250e6e01b40648c8f06b20f6c019871a80570024624800307f200aa013c37700720b0400182e7004e3014056402780720ddc160840505d90006001805d004e0c0418d832f06560cb46488c0315a2325464c809511520e54302869f05ee126c0008c5f07ea00bc64b402780123124001803d004e0fcc1fc8c9718be04b46c984af0c1622a42b88c02807b026c01e8d4f180500f6648803d0122000c0048c490052014c302800118be0fd464b804700ba01e4017c1df005d01e6648800300123124014809100a61814023805d193601e4017c02f191901e60e888248003000c00084af001231245df8c8d03be074443c403d874e15c4339402787e60c0464b80271a9e00f2013c301004e345420c80790137342c64a407980123124001839707f2317c15583b300ce310c08b88b2804f0c041b88377192a310c048839700ce317c6a7802680cf01740048c49000602740968af4807b300c1f9830100123124011800318d200f41ac837106ee32540138c430122317c084809b00d900f668a8a2d05c900ae51e8c5e8023150c29e8a551911002e474860905d5002600580790236366c60180210012323c01e81070016000c08a8c690022317c4538473192a033c01380a706b20d741aa8c92804f0fe4339401180060494008846b192e07143148d79161a106420f8cf119250046050812500061b8c64a8c03004202343078b0100da324c1ac82c105cd0026004808d02c50026083800b08ba004442f80091b9e32546488301072a1852008c1070006300c3a48128801700440338003060204cc083802706b2002c1ba8c4301fa323c01580a710be300a053c8a9011a17ba013c3bf00cd002e0338011001603cc0538d9b0666009c09380d0804f03f46478d9b1806009c64980110602000c083811d188622a4046835f0bdd03ce03380110666317c0798c92824f00ec36b40f380ce0044180800310be0c846018c91008628dc62186a5092a1b5c25780f30369046e08e8c4281fb019c195801081e7046c07e409b910e0712033cc9500220c040058003024e323c01e832f0636300c6488067031a03446808c970136317c4378cc680cf325460180950006041c08e8115188631a401088a90c0a181c0338dcb00da2c041ac8c93108605ac04d8c5f024a0d3c0794127824e058e6cd8c02824f002c0698003020e04740934011800600446478dcf18060f0464a88e90c0a1a7c31388cb19220fe462f81c518d2045409a41338016034a093c749188502b63c48c94802302b40058010815b1984005c405015a32540058407024d002e0568c9507da323c09983db0006209c6e78c03004e23a430286070c4e185c43b82dd1922002c1f983f9192e11446f08c5e82670c0c1888c910012300a093c3ed191e02e4001836306c2310c0168c0306221fe456d882a815b02b420283b881fb071463440ad86b20f6c0018b4710be0fb46018c8f004e02b46488b9910ee186430688a900a6310c04981b9191102b619083c080870ae41cd8d031151000e0218c9508e604d40218c9508e60f040218c950656323c1908c91056a0ccc64c83010006310c0568c03011a01744668c8903a203f46468c6903a6045464d8c49063a039409787d481fb32440018c43015a300c046805d03a232340e981271936126c1ec40ad80861e8c64a4073982e105a001c043192a02b409980730006341c601400380863254099837519260e0c1ac80ad022e31a408e8c49013e04840838b45168e039462f8dd501fa0fd41538c9719120e7420f8093000504ce0998043192a0ee4056811d1892058c60180e518be010c64a8dd507ea325c0cf81d3053a326c2eb8c8c833f010c64a8163066612520b1c04308423252099c043025311cc64a40ad8086325403ec473026901ee6b18c028087010c03e846f0269010e03e8043026501e620180d2808702b422e807d00f632441ca8043074e2d145a380d9180619cc04a812900fe01e41ac8039076a323c4ef86ca82532d1c5a2804300fa02b406c85e5037a36840dd866e81b321442638dbc815b04d403ec07b19220e540238043074e041c08e811702423124634809f015a300c339809501ca317c03e813701fa036464782b505e6017c2fc40fd82520fd464b40d9980602545a28b4701b20a541538c8d0bea321c0af866e80fb010c056811f02422d145a384750b9e01f464780d980721ba41c38ad70cdd01f6021811718d202b46018469192e11d422e807d1926107c0b1407d968e010c0908b45023e173c0568c03012a0474624811718d2027c083807b19220e54023837b0f0201f4643866f0bea074464640ad9ac6010a03dc0431ac6010c1d38b45168e300c05680d9189201ec08e8d550a4203f41bc8da082cf00d445f40fd9aaa00d408e807b02ce068a06cc0d91805))) (q (ReplayFast.packedGroup 6 0x15208ec32309d620e202ac13700aa101c2b9804d023a1d1420283b913c613d40d7c80f054101562038203040a007410e82a900aa123420284f50b4d0476201871d026a15cc2df85bd0b0e04dc14a82a7080e080c156804d0796101408e83ef05c206bc293822a835f01642df85bd040a080c100804d044e0fd41eb81050aea0ee40d789e3103e24da08ec2ad0b0e16fc2de8573026e0a9c1018405052a08141008577009a047440881c703aa08ac1e0889b07f20fd44e2835307cd0ab6156840704850aae1578136811f12e404742a1903e330213fc447027109be4f1881f07720aa4660408f9402061c49389a5011e21fa123c48b005108f6489875283eb216448d8151123907ae0ad8a4e83d3143476941c59ac617b40e541bd869606ee6f280588373385457f41b786fe0ee20dac3cd10ce1b7421941ad8b621bb432e8c408353030c21641a381121be440941a185a6061a0cfc23701dd063e28c81ea831b1be401441878052060637c808882d7113475941638dfe056c63a415788fa174a0aacb5316dd049e2bf812682a303044f641418b0e127209dc5af1c6d04ce0928b0c825314344b241278a1e09ba090c3f10869047e2868490823702fc0864119879e00a2015c5830d72055c6f640298236271c490802912ce04645058597134207ec01589f5023e34c43eb88c50242252a08fc92100561d5c4fa402b880e046450540298972282c20384b91416046c4e3892103f227d408f8029134200ac43d8db719a22fec462894b01da048655c89fc8057046c4e3892113ea00ac25c8a0b0bc616140908a03156225e42858ed31051048608d8131138d00a64fa802b0236271c49081f90051047e4fa802b0236271c49081f904ee2684014c02919a221ec08f81208053046c4e382610b5e00ac25c8a0b118a252c0148ab908b100ae01581270cce335c75a8a08824f1354490402b8236271c01581218262280a015c21512422b5409089a1124a1d5469a89b112ae2a0405c81530bf62314015894a8243117408d89c70972282c2f185850d86252c2b48ad508c5047e225879b156100a628580291295046e4a88ad50d6904662c484e312a2054207ec50f09be1f62079c22301e603f4133850d128a11f426c8529023218ac31d85ff0ed625742908a6b125904664a2857f0a1a17ca017c6d11c1e00ba07ec0fd128a244408c88f704e6163c2bf851507ba088a08cc2230a52143407989110232151c0db871f04da265c6af82630402095c0c48963128904660f78910821313342f940f381e603f626c894481e7102445081e90446144c2a3871f0dfe2dd44a240d9925a146c6dd894881a32b3c599835b1365033e2c188e68193160c28c861080f709f403d407380e604e2063c1e902ae061c73740b58b52314a056c9bd0df22412053c2d50a36137c0ad8d7b11b9027e54f8bd9060e2f2a04dc5b91b8a1f82048c17116d5023605f889281131ffc26c82230a521fac3f382231d9a054c36c82d10afe14342fd871f0e1a188c23e8b3316522b3c2a28547074e062419e87fb03c60e240d6408588821ada041c26313a501f627f822280f708044db400b9526002a03cc17118fd01b62e7856504ad019e29484490a4202d2029c261032a09fc12d404781d6010e1368bd4807b1434294861c805f0f14213402b889209ac03b86c5103100a62208e12804724d4008c6f9146900260768bac800f0044003800913f50046003800903ea22f40b0824318e61fc4209828e80171fbc0ab87fe8013138c003c1f502c223040b8824318e5000e2518a748003002418080071806002c0008c9300060c84192831b192a3264647809506b60adc26c8d048013004464b8009191e001c601800b000600ac257860b11d2385c64a401187e6002a004c0091892001c601800b0002324c0018011192a0fcc1fc8c9718be02740968af680230ef45a38b45001600a46218001192600440418c9b073e0024624837d06fe008c62f83ff07fa325c21783c108ba11c40178c69023203fa017c09f0212091a011c00b0052310c0008c930022020c64d839f004633e464b4023800e300c04680668023001c601800b0002324c0088c950046317c0148c43011a0fcc64b839d00cd00a61c083bc8047002c00383ff004600a40e98494805332340178c968047001c0e884948023004464c4007800e002e01487a300523244601803d0012312401180290016041c0008c9319220ae4023806300062d145a38043146e021462186a90c4a045c3068c690f32027c04985e9018e32240aa874f18de00dc380402980a6002c08380291886047c0908117060219cc6dc805680a7002c083802918863254029809500f5014e0008c93192228dc354860d0016041c0148c4300123124001879900f5002e09a807d192a32440008c93168a2d1c22e800b00a6310c048835d17c60c243b68c9880a7214406c83851035002e03e8c950002324c648839b180619cc0008c93001231240018023012a002c0298c8f0c1a186c1da835906ba22cc621403d861a060464c40278276063a000c027188600041ba8473077d000664a8001191e000c036860511d200f4601406d8002323c34f8627119601b4648403d9422009e0008c8f004e00f464887a3192a00a4048836311960e5418181071b5e1b2c0a08134807b001c013c06500ba) (q (ReplayFast.packedGroup 6 0xf2c2a784030032016454b81b50592038c22d87f4805b101c00c823f088e006c1e5840500660134091807700b20b242a785710806101c1dc88750239006e1f68403080a00ec01680cb07960134019883b0036101c2028403006a207c1dc802d07da013401983cb1076373c06580b9003200dc022853509e619341918ccc808b121417e82ce806f04840298241050200da01ac40508060ee400c8405080e373c1f68dc5008a00a2016c3ed080a373c01a84070032161c016828503ca015201cc58f023d00b61f68403080a373c2038019007200b429083b900ab08cc022c23f040500b601a8033088e0fb4201804d080a0f2c41d8dcf0196101c00c858700760ee40168485008a0a8c24f402d880a100c1f6803b080e00644f1802c808b006402683cb0b0e1664483820b028e231a01dc3c10f6d00e61f68403080a00cc1e58dcf006a02e420380190b0e090410385a31956302c01b8311060e32bc65683bb07ee0fcc3108d2d071d00de4e5896b1bf2249a01ac033080a00641e5840307da16b42b38dcf080213dc15d85ad020e0bc41fc83f31a2617441a0869d071e04cc1dd86430a02022c1a24033822a00dc0268033080e006408b81f3006a072a01bc48d080a0f2c2a7803705d20064019803700720f2c2a78447080e01340388e6315a600d60e085bd006900e62038403080a13d4407826e806f00cc1e58447080e10142c385211192015c01b8831054d00de1e588c900ee14840268a5f10a900d60eb8a688067100c09b4031847e3302016c64d0a6a08fc159401d937e072a00dc01d1d3e2d7a00cc4050b0e0f2c2ce8055005a0064203801b064613c404b81ec803712341944019805a101c02a859d009a0f2c00d8019080600fc01d8e650062398c01b827b0a9e172409c807b077213d4047830f0b160fe411a82971ae900661e58587003216740df802c80370f2c02a858700322bbc016801b088a1bec1e5859d005a006402a85870f9612a400d8445088e10e4357843f015217b423c8153080e00cc1dc8dc3101e162c014808f1aa600e41174033887e09fa00dc0190b0e167401683cb0292398c0b24019805a0f2c2db809701de006440b82210c060fba00cc02d079616dc01980350032025c00d85ad0ade16d42ce804d0992074c0ec8669038e100c1f786dd08b6089c3fa4035880616b42ce8e4908b60f543fa8097044d00ce2db85ad005a0f2c17e8d130e5600cc1f7809701de24f433e4033879600b42db8e6305d216b468982f1042a100c22d83fb07f2025c1a085d1063e14ac04e8063025a0e7433e84fb070212846c78d96805b101420380550796161c01a8403008a05bc01680331b0e0fbc2db87cb13c6059c4f1805b0072203c13785a68073087c112880f103e01ca019c16f008a00d4201840700aa0f2c2c38d4f006600e44f188310f96087c407881f00e60ee41128cc080e70fa42338c5b183e319466680e5109900e6022803302da00b46a7804d006a100c20383cb0b0e1114290827b05c200740708073007201dc09a40738a42111402a804d0b0e03bc54287450526075c2e04033808a05bc0168d4f080e015401a84030b3a0f2c2c38033088a09ec03980ef0e1e369a039c5210b3a20c414889891b4d00e60e58831054500ce4f183b9101e207c1378970805b05bc022840700aa00d420183cb0b0e00b428585b50b9214843e58aef07de06dc23c82e905a200cc121880f18aa3304609881f0f1203940808c630e660fe437f855d091e00a2016c407006a100c039840304fe01340228055080e0f2c2c38075039600b401c80d90b662bbc1748855128d036639685ce80eb01342c38075005a1b7406c84fb0b9d0366022803900aa100c1e585870b662bbc1748077027101d60e681c880b314dc2a74045880e13c401a840300aa167402683cb0b0e0164222852105c201d43e587450912053c0a681c3103204e4151829f008901d601a8407064601d202cc0350806101c19183b900ea01645068535199a278c40f4075879616dc0f68d4f07dd016601a80550b3a01341e585870f960b0c2a783ef00b21724165807480b301543e580350b3a01341e585870a9e0fbc2c585c900b2005403a40a98596052c25a8488806b101c01a850b0a42100c47d89e3103e2be410240358152013401a85f0819b06540e440a980aa03643e580cd009a161c1f585cf032e26742ce8055009a02a20cbc04d0e51036602c8407106103361f680cd01b1059e1dc81ae819b05bc20180e1009a03341fa8059032e0874113875102ce0aac0e5422781de357400f421d80b20fe402a859d0b0e087403b8d6515120c4c1a484f7048e07b210ec04d0be1065e066844701c201542ce83cb0b0e16b435d8197090e10bc51682cd178a053c0e4416f880e13d2054c729053608d203ac4890652004c53c405580aa01d4202816f007202a20b7c05500ea05bc203840509d60c8c20183cb043a172473182270066108c2d3826f026d089e02a8075080a02a210ec05500ea10140268ad3015101d602683cb0a4201d413d803b0be105be202820100aa101c02680a900720364530882309ea05bc651420594a228945038aa7149903662018134815301542018201080e23ec6e1801503ee0f2c10283ef0172033405489e3103e1c4457c8d3101b108162238134840713d418740558806) (ReplayFast.packedGroup 6 0x132c02e851503562164033822280c3017c0c6889d123a113401488e31631017e02f80290df21b3c485405f80be00a4022811519de132c37c891b00ba2ae444e81930111017e01480450c5e018408a85850df203cc42c805f0bc625e202fc4d90a2a242c23d88ff0402099442b80fb1a1e09b40c4805f113a088c033840f12310176172805c808b00a437c8115080e020c47980f3030e0114030811500f6164c04e813b014612dc06981f508760eec08b8c528147020c03081150276178c2c281191012017602e842b022e142204ec115010603cc47985150afe178c030858511fe04d44bc83a3123901ee0c3811500c2028c03d810903ea02742d6811d854a2b1a084c58f022a178c030858512f224742268ac88147246c08a85e300c2161409d809d12f2046448e891900ba069c19f8222813b04542d4891b030e12dc06981f508760b9402e86e718b206141548c4a8107092404182731c0a1a3c37b8028810700a437c88f2808b011401486f91245017e2bf851d16110116030811d008a099c02f81090051017e0518028808b126402f80450ca1017e022809d03f2017c33a870b0aa616444e4405f808a02742c1868b11b204ca022c05f023a0114041887d1392202c4d182c519a609b43478bd50c8a03ac08d81868107047428680450b0623643aa87430c46020c38f870b0932283426984830a8e11fc0b98b6b13290116022811c80bf017c24c811d022a2834269811f046e0634022c2230a1a011208fc4ef0d990426286857f0211017e08e826b0932018402f811f024e0274090868b026709cc4e44127823e12f2090c53102d2126429a850d0b222d9430f411f80c2126408e826b00be04542c285e312f2047c11188f3123a05a40de899f198a18bc2888918823f047c04ec969013a00a208fc583022a161403085e312f2126408e826b00be05a40de8187133e331408f894b1da5047e4fb89e90a2227ca08ec02905f2063444e4045921614b416281ef115a098c10080450445018608e8061031a242c29082230052078444e411d831a2464285822300522b5429484d901a311f406840a38df2088a030c0290df2088c08e80610052155c26c8801113a23cc29081ff0145047608e84d90051047601480610a1604744798def0c560bba08ec47d0a52163c090811d04da176c561811f0eaa056c37f8d5f1232140c4ae41218a5214845548d690dfe1c7c56c8b571139047608a80a30ab607dc0fc88ff1232195c3a581891236103c20880f28147163c2e4850b022a2d5c48c80a3023a112c212835b06ad028e23e85290146296402e8411123d047648c833d067e247421788a307860174093406182422b540148521023a01844f7856b1409018608a8cef0996165c0308801022e0844203805c80c323fc03081ea8243045467784cb0a1600a45548002823b102c08a41179d4a03ca08ac4b9031a249a088c5831c65042e42e8019031216e412540f1941e088a070c5190a1a22da046c08d01e501e60b0807881b323b42fd4075825a01d2065c7590bfe1522060cbdf16e102a64e886f9121902762678aa4811f34c42ad84d0811714a4518407b84ee23fa019c0330fed01d60198af480e700cc1a14063806636ca030c8210159017e6ee872880730ec401c405d86e60b544944059945e2234062823080af030c0f340558a323ba2026c32b0771012e0c0884a808b134c760402f805e012c3788a5a807724c44308069114900ce0198589006634bc39986f70f9e00cc031806112aa299a01ac57f1b2100ce01a8033160900de0618022806700cc20587d106d21f4c0198a9d0e321c5c33180450f1a00dc01d87b10f8a16bc0a04045953a1c6432d850f12b100ee01d877f00be017431f89a90f4100ee0988032806f1b043d04033806600ec01b87c900be018c538844d0fa6018c3e04037809a011401b84070ec900de022803700c6017c53885e30b0a017c031805d0dc21b9431c864b0cc6046c36084070ef21eb43618a630f71011602f80630b961b8431d8de300c6017c2e586e50cc61b7c3698d2914de178c2c28b4f018a1b043b0875f0d860112026c5e30b0a01743cb8767080e10343df87b506d2030c02a87af0b2e1e9c02682bd0f762f3c3bd404d80c60174026405594fa1b0201dc0330f9a1f1c20380f300221da40618a6e806700d401d80330bc6161402a836912f21d7a02ac2610bc60da409d8b23087602243b2805f00ba03144d486470da60f94022c40d03421d8a01dc0330b2e178c2c2805f00ba00ec1b4813b12f210ec022840d00aa030408586471a4a1b4c54583e10ab6083c3c882d30f250156031805d0ee21dd43bb80c3009b0eac16983e501e20d9a022c05f00ba03cc3d4836b0ef900ee01985970bc61614203805d0f2a1e941b482bd12f21de2019c5e30b0a00cc01d8045080e1eb2022c78f00be017455b836912f21dca01dc5190a2e1e1455c87aa8067178c2c2805f00ba00ec1b48979006603cc3b8840d01121e440608abb157e0442019c05f00ba0184360867f0d0218e431f89a90efa2a3c1288519006500ee01d8407004500ee01b86c10cfe18e454784070d82375c02f80610f7209443868ab90a321e1a01bc4070f2900d63d0858300c601844cd87d280671ddc55c876e805b100c09c801b8066111c026801b080a00b42cc812300ee)))) (q (q (ReplayFast.packedGroup 6 0x18c0d188350fba036c41f4063806608dc206840701a600fc02e80618052014402fc05b17e900fe203885b081603cc044840d007e00a202ec0bf0186220a020c05d13760104133888f12861c2402580bf1be619b432e84c3143e14845228a4909b2277202ec041006629244a1850d0a52042a020c8e50a321c242f58d25128600cc559878b0a9a06cc4dd4033808200cc027ca450df2250a020cdc512fe138c49f888d0bb202fc41f4033881610340148407006603cc445897d004607e44fc82d7147d00ce203840d0052013c020840d005200cc431888303f23b2416b888c809f101c206802901121f7441a880503f227e416b883e8083216c01fc493126500ce0bb8e710c6634d402b8b6f12e9009e033804e800300042f680270066000402e85c50b8e16142e18335065e0ce46b181cb072201840b88aab00bd00ce000805d0b8a171c2e18027038a358c2b88a47066a0e42013c05b0001009601187df01e5000601f8027004a01b402e85c70b0a170c0198161038e01bc0008a9914f62a1c53f8073153e13d418084990b0a08fc10a8dd10caa1aa42a08aa30956018a000c5c300ba171c0b085750026071c2468e15093216142c3804118e206140bc8b5916c2000459e84f500f606e41218acb01ca2bac196832505320fd45a68b5116922d741ca80b3025e1c9203dc30116c2126403d8b4d11d2181434f80b305f62d4203dc58703322f843a38b5116aa01dc71380d70d5201ec565406f807e0174012802700da16145c88b6916822df40398b9709ea01bc1968b8480f718343cc406f893201742c282fb171202cc35385f7047e08546e8403f804a01b402e858500de05840a2815f0336059401f807b17222a0c5a08ab5170a01cc3a98311172e244c0148325171101ee037814502ca00fc0b0819b02be0094036858500f606140bc8b59155e2d345b0875309ea244c1928b5080f701b4037815f028a059401f81610336009c0128585153229ec5368a8d00e615043a98a9f1546244c2558a9080df0094019406395220bd40598a94806700cc031811714ed018e0bf8870806701745418115164d009e012805d0b0a13b458b809f153d009602e8585004a13b458b81d5153e2e5c03d805d0b8e170c0a180a2804b009403e806d00c601f40378033004a01b40b08027095a01ea013c161004d01be012807d00da12cc25d8be70a822fc2019c02500fa01b40198063953e12b45518541153100ce012807d00da00cc5e98bd9095a15045ed4033804a01f40368033095a31e4014833b015e01ea019c19b004a126403685630abe161425f84f50602018c019806f179a02cc3508dcb0ea605fc5608d81167101be2a0802480670174638858517d22f1c0198ba3047e08841128bb902562bf2031c0af004f009c0bf8b34804f15040bf8b38804b01f4036805d0b8e170c5cb8b9109662e24041802503aa070a012c05d00da126403e8a83172e12cc5c484ad17362e440378ab501062c9c596858502e2278c5be8359004a018c5c28be1171a389c0ea86a116d2370401340638082025402e8585016636bc11f8221044a2e04578812b00c5009602e8a83004a01b45c88b89061600a424c832d170a0ad405986a10c2e056416f406f80ba2e5c5c8809501062c9c012830b0b8e16142e18065039605c44f1835900de0694436406f80de23e4309408380ba16140578d8102c22e1455a819b047901f602e8083150601b45c883150052132c29e8b9b09760cec02e80af00f9020e0c2806d0a862a6203ec183164d01b60368585101e0c8403e81dd064201b426585630abe161425f8b1680fb01b426585630abe01f2036c06d00ba02741998082822f05e4590411582ea2d02084c287000d02762c2858708e6105a041ca9f172e01ee0bf8b3680db01ec036407380ba05f40bd8a8280db01cc03684cb0b0a027458b407d898a2e0a036c073171601b2039c05d00e601f45cb808300ba171c2e1814303aa028e2ba8160813f020c5cb409d8ac6157c72281dd098901f6199806c80e701b41998a9e80db00a4603806d180e017403e8a9f172e123417f83f307f22fb458180730976020e0bc8b6080e704b402e8b97012601042e285630abe171c2dd85c317e213041d2881700e60e3425780e51b2501f62c2880e80f700fc02e85c70b0e170c0b0848d02ca0bb41c0801c80db027c0368bc3152101b6182830d1519017e2c287fc80bb01b42af856500ba017c4b0829d00d9017e02e806d0aca01f402e8229044a017c03d84ad175e2e7c2eb83f5174d01f6154829d150901ee03682a900be158c2c28bab101e074c6c4405d80f601f40e7805c80fb017c2b181cf00b60ce45ca407b83e601b60e8807b00be161411d8b9f0b8a158c2e385610b76170c10385a300da07540ec838a80f7157c2b2858503a2073c3de405f8b0a13b402f40618b0a085a02fc585162e017c2c285350c9a2fc202fc4e30a6a2fc429684e30a6a2fc46e2852914a501762c28161047e2a1c59581750001011657f8104805304542058115080e00a402286f901e50116383818d008900be226802e808b0184014805f008a18bc48e844d078a01741e2851500f623fc1318201089a02c40758d0f04460624171407b84e211342d88ce91cf605ac331855500fa093202ec04500be2474014862f022a242c2cb8cef11fe) (q (ReplayFast.packedGroup 6 0x29e1438b31014e006c00740a784da0a1c5988273131e08044f380eb10ae000c52680a714761c5405840bb81760edc4f280f90e2a25340678533131e09b40ca813c817703ac1db800311f628a405d801b1476338c52b40bb915e279447d8ee911dd02ce51488af13ca02cc4c78111129902ce1db80030402279c136853f14ad015602a89e4815f2c944e140a788ba112c3cd880c814700bc050c003013303ec029402f94760544017889681170a1c20c81070132270c52b87150a5204444c7802d1476031412581890115027e44b80bf1095027614488ae8133000c4f28271112e03b40168a3b129a03145fd409585122532045c2631ccd0216131819504ad0166290844100b1020e65b8cb3083e31aa03ec0c31589000600086c280f7000435b407580021afa037c0011989019600089b880b300045db404f8002053a020c001029100fe0008470807b00042e74039800215ea019c43b000500260048206802319645504009817a278c01c8dc5001200cc0148a6700221ccc69a8a408023166c0018dc514ce1ccc3228589002211141e684e10762347c01e844b086203ac44a811b109100466e2801109c600fa008cdc5130e224466a8010807f0ec401e80f0807300242cf801b082d0026098800109c6179413380330072278c2908041086e000c21481010bb21ccc05f89b10012068a01cc4e31b8a219444a81f902021ccc3988cd713c600044d885890bca099c2be8521008210dc435800316da249413b855109fa1072019c59f09ea00a4273859f047e022402d822c800700040378029007201644eb804f00ea02a416b803f0006257c2c78033075a0ec44e689d50bc20f3c4cc8277068e276201fc03900b2275c037802909ae01d405482d700c900e601f803906b2013c0378029080e01ec1d583b900fa0b5426b82e516c501f60278407007201bc014807d05a628ba03ec03906b201bc01f83b9005201ec1d5804f080e0b9428484e5199101ee01f804f080e01ec01c806f000600a44be80f3004607e406182d3167d01ee03d8003100901ee01c806f00520224053883e807f102c0274039809e102c03a803f007201bc03d802900fa24cc079822300a20ec407e407d8a2a01bc01484d7096101ee001893f12fe290c0f48a2e807320fc037802909ae000c0378029100a068c41e884104ee00e201fc00100ea00cc02785e30d86284c50d806f125600a41dc8481105e030c01f85a90116139462d8dcf183d00fe037892b105e030c0148c530c0232d416b8a1c800700cc027806f007e01f467784cb0b2e00a4001893f136a160c0fd8131107e28fc028856b018e287446f8449119d000e019804f00de00fc001807b009e00fc2bf823700de00a4019813100b60ee42c68c110106021404582d50fc5022e037892f00510216079856b1255020e027803f0b2e01bc0148051034501f60dd819e80f71124467805b033d000e28a889f009e00fc67784cb000501d6203804e807f016401f406f881a013a032c21113b101660328059127d019602c851503de136403a85490e3e1c9c37f866504f2240c03280330446003c033895d003601bc4954065800201640f7804f0a2a01d42a487270cca09e448180330bc20f3c495822308fa1c84032407580b21022037c2d9126501b60658e0a80c71454088405d8b5207b202cc6f900f5013e02c804e808f0eb401440338066018c044403585ae00a2019c033006a162433d4033806a00cc4878873017e13744eb4035808e00d402e8065882a00a2023c0330e12223c4ed8943017e39dc46189851376291403285150dd6011c4f54065948a250c447805d0052239420288e114650176036805d00ca00cc0bb806f121e250c2c48d2f0e661cec32f8ae30c8a18d408680e7024a028431e80f680df01740bb806500de28cc02b86331ce101ce286808e80df0174019858914ce235439987390e7a19944f1806f09b6084c25380a9135a234c2908263051e28c404581e3049d01be02e84e30b4228ba02ec06510b6223c036805d1bfa220a036c403006901962058035806600d401fc075121d00d601f803512061c8c036868e807f00d401f886912b6223201fc6f9136a09c446d883e806b00d401f806501e600cc4ea8a3f08c218da032c06f007e00cc039806500eb1be44eb406583f2160c2c782731cee37e402a8b9d0222148c10c866b01761a44349868d0a16145422781530cee335c10d8e0b0a7614e403a81750132019406688de807f00d401988f512be334c347803f12fd01be0198873006a218c42d82730c6e223201ac03510b61be44464035806601bc0398583006a22ec03e826d13b2160c019850d0a5235342aa8cd1003202a203ec2010066200c4ec818902ae275a01ac07300de00d437c88de806b160c100807b0a2a1c3401a86eb0c46192c1368bd1100603ac0c4811b066e210203dc5831486236466d40738066243c02c89430446143435a8581080e24ca037c03300de243c02a857f127d01be37c85190b0617ec34783c90066275a02cca670e6615f437b88d9148501060008084807f056c2834033806600fc100827d144e098407f859d150a3ae411a403f80de00fc020803314ce1ccc2718dbb0dee14644da88df003207ec02c406f807e0104533873300db1bdc49f40638df220fa01fc407007e00cc2cb840d0052) (ReplayFast.packedGroup 6 0x99400a825b04b2062406881f704120244045847d13061c4c6928027005a110c06a80430245009e22180711c3900560048469001204c401680150012110c2d7802b04ca009c2908077007e048c67f8b7b01720b44330833d0202062404888b50e261a1c369895d07c62dfa013c26d001204c4015857f01e2009c07f800901e204c4015857f05b2007a013c0090262012c078826d002a00ac013820104ba0624048847d13061c4c38c87170d0e1b4c332864912ba014c1f180db01520cfc1b285430519014e06880c3051602a2013c0090262009c00a82650d5a09042b6820901c604d404189ff05c9010e0d884750079009e2bc8120802b0054132819504b5005600a80f103ae009a00ac0750013002400a80010142179a00ac00901f6014c004812f01f609942f380650086096c12c81b10af20824091813306a2005400d80d4808700ac07a800901f6009c1298120804f09b4048812f01f6099468785790ada15dc099833d0eba077c5d281db099203f2004c0270012000402985e68013009c01580910a52002448080c680130244294802b08fa15fc132844d1626006c06d83c50012062439a874d0086035a004c44d04b6343c13681f7040217742c78008804f00ac26c802700ce0242013c0eb004e052c015801b018e008c0828090804f00ac07580850122028c26c802681470244226800916263ad43aa8e0f00362c3c06d408580560214051857f1cf9028e04280eb01460242042c01b040203ac0158265015600042f3827d010902ae100844d01b62c3c37086530c761d6c0488529066e2b942ef40a3867e29c4757801b004501d603a85af00ee09ac224852101f6048c236803f000602ac3db405988fa1bf402c841b081101a66a58113013e01a40514157827e18c20a1cbf5028631420a8c6f9005503be20181310816026a02ec09b01de04e402e40cd819a02fc060414f822a1b620a2c4f9028a1402002c005072600ea0a6c57f0359052e015815b01a203e202ac59d00a902c60688099011602c401d85b10c96044c201809a8163110404585eb0b621b4c3258403013202c404d83e1169604341e180eb00050526068809d01163ba2014c3170051051e18c8028828b0c240144143860e00a20a0c311005101460288028827b0c14014413b876200a209cc4e5005104d620c83528207106408140038862000a099c433000503ee07d8002825f10f4001412d8872000a095c3d10005049e2d68002824b1434756410184ca0402090c2630d59047e2ca85aa81a31024015809111f6022c08f80cd159a034208fc4090056024404588fb0be62b342908acf067a1b6413a8a2b0ed502ce75a80b28237024405d8557005504661d780cc822f0b8c048411589ae00a2088c2d50051042e066815d019d04261d58028820b0f140c84101841229ca07fc6eb0151007e37580ca8013002400f402b801200aa03cc00900f10236004808c8077002401d404b8012012a07ec0090a9903e6004817081ef00243f940f580122452078c009115d039e004851e81cb002474240dd8012278206dc0091431035e0048972819f002446840cd801224c2065c009139d031e0048a248183002444040bd8012214a05dc009121102ce00488fc8163002449d40af801225ea053c00911d50296004898a814700244d5409f801222e204ec009114902660048860812b00243e140918012088c37c802a8117002438a4059801214a447840558b5e080401c4045878a0282004c4e310da23b42d280091b8a28e41118dc51c9a2122004c019080a0022017c2d30051007e4c98b1312e5007600e85b504d2007c0e58d63003a16d4134801f0386075406e84a0803f16d400e82690be2358c07a401d8bda03bc2d682690532007c689802f005200746b286dd062500761548269003e16dc2d685b50b5e00740528669020900be2d683530b6e16b42d7840500ee0294022402b8056270c4a6804b005e015401580a680ab253401589c31d0a0242017c897017e028a015c02b012a225c02a89e500961c5404f894c805701544f28003009625340178897005629340a8809f14763a1400c898f01822a82015c04b129a00bc44b80bf000623ec2d7805513ca1c5401580590e863ac451486db131e289c00c8a5701d63abc51d402b91de012c4a6802f112e02fc015402f80aa031c0078a4d129a012c001801b005e28ec0618783122d01564a68287000e015400180990116225a04cc099050e02f42218109003602ec51d80b300ee01ec23b823900960b4438a81a881330a1c59885830dd6270c04c8287166202744e182871662175447740a38e2a2c9204fc0bf1d6226444c78e7f0219015604f80a304e6263c1368095112e253402a8a3b0e2a190412f80eb17aa05c202ac0a304e6263c47d82870032015447740a391f602c204fc9c3129a025404cc09f1185025604c89e511f602540518b310dd5028e04c89e5076e02f204ace85129a02644f2843d04d602541db89c308ae22ba04cc1310196026405180a79386253438a80a71649028e2908131149a0674051884a8133012c457894d003628ec0618099015d032e065800f1385032e477894d0316295a053c0a71095031e09889e4814f030c00d8a3a812b025400d879d017a270c457847a812b02f44e180a7012902f6053800f00361e74058c7150dd5))) (q (q (ReplayFast.packedGroup 6 0x4e004800501a6311a007c0030b2600240028c7d0d3602d2006c00309d2003c70b802b02b6003400980190276102c01580731495006600185930012001406980b4802700ac00289af03f634c42868a38801b00ac0ad80090019003e004802b001e056c00680030056003c0ad84e90012001400c801301a6018441b4013800600ac0ad859709d2002400280131132261c00f82e512de034c0178c4e8027000c015815b09d2178c0fc8155167e00bc01d881d0026288200cc0030b2e00643788d350da200ac0028b6f041e37ec4bb4019800613a409d8464801f00ac37c800e802700cc03d400f800600442c984e9001200140698c470e5e025c0078bf50956014462b852910910046004802b0df2003600287e08013000c0028131020e00ac2f180090002006467584cb001a004409d8aa1089a1bc437986f50cb200c434286d10d1217fc06481250026008403e81568043000c0838005026200242f18001003233ac265800d002211340188aa10de21a1436886f30d121bd42ff802b0cb2032409d812500261bbc66b859704d2285c2a5811103c60ac41368d3f12ed004e09d80051b2a00dc0148a170a2e152c1b786970126008403588b11915004600180090262001400c800d0bc633ac2658597000209a401180131b2a0044368804712da163c0948a228027000c09880050046178c00c8009000200d40178a208023000c09880050046002400685e319d6132c6ca86d50bfe049442380030032178c0988009000200f4002802d196a1804629400d81420b6a004c003000a00ac2c18009001a004c020856b134e007407080108083000c002813100120034009802b0b0615ac021801d1b7e10340204043800a285401fc6f900550036004803f1282000c098802b0b06003457c403f800600ac2c1801d13e2004657c840d0275002609880ad026200ac00486f91089003620687888013000c01580050046160c2f180c3001200fc6f9800d0022349428585ea8027000c01585e3018600244f6808f001a004a020c0050056160c4e0802302762be201fc02b000a00b43eb8022807b000c2068131078100ee2058002803b000c2f1801d00dd007e2208003000a034c467805b003d00ae001840b081a03cc09d802b00060224206805100b600f401d8c1e807b000c2d48c110077000c206840b078100ae01580028073014409c8c1e806f117c2928146806304ec5f5402d806e03ca015c40d0271009e00180170239006e028813917ed00662068002802f000c206812700b607b400d8019002e13e409e84f70d62021a00dc00501a6006a00fc0050037017418f4019800633bc2b38b9305e2012400e805b02c2174419e872b0cf21e7a00bc14503d9004e28580108013030c02b8a5c80070024001815100590046134812f0079003e0a18c4e801305440684003801205440078099011600143ce86110e8618fc66b800301de02c4086844b01d6289c0598090800700143ce80990116184432c863f01e6004409580130896026c086846501d6009c019800280270014045879d170d0046079808b000a1e740088610801f00143ce814903f900162038405101e100c203800f00360344009802b080a001402585150276023475880a4801f101c202800509ea003a009c013080a100c1e040138026101c20284f4802b04446644013880e001401840078276011c5104005880e00640038005002e004c1e580150b6e0064222844701021674020804f01ce00ac096885d0206007c01c4005802a111400c80e711f6111c01d81531c4a34ac202804b088e0064222843f0c22001432c80cd0086023201dc015088a0064073844711f600ac01f80eb0c2200e431f804b021e043405f803a807f00542228019088e01fc01f40438212119201cc4470032111401c403f802a111400c80e7088e00ac01f8039813200e405e403f8032007e07c801e807303040ae8038803f0054222801901ce111c015812d0b9a007c04e80cf007300fc0a6401f81ce23ec01580390086080412c8a271a1e09b40c480b7003d010e05d804b017e01a46938cde8073039c0768c3f16d600ea00ac407003200e400a802b0796010c282811a808702e404e809f01ca2c9200ac403007202e4202801901ca00ac048801510ba062407c880f00b10056048804b0032039447d802b01b2053c319868f01d2050457c8015014d00e62038038807f1014088403988060064072802b0b3a0f2c20283ef022a0b4401f809d014e04ec0218009013e0db402986ab0de2051c66c800d02162324170871d007211e44d940538dfe25740484043813a03dc2328a9b0de500fe1e583ef05a21014201802b022a006401f80f3027600b402a84791bb614bc232402d805a02ea01fc3cb0a0a00aa016c09d048a046a013c11901e500561e480dc801f08fc03c40098012001c098800f0013024400a80090262009c0eb80fb01d600ac01f81d103be076c5d08135005a11f4287819b048a14a402180d700da032a021c529067e037c4428ca71942327422a8453015202540f883c6807f0a0c013c009026200b401388030312045c0154027802a03ec0048131005608040688027078a02a403180ae804f00ac01383a90121009e068801504aa08040fb80fb01d600ac2bf8d25012211f41068ce102a6206434a80d6802b002409885af0056) (ReplayFast.packedGroup 4 0xec01180090b5200ac003882d142a056c26c840d02760ee401c80971905001e001840d0006001c26c8001000a00ec01183af001216a41dc82e50029001e0018001000a00ec01183af001216a441b840d0772016c01c40018016000401580070186001407780c5004a1f6c3f082d909b2058c007400b800200ac00380c3127203bc00588451066397c007c6f119b1002e0018007000a00ac06180010016103409f400b8056001c061815b16d6068c26c800b092e1c14327804507bd002e0018001001200ac00380c301de16a40b0800b001e063c3f787ed0fd213641d782d919060134640400f8006002411b802b0df2201a000c02b000e030c007801300060014077802b0bc6002c5b581a300020042009c0070056001400e80118df21f82007c0050056030c28a89f1003a1f82003c003001208dc00785190a2a001c45580030a1600242d4802b02aa3a340198026800f000c28a85170a1a142c00485a9002e00ac711801102aa00cc4198003001216a400b850b1c4600ac286851500220554019803b0006145420680068023000c00482371319003e047802a801b000c00485a900b6006a003c3b9000e000c00485a9027200e46e78c5a8013000c00485e3023d00260088003001a13a470b8009000a003c0098e150e5e3734627814100bd)) (q (ReplayFast.packedGroup 1 0x32004c00302720004002803b004604ec00485a900a2002c64187a317fd002e0018001000a00ec011813b001216a404b83c10071001e0018001000a) (ReplayFast.packedGroup 0 0x3b026e000c0038001000a103401f88370012235c00e80d30fc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24310 : (runProg 6 (evenMask 217) (s24310,get4 s24310 0) p24310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h107 h108 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24310 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1274 121),Z5685,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2241 107),Z6807,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3337⟩,⟨⟨(R Z298 u69 69),Z5010,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 Z1584 87),Z5984,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u57 Z2516 57),Z7544,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3595⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5330 u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1818,Z6224,Z1818,Z1818⟩,Z2738,Z3778⟩,⟨⟨(R u20 Z983 20),Z5483,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1963,Z6498,Z1963,Z1963⟩,(R u62 (R u57 Z2971 57) 62),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4836 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1372,(R Z5732 u114 114),Z1372,Z1372⟩,⟨Z2313,Z6884,Z2313,Z2313⟩,Z3390⟩,⟨⟨(R u1 Z398 1),(R Z5201 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u80 Z1642 80),Z6024,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2629,Z7677,Z2629,Z2629⟩,Z3644⟩,⟨⟨(R u80 Z693 80),(R (R Z5357 u90 90) u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u108 Z1849 108),Z6350,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z2818 126),Z3828⟩,⟨⟨Z1082,(R Z5526 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z6536 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3092 u44 44) u64 64),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4879 u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5821,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),Z6948,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3447⟩,⟨⟨Z453,Z5245,Z453,Z453⟩,⟨(R u65 Z1692 65),Z6098,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z7761 u28 28),Z2661,Z2661⟩,Z3674⟩,⟨⟨(R u1 Z830 1),(R (R Z5393 u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,Z6406,Z1885,Z1885⟩,(R u56 Z2888 56),Z3868⟩,⟨⟨Z1123,(R (R Z5573 u114 114) u117 117),Z1123,Z1123⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6600,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u126 Z3203 126),(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1530 126),Z5898,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z7248 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3530⟩,⟨⟨(R u107 Z535 107),Z5287,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1743,Z6164,Z1743,Z1743⟩,(R u56 Z2683 56),Z3738⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5439 u117 117),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1936,Z6442,Z1936,Z1936⟩,(R u121 Z2950 121),(R Z3995 u76 76)⟩,⟨⟨(R u87 Z1177 87),Z5636,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6664,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R u126 Z3302 126),(R (R Z4745 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4809 u76 76) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1280 121),(R (R Z5694 u114 114) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6837,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3353⟩,⟨⟨(R u7 Z315 7),Z5019,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5992 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z7578 u28 28),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3611⟩,⟨⟨Z657,(R Z5338 u90 90),Z657,Z657⟩,⟨Z1824,Z6244,Z1824,Z1824⟩,(R Z2744 u61 61),Z3784⟩,⟨⟨Z1023,(R Z5490 u117 117),Z1023,Z1023⟩,⟨Z1971,Z6506,Z1971,Z1971⟩,(R u63 (R u57 Z3019 57) 63),(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4843 u76 76) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1384,(R Z5741 u114 114),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z6889,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R u65 Z418 65),Z5215,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1649 80),Z6032,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2643,Z7725,Z2643,Z2643⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R Z5363 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1854,Z6360,Z1854,Z1854⟩,(R u63 (R u56 Z2827 56) 63),Z3833⟩,⟨⟨(R Z1101 u30 30),Z5534,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2031,(R Z6560 u28 28),Z2031,Z2031⟩,(R u108 Z3117 108),Z4343⟩⟩,⟨⟨⟨Z141,(R (R (R Z4890 u76 76) u114 114) u117 117),Z141,Z141⟩,⟨Z1461,(R Z5833 u117 117),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z7097 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨Z462,Z5260,Z462,Z462⟩,⟨(R u65 Z1700 65),Z6116,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z7810,Z2665,Z2665⟩,Z3690⟩,⟨⟨(R u65 Z847 65),(R Z5401 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6414,Z1895,Z1895⟩,(R (R u56 Z2902 56) u64 64),Z3876⟩,⟨⟨Z1127,(R Z5594 u117 117),Z1127,Z1127⟩,⟨(R u57 Z2102 57),Z6620,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3207 126),Z4643⟩⟩,⟨⟨⟨Z267,Z4971,Z267,Z267⟩,⟨(R u126 Z1542 126),Z5942,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z7322 u28 28),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3564⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5294 u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1761 u114 114),Z6180,(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2700,Z3754⟩,⟨⟨(R u20 Z926 20),(R Z5450 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1947,Z6450,Z1947,Z1947⟩,(R u121 Z2955 121),(R Z4023 u76 76)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),Z5653,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2171,Z6686,Z2171,Z2171⟩,Z3318,(R Z4773 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4818 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1312 u28 28),(R Z5703 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2280 108),(R Z6843 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3373⟩,⟨⟨(R u7 Z338 7),(R Z5036 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1633,Z6002,Z1633,Z1633⟩,⟨Z2582,(R Z7590 u28 28),Z2582,Z2582⟩,Z3616⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5345 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1831,Z6260,Z1831,Z1831⟩,(R u62 Z2780 62),Z3803⟩,⟨⟨(R Z1047 u23 23),(R Z5499 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1976,Z6514,Z1976,Z1976⟩,(R u57 Z3033 57),(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4852 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1391,(R Z5764 u117 117),Z1391,Z1391⟩,⟨Z2344,Z6893,Z2344,Z2344⟩,Z3430⟩,⟨⟨(R u65 Z428 65),Z5223,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1654,Z6052,Z1654,Z1654⟩,⟨Z2648,(R Z7741 u28 28),Z2648,Z2648⟩,Z3661⟩,⟨⟨(R u80 Z800 80),(R Z5371 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1860,Z6370,Z1860,Z1860⟩,(R u63 Z2836 63),Z3858⟩,⟨⟨Z1112,(R Z5547 u117 117),Z1112,Z1112⟩,⟨(R u56 Z2047 56),(R Z6568 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z4415⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4926,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5848 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2411 63),(R Z7130 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3503⟩,⟨⟨(R Z488 u76 76),Z5266,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,(R u56 Z2672 56),Z3708⟩,⟨⟨(R u65 Z856 65),(R (R Z5413 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6422,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u57 Z2939 57),Z3880⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5611 u114 114),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6632,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u63 Z3228 63),(R Z4687 u114 114)⟩⟩,⟨⟨⟨Z290,Z4981,Z290,Z290⟩,⟨(R u63 Z1557 63),Z5960,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u80 Z2495 80),Z7499,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3570⟩,⟨⟨Z620,(R Z5308 u117 117),Z620,Z620⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,(R (R Z2716 u84 84) u114 114),Z3759⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5460 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1951,Z6464,Z1951,Z1951⟩,(R u121 Z2959 121),(R Z4059 u90 90)⟩,⟨⟨(R u56 Z1202 56),Z5661,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6710,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3322,(R (R Z4780 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4824 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),Z5715,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6861,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R Z360 u16 16),(R Z5193 u90 90),(R Z360 u16 16),(R Z360 u16 16)⟩,⟨(R u80 Z1638 80),Z6010,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2613,(R Z7595 u28 28),Z2613,Z2613⟩,Z3632⟩,⟨⟨(R u80 Z681 80),(R Z5352 u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1844 u44 44),Z6276,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u62 (R u56 Z2787 56) 62),Z3809⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5513,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1987 7),Z6528,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4864 u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5775 u114 114) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z6898,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3441⟩,⟨⟨Z440,Z5233,Z440,Z440⟩,⟨(R u1 Z1672 1),Z6068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,(R Z7746 u28 28),Z2657,Z2657⟩,Z3668⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R Z5378 u90 90) u117 117),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R u108 Z1864 108),Z6398,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u56 Z2881 56),Z3862⟩,⟨⟨Z1116,(R Z5562 u117 117),Z1116,Z1116⟩,⟨(R (R Z2077 u103 103) u120 120),Z6582,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u126 Z3199 126),Z4515⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4940 u90 90),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1496,(R Z5864 u117 117),Z1496,Z1496⟩,⟨(R u107 Z2428 107),Z7150,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3519⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5273 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,Z6148,Z1729,Z1729⟩,(R u56 (R u20 Z2679 20) 56),Z3715⟩,⟨⟨(R u20 Z877 20),Z5426,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,Z6430,Z1924,Z1924⟩,(R u57 Z2946 57),Z3884⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5628 u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2128 121),Z6646,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4992,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u63 Z1569 63),Z5976,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2507,Z7520,Z2507,Z2507⟩,Z3589⟩,⟨⟨Z631,(R (R Z5321 u90 90) u114 114),Z631,Z631⟩,⟨(R Z1791 u43 43),Z6208,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2729,Z3763⟩,⟨⟨(R u20 Z976 20),(R Z5469 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1959,Z6484,Z1959,Z1959⟩,(R u121 Z2963 121),Z4083⟩,⟨⟨(R u57 Z1239 57),Z5670,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6793,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3328,(R (R Z4787 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4797 u76 76) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 Z1276 121),(R Z5687 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3341⟩,⟨⟨(R u7 Z304 7),Z5013,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 Z1590 87),Z5986,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 Z2518 57),Z7559,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨(R Z650 u69 69),(R Z5332 u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1819,Z6226,Z1819,Z1819⟩,(R Z2740 u61 61),Z3780⟩,⟨⟨(R u20 Z986 20),(R Z5484 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1966,Z6500,Z1966,Z1966⟩,(R u62 (R u57 Z2972 57) 62),Z4197⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4838 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1373,(R Z5734 u117 117),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),Z6885,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3395⟩,⟨⟨(R u1 Z404 1),(R (R Z5204 u90 90) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1643,Z6026,Z1643,Z1643⟩,⟨Z2632,(R Z7695 u28 28),Z2632,Z2632⟩,Z3645⟩,⟨⟨Z703,(R Z5358 u90 90),Z703,Z703⟩,⟨Z1850,Z6352,Z1850,Z1850⟩,(R (R (R Z2821 u114 114) u117 117) u120 120),Z3829⟩,⟨⟨Z1088,(R Z5528 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z6550 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3093 u28 28) u64 64),Z4313⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4881 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5824 u114 114) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6961 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3449⟩,⟨⟨Z456,Z5251,Z456,Z456⟩,⟨(R u65 Z1694 65),Z6100,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R Z7768 u28 28),Z2662,Z2662⟩,Z3675⟩,⟨⟨(R u65 Z840 65),(R Z5395 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6408,Z1888,Z1888⟩,(R u56 Z2897 56),Z3873⟩,⟨⟨Z1124,(R Z5575 u114 114),Z1124,Z1124⟩,⟨Z2083,Z6602,Z2083,Z2083⟩,(R u126 Z3204 126),Z4581⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4958,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1535 126),Z5906,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7255 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3531⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5288 u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1756,Z6166,Z1756,Z1756⟩,(R u56 (R u20 Z2684 20) 56),Z3739⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5441,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1937,Z6444,Z1937,Z1937⟩,(R u121 Z2951 121),(R Z4007 u76 76)⟩,⟨⟨Z1182,(R (R Z5639 u114 114) u117 117),Z1182,Z1182⟩,⟨(R Z2161 u46 46),Z6672,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3303 126),(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4811 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1282 u90 90),(R Z5696 u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6839 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3355⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5029,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5996,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,Z7586,Z2576,Z2576⟩,Z3613⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5340 u90 90),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1825,Z6248,Z1825,Z1825⟩,Z2772,Z3786⟩,⟨⟨Z1032,Z5492,Z1032,Z1032⟩,⟨Z1972,Z6508,Z1972,Z1972⟩,(R u57 Z3022 57),(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4847 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1388,(R Z5748 u117 117),Z1388,Z1388⟩,⟨(R Z2321 u61 61),Z6890,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R Z5216 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1650,Z6046,Z1650,Z1650⟩,⟨Z2645,(R Z7733 u28 28),Z2645,Z2645⟩,Z3653⟩,⟨⟨(R u7 Z722 7),(R Z5365 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u108 Z1855 108),(R Z6362 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u56 Z2828 56),Z3835⟩,⟨⟨(R Z1102 u30 30),Z5540,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,(R Z6562 u28 28),Z2041,Z2041⟩,Z3119,Z4379⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4892 u76 76) u114 114),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1464,(R (R Z5839 u114 114) u117 117),Z1464,Z1464⟩,⟨Z2401,Z7120,Z2401,Z2401⟩,Z3458⟩,⟨⟨Z473,Z5261,Z473,Z473⟩,⟨(R u65 Z1701 65),Z6118,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,Z7825,Z2666,Z2666⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5404 u90 90) u114 114) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6416,Z1897,Z1897⟩,(R (R u56 Z2904 56) u64 64),Z3877⟩,⟨⟨Z1128,Z5596,Z1128,Z1128⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6622,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3208 126),(R Z4659 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z4973 u114 114),Z268,Z268⟩,⟨(R u126 Z1546 126),Z5950,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2489 80),(R Z7354 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3566⟩,⟨⟨Z599,Z5296,Z599,Z599⟩,⟨(R Z1762 u114 114),Z6182,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R (R Z2713 u114 114) u120 120),Z3756⟩,⟨⟨(R Z943 u23 23),Z5452,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1948 u46 46),Z6452,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2956 121),(R (R Z4027 u76 76) u114 114)⟩,⟨⟨(R u56 Z1197 56),Z5655,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 Z2175 108),Z6688,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3319,(R Z4776 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4820 u76 76) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5709,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2282 108),(R Z6846 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3375⟩,⟨⟨(R u7 Z340 7),Z5040,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1634,Z6004,Z1634,Z1634⟩,⟨Z2584,(R Z7591 u28 28),Z2584,Z2584⟩,Z3617⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5346 u90 90) u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1834,Z6264,Z1834,Z1834⟩,(R u62 Z2781 62),Z3805⟩,⟨⟨(R Z1049 u23 23),(R Z5504 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1981 7),Z6516,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4853 u76 76) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1392,Z5766,Z1392,Z1392⟩,⟨Z2346,Z6894,Z2346,Z2346⟩,Z3433⟩,⟨⟨(R u65 Z430 65),Z5224,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z6056,Z1659,Z1659⟩,⟨Z2649,(R Z7742 u28 28),Z2649,Z2649⟩,Z3663⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R Z5374 u90 90),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨(R u108 Z1861 108),Z6380,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u63 Z2839 63),Z3859⟩,⟨⟨Z1113,Z5549,Z1113,Z1113⟩,⟨Z2048,Z6572,Z2048,Z2048⟩,(R u126 Z3195 126),Z4475⟩⟩,⟨⟨⟨Z163,Z4935,Z163,Z163⟩,⟨Z1484,(R (R Z5853 u114 114) u117 117),Z1484,Z1484⟩,⟨(R u63 Z2415 63),(R Z7132 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3505⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5269,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1723,(R Z6130 u28 28),Z1723,Z1723⟩,(R u56 (R u20 Z2673 20) 56),Z3710⟩,⟨⟨Z864,Z5419,Z864,Z864⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6424,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u57 Z2940 57),Z3881⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5615,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6634,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u63 Z3229 63),(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z291,Z4983,Z291,Z291⟩,⟨(R u63 Z1560 63),Z5964,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z7512 u28 28),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3572⟩,⟨⟨Z621,(R Z5315 u90 90),Z621,Z621⟩,⟨(R Z1787 u43 43),Z6192,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R Z2717 u84 84) u120 120),Z3760⟩,⟨⟨(R u20 Z971 20),Z5462,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1953,Z6468,Z1953,Z1953⟩,(R u121 Z2960 121),Z4067⟩,⟨⟨(R u87 Z1210 87),Z5664,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6713,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3323,(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4828 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),Z5725,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,Z6864,Z2306,Z2306⟩,Z3385⟩,⟨⟨Z387,(R Z5195 u90 90),Z387,Z387⟩,⟨Z1639,Z6012,Z1639,Z1639⟩,⟨Z2619,(R Z7596 u28 28),Z2619,Z2619⟩,Z3633⟩,⟨⟨Z683,(R Z5353 u90 90),Z683,Z683⟩,⟨(R u108 Z1846 108),Z6284,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u62 Z2789 62),Z3823⟩,⟨⟨Z1076,(R Z5517 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6530,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121),(R (R Z4291 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4866 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5777 u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z6899,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3443⟩,⟨⟨Z446,Z5239,Z446,Z446⟩,⟨(R u1 Z1677 1),Z6076,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2658,(R Z7749 u28 28),Z2658,Z2658⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R Z5380 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1867,Z6400,Z1867,Z1867⟩,(R u56 Z2882 56),Z3863⟩,⟨⟨Z1118,Z5564,Z1118,Z1118⟩,⟨(R (R Z2078 u72 72) u103 103),Z6584,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u126 Z3200 126),Z4523⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4944 u90 90),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1497,Z5874,Z1497,Z1497⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z7165,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3521⟩,⟨⟨Z514,Z5275,Z514,Z514⟩,⟨Z1732,Z6158,Z1732,Z1732⟩,Z2680,Z3733⟩,⟨⟨(R u20 Z879 20),(R Z5427 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1925,Z6432,Z1925,Z1925⟩,(R u57 Z2947 57),Z3885⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5630,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2136,Z6650,Z2136,Z2136⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4996 u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1574 u23 23),Z5978,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u57 Z2509 57),Z7521,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩,⟨⟨Z635,(R (R Z5323 u90 90) u117 117),Z635,Z635⟩,⟨(R u107 Z1799 107),Z6212,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2731,Z3764⟩,⟨⟨(R u20 Z977 20),Z5471,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1960,Z6492,Z1960,Z1960⟩,(R u121 Z2964 121),Z4091⟩,⟨⟨(R u57 Z1242 57),Z5680,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2226 107),Z6795,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3331,(R (R Z4788 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4805 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1277 121),(R Z5689 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6816,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3351⟩,⟨⟨(R u7 Z306 7),(R Z5015 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5988,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),Z7565,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3608⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5333 u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1821,Z6232,Z1821,Z1821⟩,(R Z2741 u61 61),Z3782⟩,⟨⟨(R u20 Z989 20),Z5486,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1968,Z6502,Z1968,Z1968⟩,(R u126 (R u121 Z2992 121) 126),Z4199⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4839 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,Z5736,Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z6887,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R u1 Z405 1),(R Z5206 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u80 Z1644 80),Z6028,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2635,Z7717,Z2635,Z2635⟩,Z3647⟩,⟨⟨(R u7 Z716 7),(R (R Z5359 u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z1852 108),Z6356,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2825,Z3830⟩,⟨⟨Z1095,Z5530,Z1095,Z1095⟩,⟨(R u7 Z1997 7),(R Z6552 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4883 u76 76) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1447,(R Z5826 u114 114),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z7017,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3452⟩,⟨⟨Z459,(R Z5252 u114 114),Z459,Z459⟩,⟨(R u65 Z1695 65),Z6104,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,Z7798,Z2663,Z2663⟩,Z3677⟩,⟨⟨(R u65 Z843 65),(R (R Z5397 u90 90) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z6410 u28 28),Z1893,Z1893⟩,(R (R u56 Z2899 56) u64 64),Z3874⟩,⟨⟨Z1125,(R Z5577 u117 117),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z6608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3205 126),Z4583⟩⟩,⟨⟨⟨Z247,(R Z4960 u114 114),Z247,Z247⟩,⟨(R u126 Z1536 126),Z5910,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z7285,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3534⟩,⟨⟨Z548,Z5290,Z548,Z548⟩,⟨(R Z1759 u114 114),Z6168,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u56 (R u20 Z2685 20) 56),Z3741⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5447,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1945 u46 46),Z6445,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2953 121),(R Z4011 u76 76)⟩,⟨⟨(R u20 Z1193 20),(R Z5641 u114 114),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6680,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R u126 Z3306 126),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4813 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5698 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3359⟩,⟨⟨(R u7 Z335 7),(R Z5030 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5998,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2579,(R Z7588 u28 28),Z2579,Z2579⟩,Z3614⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5342 u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1828,Z6252,Z1828,Z1828⟩,(R u62 (R u56 Z2774 56) 62),Z3787⟩,⟨⟨(R Z1044 u23 23),(R (R Z5495 u114 114) u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1974,Z6510,Z1974,Z1974⟩,(R u63 (R u57 Z3029 57) 63),Z4247⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4849 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1389,Z5761,Z1389,Z1389⟩,⟨Z2336,(R Z6891 u28 28),Z2336,Z2336⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z5218 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1651 80),Z6048,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2646,(R Z7734 u28 28),Z2646,Z2646⟩,Z3654⟩,⟨⟨(R u7 Z723 7),(R Z5366 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1858 108),(R Z6364 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u63 (R u56 Z2830 56) 63),Z3837⟩,⟨⟨Z1103,Z5543,Z1103,Z1103⟩,⟨(R u56 Z2042 56),(R Z6564 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 (R u121 Z3156 121) 126),Z4383⟩⟩,⟨⟨⟨Z159,(R (R Z4899 u76 76) u117 117),Z159,Z159⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5841 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),(R Z7128 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3500⟩,⟨⟨Z484,(R Z5262 u114 114),Z484,Z484⟩,⟨(R u65 Z1704 65),Z6120,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2667 56),Z7848,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3696⟩,⟨⟨(R u65 Z853 65),(R (R Z5406 u90 90) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6418,Z1902,Z1902⟩,(R u57 Z2933 57),Z3878⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5600,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 Z2115 121),Z6626,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3209 126),Z4667⟩⟩,⟨⟨⟨Z269,(R Z4975 u117 117),Z269,Z269⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨(R u80 Z2490 80),Z7490,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3568⟩,⟨⟨Z609,(R (R Z5299 u114 114) u117 117),Z609,Z609⟩,⟨(R Z1763 u114 114),Z6184,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3757⟩,⟨⟨Z958,Z5457,Z958,Z958⟩,⟨(R Z1949 u46 46),(R Z6456 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2957 121),(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u20 Z1199 20),(R Z5657 u114 114),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 Z2177 108),Z6702,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3320,(R Z4777 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4821 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,(R Z5711 u114 114),Z1341,Z1341⟩,⟨(R u108 Z2285 108),Z6856,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3380⟩,⟨⟨(R u7 Z341 7),(R (R Z5043 u114 114) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u80 Z1635 80),Z6006,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2585,(R Z7592 u28 28),Z2585,Z2585⟩,Z3619⟩,⟨⟨(R u80 Z679 80),(R (R Z5348 u90 90) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1837,Z6268,Z1837,Z1837⟩,(R u62 (R u56 Z2783 56) 62),Z3806⟩,⟨⟨(R u87 Z1051 87),Z5509,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1984 7),Z6524,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4860 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1393,(R Z5768 u114 114),Z1393,Z1393⟩,⟨Z2347,Z6895,Z2347,Z2347⟩,Z3437⟩,⟨⟨(R u65 Z431 65),Z5227,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z6058,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,(R Z7743 u28 28),Z2652,Z2652⟩,Z3665⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R Z5375 u90 90),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨(R u108 Z1862 108),Z6382,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z3860⟩,⟨⟨Z1114,(R Z5560 u114 114),Z1114,Z1114⟩,⟨Z2052,Z6576,Z2052,Z2052⟩,(R u126 Z3197 126),Z4483⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4938 u90 90),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1490,(R Z5855 u114 114),Z1490,Z1490⟩,⟨(R u63 Z2417 63),(R Z7135 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3506⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5270,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1724,Z6134,Z1724,Z1724⟩,(R u56 Z2677 56),Z3712⟩,⟨⟨(R u20 Z866 20),Z5423,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6426,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u57 Z2941 57),Z3882⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5625,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6636,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u63 Z3230 63),(R Z4737 u76 76)⟩⟩,⟨⟨⟨Z292,(R Z4987 u117 117),Z292,Z292⟩,⟨(R u63 Z1563 63),Z5968,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z7513,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3574⟩,⟨⟨Z623,(R Z5319 u90 90),Z623,Z623⟩,⟨Z1788,(R Z6196 u28 28),Z1788,Z1788⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z3761⟩,⟨⟨(R u20 Z973 20),Z5465,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1954,Z6472,Z1954,Z1954⟩,(R u121 Z2961 121),Z4075⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5666 u114 114),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6738 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3324,(R (R Z4785 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4830 u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1369,(R Z5726 u114 114),Z1369,Z1369⟩,⟨Z2308,Z6867,Z2308,Z2308⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R Z5196 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u80 Z1640 80),Z6020,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2620,Z7622,Z2620,Z2620⟩,Z3641⟩,⟨⟨(R u80 Z689 80),(R Z5355 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1847,Z6288,Z1847,Z1847⟩,(R u62 Z2790 62),Z3826⟩,⟨⟨Z1077,Z5519,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6532,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4297 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4876 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5784 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2384 126),Z6900,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3445⟩,⟨⟨Z450,(R Z5241 u114 114),Z450,Z450⟩,⟨(R u1 Z1678 1),Z6080,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2659,(R Z7752 u28 28),Z2659,Z2659⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R Z5390 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6402,Z1871,Z1871⟩,(R u56 Z2884 56),Z3864⟩,⟨⟨Z1119,(R Z5566 u114 114),Z1119,Z1119⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6592,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u126 Z3201 126),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4946 u90 90) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1498,Z5878,Z1498,Z1498⟩,⟨Z2454,Z7204,Z2454,Z2454⟩,Z3522⟩,⟨⟨(R Z515 u43 43),Z5285,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1734,Z6160,Z1734,Z1734⟩,(R u20 Z2681 20),Z3735⟩,⟨⟨Z882,Z5429,Z882,Z882⟩,⟨Z1928,Z6438,Z1928,Z1928⟩,(R (R u57 Z2948 57) u61 61),Z3886⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5632 u114 114),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2145,Z6652,Z2145,Z2145⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4998 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1580,Z5980,Z1580,Z1580⟩,⟨(R u57 Z2512 57),(R Z7526 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3593⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5325 u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u107 Z1805 107),Z6214,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2732,Z3775⟩,⟨⟨(R u20 Z980 20),Z5481,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1961,(R Z6494 u28 28),Z1961,Z1961⟩,(R u62 (R u57 Z2966 57) 62),Z4095⟩,⟨⟨(R u57 Z1245 57),(R Z5681 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2230 107),(R Z6796 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3333,(R (R Z4791 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4807 u76 76) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1279 121),Z5691,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6829 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3352⟩,⟨⟨(R u7 Z310 7),(R Z5017 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1606,(R Z5990 u28 28),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z7568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨Z652,(R (R Z5336 u90 90) u117 117),Z652,Z652⟩,⟨Z1822,Z6240,Z1822,Z1822⟩,(R Z2743 u61 61),Z3783⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5488 u114 114),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1969,Z6504,Z1969,Z1969⟩,(R u126 (R u121 Z2997 121) 126),(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4842 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1381,(R (R Z5739 u114 114) u117 117),Z1381,Z1381⟩,⟨(R (R Z2319 u46 46) u61 61),Z6888,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u65 Z415 65),Z5214,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1646 80),Z6030,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2642,Z7722,Z2642,Z2642⟩,Z3649⟩,⟨⟨(R u7 Z719 7),(R Z5361 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 Z1853 108),Z6358,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u56 Z2826 56),Z3832⟩,⟨⟨(R Z1098 u30 30),Z5532,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R Z6558 u28 28),Z2030,Z2030⟩,(R u108 Z3116 108),Z4339⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4885 u76 76) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1459,(R Z5828 u117 117),Z1459,Z1459⟩,⟨(R u126 Z2393 126),(R Z7085 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3454⟩,⟨⟨Z461,Z5256,Z461,Z461⟩,⟨(R u65 Z1698 65),Z6108,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z7801,Z2664,Z2664⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R Z5399 u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R Z6412 u28 28),Z1894,Z1894⟩,(R (R u56 Z2900 56) u64 64),Z3875⟩,⟨⟨Z1126,(R Z5592 u114 114),Z1126,Z1126⟩,⟨(R u57 Z2100 57),Z6610,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3206 126),Z4623⟩⟩,⟨⟨⟨Z259,Z4969,Z259,Z259⟩,⟨(R u126 Z1541 126),Z5918,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2485 108),Z7309,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3563⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5292 u114 114),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1760,Z6172,Z1760,Z1760⟩,(R u20 Z2686 20),Z3752⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5448 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1946 u46 46),Z6448,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2954 121),(R Z4019 u76 76)⟩,⟨⟨(R u20 Z1194 20),(R Z5648 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u108 Z2166 108),Z6682,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R Z3315 u120 120) u127 127),(R (R Z4768 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4816 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5700,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2279 108),(R Z6841 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3372⟩,⟨⟨(R u7 Z337 7),Z5034,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6000,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2581,(R Z7589 u28 28),Z2581,Z2581⟩,Z3615⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5344 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1830,(R Z6256 u28 28),Z1830,Z1830⟩,(R u62 Z2777 62),Z3801⟩,⟨⟨(R Z1046 u23 23),(R Z5497 u114 114),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1975,Z6512,Z1975,Z1975⟩,(R u63 (R u57 Z3031 57) 63),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4851 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1390,(R Z5762 u114 114),Z1390,Z1390⟩,⟨Z2342,Z6892,Z2342,Z2342⟩,Z3428⟩,⟨⟨(R u65 Z427 65),Z5220,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1652 80),Z6050,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2647,(R Z7736 u28 28),Z2647,Z2647⟩,Z3656⟩,⟨⟨(R u7 Z725 7),(R (R Z5369 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z1859 108),Z6368,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u63 (R u56 Z2833 56) 63),Z3854⟩,⟨⟨Z1108,(R Z5545 u114 114),Z1108,Z1108⟩,⟨(R u56 Z2044 56),(R Z6566 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 (R u121 Z3157 121) 126),Z4391⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4923,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5845,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2409 63),(R Z7129 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3501⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5264 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1706,Z6124,Z1706,Z1706⟩,(R u20 Z2670 20),Z3707⟩,⟨⟨(R u65 Z854 65),(R Z5410 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6420,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u57 Z2935 57),Z3879⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5606,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u121 Z2117 121),Z6628,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3210 126),(R (R Z4679 u114 114) u117 117)⟩⟩,⟨⟨⟨Z270,Z4977,Z270,Z270⟩,⟨Z1554,Z5956,Z1554,Z1554⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z7491 u28 28),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3569⟩,⟨⟨Z615,(R Z5301 u114 114),Z615,Z615⟩,⟨(R Z1764 u114 114),Z6188,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z3758⟩,⟨⟨(R u87 Z961 87),(R Z5458 u114 114),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1950 u46 46),Z6460,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2958 121),Z4055⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),(R Z5659 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2187,Z6708,Z2187,Z2187⟩,Z3321,(R (R Z4778 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4822 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,(R Z5713 u117 117),Z1358,Z1358⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6858,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3382⟩,⟨⟨(R u7 Z344 7),(R Z5045 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1637,Z6008,Z1637,Z1637⟩,⟨Z2586,(R Z7594 u28 28),Z2586,Z2586⟩,Z3620⟩,⟨⟨(R u80 Z680 80),(R Z5350 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1839 u44 44),Z6272,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u62 (R u56 Z2786 56) 62),Z3808⟩,⟨⟨Z1054,Z5511,Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6526,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4862 u76 76) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1427,Z5772,Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z6896,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3439⟩,⟨⟨Z436,(R Z5231 u117 117),Z436,Z436⟩,⟨(R u1 Z1666 1),Z6060,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,(R Z7745 u28 28),Z2655,Z2655⟩,Z3666⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R (R Z5376 u90 90) u114 114),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨Z1863,Z6394,Z1863,Z1863⟩,(R u56 Z2879 56),Z3861⟩,⟨⟨Z1115,Z5561,Z1115,Z1115⟩,⟨Z2067,Z6580,Z2067,Z2067⟩,(R u126 Z3198 126),(R Z4491 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4939 u90 90),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1495,(R (R Z5858 u114 114) u117 117),Z1495,Z1495⟩,⟨(R Z2423 u43 43),(R Z7136 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3512⟩,⟨⟨(R Z491 u90 90),(R Z5271 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1726,Z6136,Z1726,Z1726⟩,(R u56 Z2678 56),Z3713⟩,⟨⟨(R u20 Z875 20),(R Z5425 u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6428,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u57 Z2945 57),Z3883⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5626 u114 114),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2126 121),Z6644,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 Z3231 63),(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z293,Z4989,Z293,Z293⟩,⟨(R u63 Z1566 63),Z5974,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u80 Z2500 80),Z7517,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3575⟩,⟨⟨Z625,(R Z5320 u90 90),Z625,Z625⟩,⟨(R Z1790 u43 43),Z6200,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2722,Z3762⟩,⟨⟨(R u20 Z974 20),(R Z5467 u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1957,Z6476,Z1957,Z1957⟩,(R u121 Z2962 121),Z4079⟩,⟨⟨Z1235,(R Z5668 u117 117),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6746,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3326,(R (R Z4786 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4834 u76 76) u117 117),Z35,Z35⟩,⟨Z1370,Z5730,Z1370,Z1370⟩,⟨Z2310,Z6876,Z2310,Z2310⟩,Z3388⟩,⟨⟨(R u1 Z392 1),(R Z5200 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1641,Z6022,Z1641,Z1641⟩,⟨Z2623,Z7625,Z2623,Z2623⟩,Z3642⟩,⟨⟨(R u80 Z692 80),(R Z5356 u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1848,Z6292,Z1848,Z1848⟩,(R u62 Z2792 62),Z3827⟩,⟨⟨Z1079,Z5521,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z6534 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4877 u76 76) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5817 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z6918,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3446⟩,⟨⟨Z452,(R Z5243 u117 117),Z452,Z452⟩,⟨(R u65 Z1689 65),Z6092,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z7753 u28 28),Z2660,Z2660⟩,Z3672⟩,⟨⟨(R u1 Z828 1),(R (R Z5391 u90 90) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,Z6404,Z1879,Z1879⟩,(R u56 Z2885 56),Z3866⟩,⟨⟨Z1121,(R Z5568 u117 117),Z1121,Z1121⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6596,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u126 Z3202 126),Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4948 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1499,Z5890,Z1499,Z1499⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7217 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R Z519 u43 43),(R Z5286 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1735,Z6162,Z1735,Z1735⟩,(R u20 Z2682 20),Z3737⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5435,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z6440,Z1931,Z1931⟩,(R u121 Z2949 121),(R Z3975 u76 76)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5634 u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6656,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5000,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 Z1581 87),Z5982,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u57 Z2515 57),(R Z7529 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3594⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5328 u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6216,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z2735,Z3776⟩,⟨⟨(R u20 Z982 20),(R Z5482 u114 114),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1962,(R Z6496 u28 28),Z1962,Z1962⟩,(R u62 (R u57 Z2970 57) 62),Z4115⟩,⟨⟨(R u57 Z1248 57),(R Z5683 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2233 107),Z6804,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3335,(R (R (R Z4793 u76 76) u90 90) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24310 ok24310)
