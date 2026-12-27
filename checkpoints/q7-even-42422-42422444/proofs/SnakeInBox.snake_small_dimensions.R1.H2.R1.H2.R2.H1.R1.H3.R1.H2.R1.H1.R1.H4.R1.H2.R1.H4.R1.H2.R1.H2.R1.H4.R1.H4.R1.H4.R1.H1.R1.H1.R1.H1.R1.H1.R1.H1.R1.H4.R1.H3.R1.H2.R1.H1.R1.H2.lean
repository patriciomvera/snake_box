import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s34585 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 828759099868315690) (lf 90117)) (node (lf 55528894308389) (lf 136347495645224) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140427) (lf 125352782102618) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906480301) (lf 1130534361910591562) (lf 15906480301) (lf 15906480301))) (node (node (lf 1400971) (lf 918836587893719098) (lf 972891874627551302) (lf 1400971)) (node (lf 6936768500368374268044) (lf 126455380754476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 134699301781512) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 999900281473581064) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 15301640203) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 918836585679126586) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6241820701) (lf 1130493676758532122) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 675621312663830548) (lf 3326217) (lf 3326217))) (node (node (lf 12684861595) (lf 112160655638556) (lf 12684861595) (lf 12684861595)) (node (lf 5570617411) (lf 9150611991234194735176) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 1103509463463952426) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 1044936278955327514) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 837755301926486044) (lf 972878686393663536) (lf 1204359)) (node (lf 11745419427) (lf 1032232) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 123153758896224) (lf 15906480269) (lf 15906480269)) (node (lf 974965) (lf 1103512766159634536) (lf 974965) (lf 974965))) (node (node (lf 7527046286980775231620) (lf 12885426187) (lf 8781695128555888640080) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 1008916274136809524) (lf 7449600047) (lf 7449600047)) (node (lf 5973270551) (lf 1130493675819008012) (lf 5973270551) (lf 5973270551)) (node (lf 1007675) (lf 8781650052977196253192) (lf 1007675) (lf 1007675))) (node (node (lf 954848892909928580) (lf 1138794) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276699) (lf 102263037968442) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424664121374) (lf 1130496975964553252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 972858889278636052) (lf 3277079) (lf 3277079))) (node (node (lf 1302679) (lf 9150611967044938924060) (lf 1302679) (lf 1302679)) (node (lf 14295867525) (lf 112157300310092) (lf 14295867525) (lf 14295867525)) (node (lf 135805726941351) (lf 1130525564072607792) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 7010555471708161441828) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 116557292929064) (lf 104465953243198) (lf 9463472261)) (node (lf 58827831877675) (lf 109962706092076) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 136347898544234) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7969669054559328321544) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 13691314252) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 116555346772020) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769429) (lf 1044912087619141644) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007229) (lf 8781343810401557757964) (lf 2007229) (lf 2007229))) (node (node (lf 12416360585) (lf 85770363011100) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956079) (lf 123158187999296) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025179345) (lf 1103503965503078436) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 828753600967917590) (lf 3195179) (lf 3195179))) (node (node (lf 1581213) (lf 116553870114856) (lf 1581213) (lf 1581213)) (node (lf 57730333745223) (lf 136353133035596) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 134705745166440) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 7969930278730879074340) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 11543863340) (lf 972891881070067792) (lf 1368199)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 1103463281693196296) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 747672309632122888) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 737291) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 1117018059967332404) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 1130488178931875862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 8560081960708442816524) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 102265050841116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 8265096218100487585864) (lf 21475369008) (lf 21475369008)) (node (lf 1035953273856082082) (lf 1130522264866586662) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 1044917583901933590) (lf 3359035) (lf 3359035))) (node (node (lf 3422904355) (lf 112156226453544) (lf 3422904355) (lf 3422904355)) (node (lf 1044953874766045320) (lf 1035944469642133588) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 61030076801067) (lf 134704670638150) (lf 61030076801067) (lf 61030076801067)) (node (lf 3309935) (lf 1044936279760633894) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155655) (lf 3473789) (lf 101166478835754) (lf 155655)) (node (lf 125905692565637) (lf 123152416636968) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285802504266) (lf 868442) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826438324303) (lf 1103509466014089296) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 80999653353768227677749252) (lf 1026922978950807610) (lf 999917870841004102) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 94566456573996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995624981) (lf 1130517864806744072) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956299993) (lf 972852292208869384) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013756563) (lf 125353654730852) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 8265096210403906191418) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 134702523695130) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 828752501322055700) (lf 3326221) (lf 3326221))) (node (node (lf 14832345237) (lf 8265096193911231774748) (lf 14832345237) (lf 14832345237)) (node (lf 14161633475) (lf 136352864600136) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 138001058758704) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 6494001601647080685604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 10470088732) (lf 855780690921766960) (lf 1335435)) (node (lf 26940786663461) (lf 1008900880973856812) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 126459138850916) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 630578719320277000) (lf 974947) (lf 974947))) (node (node (lf 253959) (lf 109957203165195) (lf 253959) (lf 253959)) (node (lf 16040468655) (lf 109959619084340) (lf 16040468655) (lf 16040468655)) (node (lf 6375923735) (lf 1130500272888872972) (lf 6375923735) (lf 6375923735)) (node (lf 893021) (lf 666609715362562060) (lf 893021) (lf 893021))) (node (node (lf 1302679) (lf 16643981323) (lf 1302679) (lf 1302679)) (node (lf 9224227824150619963546) (lf 109964048269376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160269275294) (lf 134702523777060) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277083) (lf 8191291198819703324692) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 10470015004) (lf 12819095707) (lf 12819095707)) (node (lf 954875284611940484) (lf 8412724216084984234060) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1108016365787996326) (lf 1130534360165761072) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408215) (lf 8560081973902582349860) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 126453166161960) (lf 1044939579503476798) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 918828888023990316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 137999716098084) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 6125057697579801018376) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 125351037190196) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101272277) (lf 1103473178103300116) (lf 15101272277) (lf 15101272277)) (node (lf 9445858999802391134396) (lf 8560027917512914272268) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1777849) (lf 94568469331996) (lf 1777849) (lf 1777849)) (node (lf 96114251527134608856825886) (lf 1035933475868033088) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101272273) (lf 1130534359360454692) (lf 15101272273) (lf 15101272273)) (node (lf 3457325) (lf 8560054944608236683286) (lf 3457325) (lf 3457325))) (node (node (lf 15101075613) (lf 8456142888) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852041) (lf 116555346821204) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 138001460543550) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375461) (lf 765703200816054310) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064116) (lf 999917876880851032) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 94565114265644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322191048) (lf 1130488177992351752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007253) (lf 7010528434717234380808) (lf 2007253) (lf 2007253))) (node (node (lf 14026940553) (lf 9060728922) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461703188) (lf 136347495776308) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357895706) (lf 1130496975025029142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 999900281742016524) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 7527172387765978988572) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575609) (lf 1008916274136957000) (lf 12953575609) (lf 12953575609)) (node (lf 13134604255219359170596) (lf 1103512761730449446) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3277119) (lf 8191327228716233981974) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 1117004865827602472) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 1117009263874359380) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261609002) (lf 138004279394374) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473779) (lf 972868784883286054) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 1044928579018211370) (lf 548899)) (node (lf 125355399856260) (lf 1117018059967332392) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832738507) (lf 1032282) (lf 14832738507) (lf 14832738507)) (node (lf 13503584176538449985582) (lf 1103503968992739416) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95118293082253) (lf 12483387450) (lf 1071984262045827142) (lf 95118293082253)) (node (lf 3288719399) (lf 102261695397940) (lf 3288719399) (lf 3288719399)) (node (lf 14564368595) (lf 1130525561388253192) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812360920) (lf 7969903241739952013320) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46732801187861) (lf 1117019160485757030) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115739) (lf 102261695660090) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1130514567479771162) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 747678906701889556) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 15369609411) (lf 8486457149184428113996) (lf 15369609411) (lf 15369609411)) (node (lf 61029808136231) (lf 138000521019440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 8560036937906308562980) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 85770967695388) (lf 999895880608301104) (lf 1597603)) (node (lf 57727649128487) (lf 94566456131628) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 136354743648356) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 666607516339306504) (lf 1007699) (lf 1007699))) (node (node (lf 1187979) (lf 109960491778120) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 112157300195380) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 134699570216972) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 675616914617319436) (lf 2056413) (lf 2056413))) (node (node (lf 1515671) (lf 136348502573176) (lf 1515671) (lf 1515671)) (node (lf 12685107373) (lf 918839884214009920) (lf 12685107373) (lf 12685107373)) (node (lf 53332690051153) (lf 1130507971080994852) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522845) (lf 8560289130689348747284) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 1008900880973791272) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964864132) (lf 1008918475173527628) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 57731273498697) (lf 12349038662) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 972878685588357156) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1351813) (lf 136348502523944) (lf 122058139484230) (lf 1351813)) (node (lf 102816082665643) (lf 112161729380396) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750363153) (lf 138001460928574) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056403) (lf 7010501413119470108680) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 8456454196) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930377) (lf 1130500273425743892) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902529118) (lf 765688907164893196) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50029725442067) (lf 85767947190300) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575583) (lf 12885934144) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 138001058676774) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 8560081966206000955414) (lf 3244337) (lf 3244337))) (node (node (lf 15101075601) (lf 12482723880) (lf 15101075601) (lf 15101075601)) (node (lf 15638077641) (lf 8412724220483030745172) (lf 15638077641) (lf 15638077641)) (node (lf 128108541542600) (lf 1130525565012131902) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506533) (lf 7969786164642314584102) (lf 3506533) (lf 3506533)))) (node (node (node (lf 900799099506311300) (lf 126453166161972) (lf 1071978769453793374) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 8412724198492798189612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 1130494775062216712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991351) (lf 828759097586614280) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 15033171975) (lf 1204243) (lf 1204243)) (node (lf 12819308695) (lf 136347898544180) (lf 12819308695) (lf 12819308695)) (node (lf 6510321755) (lf 138001058545686) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 936825693676290060) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 8412724213885960978504) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425509) (lf 138001058709546) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 6493992588950267789338) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 1035944469373550632) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1117009264277127252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742821) (lf 1130517869235929162) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 8781559997477323096102) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 8560289142783976652842) (lf 1204357)) (node (lf 10846892702916925472774) (lf 868392) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15906513101) (lf 1026943868799320160) (lf 15906513101) (lf 15906513101)) (node (lf 131407076245678) (lf 1130534362850115672) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 1008911878707740736) (lf 8560289160376162697290) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 12885426228) (lf 4228243499) (lf 4228243499)) (node (lf 14564368533) (lf 1130534357481406472) (lf 14564368533) (lf 14564368533)) (node (lf 2056315) (lf 8560226073697495678984) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 126453166358630) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909018) (lf 125356808634426) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523604059) (lf 1130534358689366042) (lf 8523604059) (lf 8523604059)) (node (lf 3227925) (lf 936849887495585812) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 10469720092) (lf 4228112407) (lf 4228112407)) (node (lf 13758963845) (lf 954875279644983372) (lf 13758963845) (lf 13758963845)) (node (lf 128108608643239) (lf 1130517867491098672) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342673) (lf 765702101304426532) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 9328558120) (lf 8191327243009885143088) (lf 2483101701)) (node (lf 57727112224777) (lf 864785693569187884) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 15436071014) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 828744803935240200) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 109960223506504) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 116554273030196) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510288969) (lf 1130517865075179532) (lf 6510288969) (lf 6510288969)) (node (lf 2105565) (lf 828747003226963980) (lf 2105565) (lf 2105565))) (node (node (lf 14564139159) (lf 1008892084880736284) (lf 14564139159) (lf 14564139159)) (node (lf 12684992669) (lf 954868680159297600) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 1130514568150859812) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 828752501456273430) (lf 3260711) (lf 3260711))) (node (node (lf 1581215) (lf 1116987273641295912) (lf 1581215) (lf 1581215)) (node (lf 1646665) (lf 126457528238156) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 138002669437008) (lf 57731273269289) (lf 57731273269289)) (node (lf 3277151) (lf 855774093852000292) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 1026915282369413164) (lf 972888582535184458) (lf 319495)) (node (lf 783720904639398026) (lf 8265096202707324796972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396644407632502259728) (lf 138003608412254) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 8781388844198808289288) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 126452897726554) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1117015860944044084) (lf 1466419) (lf 1466419)) (node (lf 1117015867454554312) (lf 134700107087892) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018081) (lf 8560054939110678544396) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738707987) (lf 7527109337371195686940) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1103492970520854566) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 999900282413105174) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 954873077803057192) (lf 2885984291) (lf 2885984291)) (node (lf 15638012041) (lf 1008922873220038740) (lf 15638012041) (lf 15638012041)) (node (lf 61030211084363) (lf 134703730999366) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 909828290939273254) (lf 3359083) (lf 3359083)))) (node (node (node (lf 352267) (lf 136348502523956) (lf 8560262132181328658494) (lf 352267)) (node (lf 95119232770189) (lf 1026915280154820652) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 101164197134344) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 123154363039840) (lf 5570224147) (lf 5570224147)) (node (lf 12819161239) (lf 109963645616186) (lf 12819161239) (lf 12819161239)) (node (lf 6510321749) (lf 1130517865746268182) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 8191264172823892541452) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873654468620) (lf 8265060165114212745244) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17248559281) (lf 9150593976835685220424) (lf 17248559281) (lf 17248559281)) (node (lf 15906676901) (lf 1130514568553513002) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 792718201510559770) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 123151745499176) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 1117015860944044122) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315693613) (lf 1130525565817438282) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 8191327237512327004198) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 792726997603581994) (lf 155653)) (node (lf 55528894341157) (lf 8456454184) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162635) (lf 126450951569498) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 1130522267685158992) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 102263641817146) (lf 999913472794427462) (lf 1663115)) (node (lf 8707709976289488486564) (lf 9150620983040286703660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 137997836664840) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 1044936277747367944) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 15301959780) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 112162668904506) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6241755165) (lf 1130494776270176282) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 7969669061156398088212) (lf 3178765) (lf 3178765))) (node (node (lf 14832345243) (lf 9150503880653881835548) (lf 14832345243) (lf 14832345243)) (node (lf 1663171) (lf 126457259802696) (lf 1663171) (lf 1663171)) (node (lf 61029942616103) (lf 1130531061228175402) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 1044919782925189146) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 900805696441352220) (lf 999900284157935664) (lf 1335431)) (node (lf 15503515811) (lf 136347898544168) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132620) (lf 136354475212896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 1130534363923857512) (lf 958563) (lf 958563))) (node (node (lf 253969) (lf 1116998268757737479) (lf 8560289168072744091736) (lf 253969)) (node (lf 11879702699) (lf 109958276907060) (lf 11879702699) (lf 11879702699)) (node (lf 6376022087) (lf 1130494775330652172) (lf 6376022087) (lf 6376022087)) (node (lf 2056379) (lf 8781695088973470040072) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 136348770959466) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 136351925076026) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034212558) (lf 1103478676735262756) (lf 15034212558) (lf 15034212558)) (node (lf 3293463) (lf 999880487445512212) (lf 3293463) (lf 3293463))) (node (node (lf 1564831) (lf 126454307012636) (lf 1564831) (lf 1564831)) (node (lf 15369609349) (lf 13690945612) (lf 15369609349) (lf 15369609349)) (node (lf 1108016365787996386) (lf 1103509463866605616) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490133) (lf 792723699068698660) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 123154362794024) (lf 936853188446388286) (lf 11074084997)) (node (lf 58827831894059) (lf 9150485875051465343020) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 16644030584) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 8191029983444245594120) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 13690830859) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 14227767348) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865737) (lf 1130534357749841932) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941725) (lf 6493992581253686394892) (lf 1941725) (lf 1941725))) (node (node (lf 14564139157) (lf 7527046286976412385308) (lf 14564139157) (lf 14564139157)) (node (lf 69823350956063) (lf 9150593972437638709312) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321433) (lf 1130525563267301412) (lf 15101321433) (lf 15101321433)) (node (lf 3244331) (lf 747680006213517334) (lf 3244331) (lf 3244331))) (node (node (lf 1843357) (lf 123151745187880) (lf 1843357) (lf 1843357)) (node (lf 48933166964745) (lf 13691240524) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757368004680) (lf 138004280049768) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490145) (lf 8191327236412815376420) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 999913478834339920) (lf 1122313)) (node (lf 26941055131685) (lf 954857687458938924) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 1130484879457419272) (lf 114912724066449) (lf 114912724066449)) (node (lf 958517) (lf 7969741112153366380552) (lf 958517) (lf 958517))) (node (node (lf 14026940557) (lf 1138778) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 125352782102580) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 1103472078725873686) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 101164465569804) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 7822284264148849655836) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421873) (lf 116561655005256) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 1130525563401519142) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8560199059796312801302) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 1008918473160097832) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 126458065109076) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 134705073340486) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 1071957877524906022) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3506557) (lf 936849888971980842) (lf 548871)) (node (lf 94569074278532) (lf 15033172008) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124504285601153036) (lf 136347495776346) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438324271) (lf 1130531063778312272) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81000833945388945089052676) (lf 1035930178205564986) (lf 1044953867785797702) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 136350985551916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308438262711230546) (lf 1103500665089097736) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141303956185305) (lf 999873890375745544) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 116560715481146) (lf 2039993) (lf 2039993)) (node (lf 14832804045) (lf 138001058578458) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 738671707447132180) (lf 3162383) (lf 3162383))) (node (node (lf 12684861581) (lf 8486457122796149047324) (lf 12684861581) (lf 12684861581)) (node (lf 15235375299) (lf 13422805064) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 1103486374122078256) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260747) (lf 828753601907441700) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597579) (lf 10469212171) (lf 7969849220534656024624) (lf 1597579)) (node (lf 22542605918217) (lf 94565113954348) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 15301689444) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 7969624018563054534664) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 109960491647048) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 954875276826345524) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856315781190) (lf 134702523580428) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1711434936395595868) (lf 7969660049559096819724) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1237141) (lf 16644137080) (lf 1237141) (lf 1237141)) (node (lf 9224218816401005428890) (lf 9150485886046581620800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269275294) (lf 101166076616740) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375389) (lf 8560226080294565445652) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 837764092583575592) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649868420) (lf 1008918473831350348) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1108016365720846502) (lf 138001461477438) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 101166076182564) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155205) (lf 1105960) (lf 111063023042630) (lf 1155205)) (node (lf 90068884532267570048622602) (lf 8265060173910305767468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750412361) (lf 134701181263908) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 6272631650169745866760) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 1008922874092453972) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 7114276916) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762026697) (lf 1130494775867523092) (lf 136903762026697) (lf 136903762026697)) (node (lf 69826975227967) (lf 828753600296828940) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14564139145) (lf 9150359765465805717532) (lf 14564139145) (lf 14564139145)) (node (lf 11732696719620923834398) (lf 12885770304) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17248821457) (lf 1130496976098770982) (lf 17248821457) (lf 17248821457)) (node (lf 3522861) (lf 828759098526138390) (lf 3522861) (lf 3522861))) (node (node (lf 1581201) (lf 102260621656104) (lf 1581201) (lf 1581201)) (node (lf 57729796874249) (lf 14227816532) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 1130514569895690302) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391845) (lf 8781415882289246978086) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605864921497911300) (lf 6040223755) (lf 1044953873154637912) (lf 79791760605864921497911300)) (node (lf 59926672416781) (lf 11543461932) (lf 59926672416781) (lf 59926672416781)) (node (lf 8265082710607389065360) (lf 1103472077786349576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 765686708141637640) (lf 2023543) (lf 2023543))) (node (node (lf 1450129) (lf 8456454155) (lf 1450129) (lf 1450129)) (node (lf 1387172460461588500) (lf 8456585268) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584816600607743361050) (lf 1103478675795738646) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 1044936278015803404) (lf 3260675) (lf 3260675))) (node (node (lf 837756402579759242) (lf 900805693421453340) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953575601) (lf 109958277054536) (lf 12953575601) (lf 12953575601)) (node (lf 13134604257418382426148) (lf 1130534359494672422) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 8560262110191096102934) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 112158642372648) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 116556689129556) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261412394) (lf 134706147213382) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506547) (lf 999890383050162214) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 1071950177185087530) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 125352782102568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480331) (lf 136347898544218) (lf 15906480331) (lf 15906480331)) (node (lf 13503584176538181550126) (lf 1103509466550960216) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552868493) (lf 1116994971498381370) (lf 8191291228506517274698) (lf 112711552868493)) (node (lf 4228259887) (lf 12482723892) (lf 4228259887) (lf 4228259887)) (node (lf 14832804051) (lf 1103509461182251016) (lf 14832804051) (lf 14832804051)) (node (lf 9445854497302812360888) (lf 8191264170624869285896) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182836931262867980292) (lf 1117019160754192486) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 12482986042) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 1130517866014703642) (lf 6510338139) (lf 6510338139)) (node (lf 3293455) (lf 7674593213570546450452) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 954848891365916700) (lf 2080595991) (lf 2080595991)) (node (lf 15369674947) (lf 954875278302806092) (lf 15369674947) (lf 15369674947)) (node (lf 65427854647335) (lf 1103492971191943216) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211601) (lf 8781397866791225835556) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 94560953106439) (lf 1044931877553094704) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 837764095804915756) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 15301853284) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 7674512142180183867400) (lf 1007667) (lf 1007667))) (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 13690830900) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 137998105100300) (lf 6510288981) (lf 6510288981)) (node (lf 2056381) (lf 7453160222693544607756) (lf 2056381) (lf 2056381))) (node (node (lf 1777815) (lf 918820090991149084) (lf 1777815) (lf 1777815)) (node (lf 12685107357) (lf 112163071557696) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 134701180829732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 828747003898052630) (lf 3195173) (lf 3195173))) (node (node (lf 1302685) (lf 1035922479140667432) (lf 1302685) (lf 1302685)) (node (lf 6912811079) (lf 1026932872340865100) (lf 6912811079) (lf 6912811079)) (node (lf 57731273498665) (lf 16845832262) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473755) (lf 999900283352629284) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 136348770959400) (lf 127555697705030) (lf 1105927)) (node (lf 102815948431523) (lf 9150503889449974857772) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553310987325458780586000) (lf 16845283398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 738665110377365512) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 116557293273172) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 1026943867054456884) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101272265) (lf 134702523645972) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529086) (lf 7453250294686092181516) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738724379) (lf 1008892084880834588) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1116998269160849472) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 1130507971215212582) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 101165136658454) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880251736208) (lf 1116994970222805032) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14027399305) (lf 8486511196778003169364) (lf 14027399305) (lf 14027399305)) (node (lf 1117020816129425608) (lf 1103509464806129726) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 8560081975002093977638) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138699) (lf 1105972) (lf 1071984267011932264) (lf 1138699)) (node (lf 97318390292645) (lf 1008900881645305900) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229187940496) (lf 1130496974085505032) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800679) (lf 792708305905909768) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 105565599039546) (lf 12416508055) (lf 12416508055)) (node (lf 6241869909) (lf 1130507970141470742) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 972854491232124940) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 900805695837372444) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559217) (lf 8486511190180933402696) (lf 12953559217) (lf 12953559217)) (node (lf 15369789605) (lf 1130507971483648042) (lf 15369789605) (lf 15369789605)) (node (lf 3506497) (lf 738675005982015514) (lf 3506497) (lf 3506497))) (node (node (lf 12013887651) (lf 14227767336) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1026943867054456922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 1103500669518282826) (lf 7315742797) (lf 7315742797)) (node (lf 3424633) (lf 7969930279830390702118) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 9060024331) (lf 101166881488944) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 136347495776296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027432077) (lf 126458870415456) (lf 14027432077) (lf 14027432077)) (node (lf 16040706222) (lf 1103509466953613406) (lf 16040706222) (lf 16040706222))) (node (node (lf 7526974222789667537028) (lf 1026926277485690944) (lf 8191327260602071187536) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1116998268757737524) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 1130485979237498892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040507) (lf 8191327221019652587528) (lf 1040507) (lf 1040507))) (node (node (lf 117108525670547) (lf 868359) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957843482) (lf 1035930175990972474) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451407) (lf 1103473179177041956) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 999900282278887444) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 15369674953) (lf 1008918473160212556) (lf 15369674953) (lf 15369674953)) (node (lf 131407277777063) (lf 1103500667773452336) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 7969759141945038684196) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 102263909990440) (lf 8560262124484747264048) (lf 1409392645)) (node (lf 57727649128457) (lf 105564659515436) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448523) (lf 1117019159881777254) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 675614715594063880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302667) (lf 112156226453515) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 1008922871206674484) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120967257) (lf 1103500665357533196) (lf 8120967257) (lf 8120967257)) (node (lf 2105533) (lf 7010456379322219577356) (lf 2105533) (lf 2105533))) (node (node (lf 1220745) (lf 85769020833820) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1103496268921569316) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309863) (lf 738672806958759958) (lf 3309863) (lf 3309863))) (node (node (lf 1843359) (lf 94566456066088) (lf 1843359) (lf 1843359)) (node (lf 48933703852103) (lf 13691076684) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 134704671424600) (lf 66527500738633) (lf 66527500738633)) (node (lf 3318163) (lf 936838887815823396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1035922481624170540) (lf 999910180299456586) (lf 581639)) (node (lf 837765199746654346) (lf 8486457131592242069548) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912858317001) (lf 138004682154094) (lf 114912858317001) (lf 114912858317001)) (node (lf 9224480056518695862450) (lf 6494001586253917896712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 126450683035659) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 123153758814260) (lf 3959857203) (lf 3959857203)) (node (lf 52233044189211) (lf 1130514567077117972) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018049) (lf 828759097855049740) (lf 17249018049) (lf 17249018049))) (node (node (lf 85231410240267290920763402) (lf 837755298638151708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 918844282260521032) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 1044936278686892054) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 1035937872303685672) (lf 2886000675) (lf 2886000675)) (node (lf 128107668971721) (lf 1026937270387376212) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030211084331) (lf 138002265882694) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391851) (lf 936849888703545382) (lf 3391851) (lf 3391851)))) (node (node (node (lf 614411) (lf 9060728884) (lf 972888576092618822) (lf 614411)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 745555) (lf 138001058430984) (lf 745555) (lf 745555)) (node (lf 2040055) (lf 909828288926007304) (lf 2040055) (lf 2040055))) (node (node (lf 3422773267) (lf 123153758814219) (lf 3422773267) (lf 3422773267)) (node (lf 855785096216887446) (lf 918836584605384762) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510321741) (lf 1130525562327777302) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 8781559983183671934988) (lf 3211529) (lf 3211529))) (node (node (lf 1279072873654419468) (lf 8412634117704157593628) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9445602264933595545776) (lf 1008916276150272072) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229092) (lf 1130517867088445482) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211591) (lf 101165405093914) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275619) (lf 126450683035688) (lf 55528894275619) (lf 55528894275619)) (node (lf 112163810721930) (lf 123153758814298) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315497005) (lf 1103509465611436106) (lf 7315497005) (lf 7315497005)) (node (lf 3539321) (lf 8560289140584953397286) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 7969786166841337839658) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1026943867054456872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 15435874394) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 1103503968455868496) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155085) (lf 102260621656075) (lf 1044949469739221062) (lf 1155085)) (node (lf 8707655931444491223180) (lf 11543593004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 116562394103954) (lf 1103492968507588616) (lf 116562394103954) (lf 116562394103954)) (node (lf 1693419988264583256) (lf 1071957875511640072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 9150503897146556252218) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101305045) (lf 1130496975293464602) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 8191029990041315360788) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 918820094346887196) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 13422641224) (lf 1728707) (lf 1728707)) (node (lf 57731273252903) (lf 1130534359763107882) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 8191327230915257237530) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 900805696709787676) (lf 1044936280431722544) (lf 1597575)) (node (lf 15503581351) (lf 900814488306352172) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 15033417824) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 5534653800828964536328) (lf 958547) (lf 958547))) (node (node (lf 385041) (lf 918844284475113544) (lf 8781695136252470034526) (lf 385041)) (node (lf 11879702695) (lf 13422362676) (lf 11879702695) (lf 11879702695)) (node (lf 5570617367) (lf 1130496974353940492) (lf 5570617367) (lf 5570617367)) (node (lf 1007725) (lf 5534689831825006821388) (lf 1007725) (lf 1007725))) (node (node (lf 1252017190627065862) (lf 9329164394) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9224227824150620029098) (lf 12483280954) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160269275294) (lf 792723702625468452) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326231) (lf 1044916484390305812) (lf 3326231) (lf 3326231))) (node (node (lf 1826975) (lf 10469851164) (lf 1826975) (lf 1826975)) (node (lf 15369674885) (lf 1117004865827717196) (lf 15369674885) (lf 15369674885)) (node (lf 9076870068535266394278) (lf 1130531061630828592) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539285) (lf 7453277329477995986980) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122437) (lf 125353654517800) (lf 972881985465417790) (lf 1122437)) (node (lf 58827831861283) (lf 900814491930394668) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 137998105485324) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 6051225685288554807304) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 1117004867103031372) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1117009263874179124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 1130488178797658132) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941693) (lf 828752500785184780) (lf 1941693) (lf 1941693))) (node (node (lf 1515657) (lf 7822194192156302082076) (lf 1515657) (lf 1515657)) (node (lf 69823216705567) (lf 125357211287616) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321425) (lf 1103509463061299236) (lf 15101321425) (lf 15101321425)) (node (lf 3260715) (lf 7969741119849947774998) (lf 3260715) (lf 3260715))) (node (node (lf 12953297041) (lf 426024) (lf 12953297041) (lf 12953297041)) (node (lf 57729259986953) (lf 1008922871206723668) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 138004682702958) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 8781695104366632828964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 94567329153068) (lf 1044949475108126800) (lf 40134926016521)) (node (lf 26941055131661) (lf 1008900880974168108) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1103464381204840456) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 8560036922513145774088) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 136348502523994) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 15435874356) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 1130493676490096662) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 864776896402423836) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575613) (lf 9150539933640156676168) (lf 12953575613) (lf 12953575613)) (node (lf 13134604257418583777378) (lf 1103509463195516966) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3506491) (lf 7969930271034297679894) (lf 3506491) (lf 3506491))) (node (node (lf 11208532131) (lf 112157300195368) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 1035944470984310868) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 138003608223814) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359091) (lf 909818389160575014) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 999900283755282474) (lf 286739)) (node (lf 125355869642914) (lf 1117015860944044072) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027432139) (lf 8456585306) (lf 14027432139) (lf 14027432139)) (node (lf 69826438291535) (lf 1130534362313244752) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000834017446539126980612) (lf 102263910383674) (lf 1044957166320730182) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 11543756844) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1130522262853320712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956185273) (lf 1044909887320539144) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 15435874315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 1008908577555562554) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 1130507970409906202) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 7674584206371291693076) (lf 3211535) (lf 3211535))) (node (node (lf 14832345229) (lf 954848890023739420) (lf 14832345229) (lf 14832345229)) (node (lf 15369576643) (lf 954875277229064268) (lf 15369576643) (lf 15369576643)) (node (lf 65428391780423) (lf 1130507971886301232) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293515) (lf 747687702794911780) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 1116978478555529244) (lf 936845484885590064) (lf 1335443)) (node (lf 57727112241189) (lf 11543150636) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 1117018059967381604) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 5534689829625983565832) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 1008916276754251848) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 112156226453556) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856315781142) (lf 138001058463756) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2105595) (lf 6272568601973985820684) (lf 2105595) (lf 2105595))) (node (node (lf 14563860629) (lf 1106046) (lf 14563860629) (lf 14563860629)) (node (lf 9224227823600260169882) (lf 7822338327135587500096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14966964382) (lf 138001058660388) (lf 14966964382) (lf 14966964382)) (node (lf 3440925) (lf 8191327227616722354196) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 900814488306286632) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696379524) (lf 123158993305676) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1908841) (lf 12348989510) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 909828290805055524) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 327691) (lf 114361557975110) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 8412634126500250615852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 137999850315814) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 6493992579054663139336) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 14228185172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 737332) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368585) (lf 1130496974890811412) (lf 14564368585) (lf 14564368585)) (node (lf 69826975096895) (lf 747674508655378444) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 972878684649324680) (lf 918820090991247388) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732696719070832476190) (lf 105561572851776) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9445746397716005191888) (lf 1103478676869480486) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178801) (lf 792716002487304214) (lf 3178801) (lf 3178801))) (node (node (lf 1843345) (lf 1035930175722176552) (lf 1843345) (lf 1843345)) (node (lf 57730333745161) (lf 1117009263874228308) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425608) (lf 1130517868430622782) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424613) (lf 828759099599880230) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205152083120300038) (lf 125353654517812) (lf 1071975470918910040) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 1116987273641672748) (lf 59926403915789) (lf 59926403915789)) (node (lf 941365585509941392) (lf 1130493675550572552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 8191120055436793167880) (lf 8523817079) (lf 8523817079))) (node (node (lf 1712273) (lf 9329164378) (lf 1712273) (lf 1712273)) (node (lf 12416606375) (lf 16643981364) (lf 12416606375) (lf 12416606375)) (node (lf 104576584825607806998102042) (lf 1130500273559961622) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3285391) (lf 7453340366678639755276) (lf 3285391) (lf 3285391))) (node (node (lf 837755303000948874) (lf 8265042150715703230492) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 141300197744817) (lf 13422510152) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604257418583777316) (lf 1103478677137915946) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3375425) (lf 8560289131788860375062) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 116554273030184) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 136353669906516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288167125515646877738) (lf 138004682096710) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3252619) (lf 1044926379994955814) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 7969903260431649685546) (lf 1106053)) (node (lf 125355869642884) (lf 15435874344) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980237) (lf 125359358771296) (lf 13758980237) (lf 13758980237)) (node (lf 16040902862) (lf 1044953869060997208) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293049477) (lf 102263642112058) (lf 8191327257303536304202) (lf 95118293049477)) (node (lf 7449485359) (lf 1116994970222805044) (lf 7449485359) (lf 7449485359)) (node (lf 14295916693) (lf 1130531058946473992) (lf 14295916693) (lf 14295916693)) (node (lf 9445854497302812229816) (lf 7969930263337716285448) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182981046450943836164) (lf 126452897923174) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 102263037837370) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1130522264061280282) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 8191120062033862934548) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1008892084881145884) (lf 4228112411) (lf 4228112411)) (node (lf 14295867593) (lf 116561923440716) (lf 14295867593) (lf 14295867593)) (node (lf 108203214782563847118798918) (lf 1130514568956166192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 6494019616045590200356) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 94560953106443) (lf 7969930285327948841008) (lf 872488965)) (node (lf 26940786647049) (lf 102266124582956) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 15435907174) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7969660047360073564168) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 13422911560) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1117004865827602484) (lf 16040583343) (lf 16040583343)) (node (lf 5973385289) (lf 1103492968776024076) (lf 5973385289) (lf 5973385289)) (node (lf 2105589) (lf 8559964867118130970636) (lf 2105589) (lf 2105589))) (node (node (lf 12416376969) (lf 954848888546983964) (lf 12416376969) (lf 12416376969)) (node (lf 12953559213) (lf 9150503900445091135552) (lf 12953559213) (lf 12953559213)) (node (lf 53332555800657) (lf 137999715713060) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162407) (lf 8559982887014198624278) (lf 3162407) (lf 3162407))) (node (node (lf 12953313437) (lf 94565113888808) (lf 12953313437) (lf 12953313437)) (node (lf 6912794691) (lf 125358016593996) (lf 6912794691) (lf 6912794691)) (node (lf 66527500755017) (lf 138002266783818) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490139) (lf 1044936279626416164) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 9329164328) (lf 130854232637510) (lf 73735)) (node (lf 102816082649251) (lf 918828890439909420) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396576851988690042896) (lf 138002266234954) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 7969732104954111623176) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 116556688949259) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 123152416636980) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711950553) (lf 138001058529300) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902398014) (lf 7969759128750899150860) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50029859659795) (lf 10469408796) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819325087) (lf 7822338331533634011208) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 134701315047462) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 936849887629803542) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 102263037575208) (lf 1335331) (lf 1335331)) (node (lf 15638143177) (lf 123159530176596) (lf 15638143177) (lf 15638143177)) (node (lf 136355080093896) (lf 1130531062570352702) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457383) (lf 855785095410728998) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106507) (lf 425995) (lf 972881979022819390) (lf 106507)) (node (lf 103915728511147) (lf 123156845821996) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 1103478674856214536) (lf 1728595) (lf 1728595)) (node (lf 1040503) (lf 7969786148149640167432) (lf 1040503) (lf 1040503))) (node (node (lf 1812111379) (lf 15033171979) (lf 1812111379) (lf 1812111379)) (node (lf 12819259559) (lf 9150449853951027707962) (lf 12819259559) (lf 12819259559)) (node (lf 6241869901) (lf 137998776188950) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 999876089399001100) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069837) (lf 7822338307344378200092) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526449) (lf 1008916274808094792) (lf 12953526449) (lf 12953526449)) (node (lf 15906709733) (lf 134701583482922) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 828753601236353050) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 1117009263874179112) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 123152416637018) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 1130522267282505802) (lf 7315742765) (lf 7315742765)) (node (lf 3449251) (lf 8560226090190170095654) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 123154362793995) (lf 909828291610361904) (lf 1597573)) (node (lf 10847144907794660253702) (lf 8456585256) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 130306155323533) (lf 15033253984) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 1130531064717836382) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046280383705464964) (lf 1035933476740448320) (lf 8560262142076933308496) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 918844280247222324) (lf 4228243495) (lf 4228243495)) (node (lf 6376071239) (lf 1130488178260787212) (lf 6376071239) (lf 6376071239)) (node (lf 1007723) (lf 8560262102494514708488) (lf 1007723) (lf 1007723))) (node (node (lf 14295474325) (lf 1106026) (lf 14295474325) (lf 14295474325)) (node (lf 11585104749883086422042) (lf 126456320278586) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451359) (lf 1130494776941264932) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211543) (lf 1044936278552674324) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 15369576581) (lf 1026932871938129996) (lf 15369576581) (lf 15369576581)) (node (lf 135805324288167) (lf 1130522265537675312) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 8560054952304818077732) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 105562444922920) (lf 8781623053369664536624) (lf 2483134469)) (node (lf 10920940892388331913224) (lf 7822320301741961707564) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966989007) (lf 16643981418) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 7453160220494521352200) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 112159514902604) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 1026937269984591924) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120901705) (lf 1130525561656688652) (lf 8120901705) (lf 8120901705)) (node (lf 2007277) (lf 7453178237092054122508) (lf 2007277) (lf 2007277))) (node (node (lf 1515669) (lf 10469310492) (lf 1515669) (lf 1515669)) (node (lf 35738356244527) (lf 12885639232) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 1130517866685792292) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457321) (lf 7969732112650693017622) (lf 3457321) (lf 3457321))) (node (node (lf 15101075615) (lf 109955995041832) (lf 15101075615) (lf 15101075615)) (node (lf 57729796874311) (lf 1117004865827848268) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 138003206307928) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375457) (lf 972867685371658276) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122439) (lf 94567328989228) (lf 1044946176573243466) (lf 1122439)) (node (lf 837764100167843978) (lf 954857686116761644) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573325) (lf 1103458883646619656) (lf 123709085573325) (lf 123709085573325)) (node (lf 991349) (lf 828753600028393480) (lf 991349) (lf 991349))) (node (node (lf 9731940489) (lf 9060565082) (lf 9731940489) (lf 9731940489)) (node (lf 1532083) (lf 125351439925300) (lf 1532083) (lf 1532083)) (node (lf 51133398212635) (lf 1130517865612050452) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248821441) (lf 792710504929165324) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590831888008332066826) (lf 8264979100320919928860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 21475369022) (lf 112163608428616) (lf 21475369022) (lf 21475369022)) (node (lf 15504007363) (lf 1103496269055787046) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 936831191234428950) (lf 3506485) (lf 3506485))) (node (node (lf 3422871587) (lf 13422362664) (lf 3422871587) (lf 3422871587)) (node (lf 128107132035209) (lf 125358553464916) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564976683) (lf 134704133701702) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 972878685722574886) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155211) (lf 9329164340) (lf 1044946171204288582) (lf 1155211)) (node (lf 103915728511117) (lf 9150611975841031946284) (lf 103915728511117) (lf 103915728511117)) (node (lf 680003) (lf 1103486371437723656) (lf 680003) (lf 680003)) (node (lf 2023655) (lf 936849886690279432) (lf 2023655) (lf 2023655))) (node (node (lf 5570256915) (lf 1035953267949748324) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974287270054) (lf 8265060181606887161914) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510321693) (lf 1130531059885998102) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 8191327223218675843084) (lf 3227913) (lf 3227913))) (node (node (lf 10537361557) (lf 8486421093999130017820) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 8486529204579442917448) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1130522265135022122) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 936849887898239002) (lf 3227975) (lf 3227975))) (node (node (lf 29140078370853) (lf 7114276904) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263322349706) (lf 125351439925338) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676941) (lf 1071967769841221706) (lf 15906676941) (lf 15906676941)) (node (lf 3187075) (lf 8781650069469870669862) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 8560081977201117233194) (lf 548869)) (node (lf 125905692565667) (lf 1035951066443415592) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928820162573) (lf 126452293746778) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030076833871) (lf 1130525566220091472) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 42334217805837) (lf 102263910252602) (lf 1071971067906097222) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1116987273641803820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 1130514566271811592) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 936823494653034504) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 14161207443) (lf 14161207443)) (node (lf 1581241) (lf 918836587021303866) (lf 1581241) (lf 1581241)) (node (lf 15101305037) (lf 1130500273828397082) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 8559964871516177481748) (lf 3244301) (lf 3244301))) (node (node (lf 10537312397) (lf 954848888949997596) (lf 10537312397) (lf 10537312397)) (node (lf 1859779) (lf 109959619362888) (lf 1859779) (lf 1859779)) (node (lf 61029808365639) (lf 134702523875376) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195211) (lf 8560262112390119358490) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 85767946993675) (lf 1071957878195994672) (lf 1204363)) (node (lf 1035923583015338118) (lf 918828887084269612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1117015861346893920) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 828739306377019400) (lf 1007735) (lf 1007735))) (node (node (lf 253963) (lf 954873081225707592) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 1117002666804314164) (lf 12819243183) (lf 12819243183)) (node (lf 7986733127) (lf 1103478675124649996) (lf 7986733127) (lf 7986733127)) (node (lf 1007709) (lf 828743704692031500) (lf 1007709) (lf 1007709))) (node (node (lf 1237139) (lf 16644104312) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029082) (lf 8265042170506912530496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034212510) (lf 1130500274499485732) (lf 15034212510) (lf 15034212510)) (node (lf 3195163) (lf 7969930269934786052116) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964864194) (lf 112158642487372) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 1108013067185963174) (lf 1103512762401538096) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359063) (lf 7969786163542802956324) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 126450682626059) (lf 999903583229689918) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 7822338316140471222316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978771065200842) (lf 137999045009434) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056439) (lf 828747002958528520) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 116554273030155) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 123151745499188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930389) (lf 1103472078591655956) (lf 136904298930389) (lf 136904298930389)) (node (lf 1810621) (lf 7969732107153134878732) (lf 1810621) (lf 1810621))) (node (node (lf 1777801) (lf 774704903854850076) (lf 1777801) (lf 1777801)) (node (lf 11732417495893935505438) (lf 126456722931776) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305041) (lf 1103512761596231716) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 8191102048734865047574) (lf 3309867) (lf 3309867))) (node (node (lf 15100780689) (lf 136347495333928) (lf 15100780689) (lf 15100780689)) (node (lf 57730333810761) (lf 1035944469373599828) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608659657) (lf 134702925660222) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539297) (lf 828755801064947750) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740061023700435124228) (lf 105562444922932) (lf 1071971072872398928) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 1035922479141044268) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 1130485978969063432) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 8781397851398063046664) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 136348770959450) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703204) (lf 868404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357961242) (lf 1130494776001740822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 972878683977744396) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 105563585773596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 954873080621727816) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280612) (lf 1130531060959739942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 8560226081394077073430) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 13690830888) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 14227947604) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 134705744511046) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391859) (lf 936839987327451174) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 1044936280029069354) (lf 548883)) (node (lf 1026915284114751620) (lf 15301640232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 16643981402) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 999917872384557144) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000834017453136398098442) (lf 12482723851) (lf 1071978764487606342) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 1116987274044571692) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879316) (lf 1103503963624030216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136904835801273) (lf 1071931485487415304) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 15436177510) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 1035930175722438714) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832738461) (lf 137999044624410) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 828753600833699860) (lf 3244303) (lf 3244303))) (node (node (lf 8117414155484147122316) (lf 116558702215196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295867587) (lf 8265096220299510841420) (lf 14295867587) (lf 14295867587)) (node (lf 65428391780391) (lf 134701986136112) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457357) (lf 7969741127546529169444) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 972874282441424944) (lf 1597587)) (node (lf 26940786663433) (lf 1116987273641361452) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 125352782151780) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 828743704423596040) (lf 1007715) (lf 1007715))) (node (node (lf 81605370723245044590002182) (lf 1035937874518523976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1008918473160097844) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856315682838) (lf 1130507969470382092) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 2056429) (lf 828744804203675660) (lf 2056429) (lf 2056429))) (node (node (lf 1237129) (lf 1032203) (lf 1237129) (lf 1237129)) (node (lf 12953559227) (lf 918839883140268096) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 1103486373316771876) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 8560262109091584475156) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 94564040146984) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964814980) (lf 9150593979034708475980) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 66527500755045) (lf 16443179078) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 936849888569327652) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1220741) (lf 1138728) (lf 118759604551750) (lf 1220741)) (node (lf 96218878664867) (lf 918828889097732140) (lf 96218878664867) (lf 96218878664867)) (node (lf 53331750395921) (lf 138000118751274) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056419) (lf 828752500516749320) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 14228217940) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 136347495645236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 1103478675661520916) (lf 16711885013) (lf 16711885013)) (node (lf 69826438225983) (lf 828755799320117260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 954848888547082268) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 136352327729216) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 1130500274633703462) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 7969786155846221561878) (lf 3211569) (lf 3211569))) (node (node (lf 1843393) (lf 102261695397928) (lf 1843393) (lf 1843393)) (node (lf 14564335817) (lf 116556688998484) (lf 14564335817) (lf 14564335817)) (node (lf 136355080093924) (lf 1130522266477199422) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 792724798580326438) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490069641) (lf 126452897726516) (lf 1044957171689521246) (lf 13490069641)) (node (lf 11068532859376786292772) (lf 94566456442924) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229322190992) (lf 1103473177297993736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 8781415865796572561416) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1026943869403299936) (lf 14027202705) (lf 14027202705)) (node (lf 12819308711) (lf 1032244) (lf 12819308711) (lf 12819308711)) (node (lf 1810525) (lf 134702523662358) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 909804095509413900) (lf 3293443) (lf 3293443))) (node (node (lf 837756402512576650) (lf 900805694495195164) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17248559295) (lf 109959619231816) (lf 17248559295) (lf 17248559295)) (node (lf 15638241507) (lf 1130500274902138922) (lf 15638241507) (lf 15638241507)) (node (lf 3408193) (lf 8781695096670051434518) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 1008922871206674472) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 14228111444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 1103496271471706186) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 1071947978161831974) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 8560262121186212380714) (lf 1138821)) (node (lf 1368103) (lf 126452293746728) (lf 1368103) (lf 1368103)) (node (lf 14832771277) (lf 9150612004428334268512) (lf 14832771277) (lf 14832771277)) (node (lf 16040902830) (lf 1130531064315183192) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552966797) (lf 102263910547514) (lf 8560262138778398425162) (lf 112711552966797)) (node (lf 3154468903) (lf 105560230330420) (lf 3154468903) (lf 3154468903)) (node (lf 14832836821) (lf 1103512759717183496) (lf 14832836821) (lf 14832836821)) (node (lf 9187586568371679461560) (lf 8191291192222633558024) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537312403) (lf 126452293746699) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957909034) (lf 123157785346106) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523620447) (lf 1130525562596212762) (lf 8523620447) (lf 8523620447)) (node (lf 3195157) (lf 101165002440724) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 85769021243420) (lf 6375596059) (lf 6375596059)) (node (lf 15369609417) (lf 9150539935839179931724) (lf 15369609417) (lf 15369609417)) (node (lf 108203214755541699262988326) (lf 1103496269726875696) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293521) (lf 828755800930730020) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 8191291214212866113584) (lf 1409359877)) (node (lf 57727649128485) (lf 9150422824656682041388) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 136354877866086) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 5682272789415183171592) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 1117002667811340360) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 112158642372660) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 1130514566540247052) (lf 8120901717) (lf 8120901717)) (node (lf 2105581) (lf 6272586616372495335436) (lf 2105581) (lf 2105581))) (node (node (lf 14563860617) (lf 85767947091996) (lf 14563860617) (lf 14563860617)) (node (lf 12953559197) (lf 918839885556187200) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 1103492970386636836) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 6493992586751244533782) (lf 3227943) (lf 3227943))) (node (node (lf 15100797085) (lf 11543085096) (lf 15100797085) (lf 15100797085)) (node (lf 98531217785703672605851654) (lf 1026932873683042380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 134704134553680) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539291) (lf 1071957877390688292) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 900814492802809900) (lf 936859785516154954) (lf 188423)) (node (lf 6862972516324592599178) (lf 954857685043019820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502292496) (lf 138002668888144) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 8560027915313891016712) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 123154631229530) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 15033172020) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711885001) (lf 1130507970007253012) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544365527102) (lf 8191120057635816423436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738740763) (lf 1116978477548339228) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299262110) (lf 918844281186779208) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 137999849930790) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 972878684648833046) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 12885426216) (lf 2617548835) (lf 2617548835)) (node (lf 14564270217) (lf 9150593983432754987092) (lf 14564270217) (lf 14564270217)) (node (lf 136355080077512) (lf 1130534361105285182) (lf 136355080077512) (lf 136355080077512)) (node (lf 3228009) (lf 101166210400294) (lf 3228009) (lf 3228009)))) (node (node (node (lf 221195) (lf 1138740) (lf 1044939574134489150) (lf 221195)) (node (lf 97318390292621) (lf 1008900882987483180) (lf 97318390292621) (lf 97318390292621)) (node (lf 696403) (lf 1130500272620437512) (lf 696403) (lf 696403)) (node (lf 974951) (lf 8560081958509419560968) (lf 974951) (lf 974951))) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 1812127763) (lf 1812127763)) (node (lf 12013854871) (lf 900822186095870010) (lf 12013854871) (lf 12013854871)) (node (lf 6241869853) (lf 1130514567211335702) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 1044912086343794700) (lf 3383707) (lf 3383707))) (node (node (lf 1279072873654468628) (lf 918820091930968092) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 141300197695665) (lf 123158724870216) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 138000118366250) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 747682205236772890) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 116556688949288) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 15033172058) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 1103503968053215306) (lf 7315693645) (lf 7315693645)) (node (lf 3473785) (lf 8781587019075087368230) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138823) (lf 136348502523915) (lf 936849889374634032) (lf 1138823)) (node (lf 10847144907794593103878) (lf 16643981352) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738445) (lf 1117015860944126048) (lf 14832738445) (lf 14832738445)) (node (lf 131407076245678) (lf 1130534363252768862) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 12886007872) (lf 8560289163674697580624) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 109957203165236) (lf 7449468967) (lf 7449468967)) (node (lf 6376071191) (lf 1103472078054785036) (lf 6376071191) (lf 6376071191)) (node (lf 1007707) (lf 8560289124092278980616) (lf 1007707) (lf 1007707))) (node (node (lf 14295408773) (lf 868363) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 12483117114) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523603999) (lf 1103475378200330276) (lf 8523603999) (lf 8523603999)) (node (lf 3227927) (lf 936830091722801172) (lf 3227927) (lf 3227927))) (node (node (lf 1302683) (lf 125354795368476) (lf 1302683) (lf 1302683)) (node (lf 15369674957) (lf 1035940071327088716) (lf 15369674957) (lf 15369674957)) (node (lf 131407143526567) (lf 1103503966308384816) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 828759099465662500) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 112159246352424) (lf 8781695110963702595632) (lf 2483200005)) (node (lf 1400875) (lf 8265042159511796252716) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1032298) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 7674521149379438624776) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 1008918476045942860) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 1035944469373550644) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332425) (lf 1103509461450686476) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007261) (lf 8191048000041778364428) (lf 2007261) (lf 2007261))) (node (node (lf 1777813) (lf 1116978477548240924) (lf 1777813) (lf 1777813)) (node (lf 69823350956091) (lf 105561572720704) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401323098192) (lf 1103500666968145956) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162411) (lf 8191093041535610290198) (lf 3162411) (lf 3162411))) (node (node (lf 1286289) (lf 112155286732840) (lf 1286289) (lf 1286289)) (node (lf 44535120453641) (lf 112158642618444) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 138003608961118) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408225) (lf 999889283538534436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 11543085067) (lf 1071967774337515594) (lf 1237127)) (node (lf 837765199679471754) (lf 116559775957036) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085573321) (lf 1130480481410842632) (lf 123709085573321) (lf 123709085573321)) (node (lf 958565) (lf 7010510420318724866056) (lf 958565) (lf 958565))) (node (node (lf 1187981) (lf 9329000538) (lf 1187981) (lf 1187981)) (node (lf 1466531) (lf 15301640244) (lf 1466531) (lf 1466531)) (node (lf 52232909905947) (lf 1130534358286712852) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303889002688) (lf 7969786150348663422988) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85232590957989897477251082) (lf 837755299711893532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 918844283602698312) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1130517866820010022) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 972859988790263830) (lf 3522869) (lf 3522869))) (node (node (lf 6644097059) (lf 954875276826345512) (lf 6644097059) (lf 6644097059)) (node (lf 128107668906121) (lf 9150611997831264501844) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076801099) (lf 138002668585030) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 900822189384204346) (lf 1071967769371164742) (lf 1269899)) (node (lf 130304007577741) (lf 1026915281496997932) (lf 130304007577741) (lf 130304007577741)) (node (lf 679955) (lf 1130507969201946632) (lf 679955) (lf 679955)) (node (lf 2039929) (lf 972878683709308936) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 8486421110491804434490) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6241820749) (lf 1130534358420930582) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 10537361549) (lf 918820093004709916) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 125357748158536) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482311) (lf 1130525563669954602) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260743) (lf 999900282681540634) (lf 3260743) (lf 3260743))) (node (node (lf 55528357437477) (lf 737320) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 15301640282) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1103512764146368586) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 8781695105466144456742) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p34585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc158807d23320a0c351835701be070404c519f9a5a46766c4823518f52736351824113aa18144e6519b936a26ec30289b2a3331a8c0f6825ea3270d648825191815e462e38786ed8dd21cdc8b24113822645dc6d442458dda1c840924113848a044c35986af056e0a0c156915f1b89451e1488059015e1c3c3748737043109160d1918b022609ec6d491911932091411791471ad509168c591951a32464464c8055022609ec6d482791b0a0a3c8c986e30e361cd48b28d6b05f233fc1229197832604928c9d18b022609ec6d491911932035c02a82791b0a0a3c13086a30ca6191c37c874d00ce464c161803706b2337c1ab813d05620c028cac17f22e5464e02a812b00ce00dc66f5191828a37128c7c5c7042144161619105043146363fe8734a317044c8c4d1772309461e3ff8726a30b1acc35786a3050e0a2c04082ad2301460e145918183ce097a8bfc4410a5945f63fe8778a2f710a402d8197015e1c2c37187910a26114a8bcc7ff0e1945de0d186a3054e45d61b583568227044c6e251738d4645c603f816aa2df194c323805f00c20c02089c11322bd45a637186f900cd457e35181a3228b0da41ab414183524532089c8351b0a044c1538da904c635241328cc3056235ac0ed828d018e0bc467f8049041600b48a68d19032603dc8a2915f028232628afc059045e049410c91558e421f7c39c51459a3203dc0c9805919be051464c8037045e035c87ac12500ce1c5e38d87fd0df118fe3ff8716822743d46e283671b52044c31f820d1a9208a41778d6aa1eb068c3518357022618fc15882a71ad636a4114820d1a9120d635186e781021b9a36bc40f07f1091607880f722a9090e04190f4822726ec4d781130362146470f4113a28a26d435189ab106e457c6c28243048a18fc53d85f10aa620cc41a89af1376044c3298647067645a41ab82b1054e35ac1808da904321cdc374870f0dae02bc06b814519311b5e34c8a4307d21b5c2f3916d902645ae40287daa2d30da46e251618e7602bc3788712a2bb1a8c8ae515f8d461b9e156825a842b435470f4113822634640c99160841b083400d82148227064405380a30c7e29ec351807f02d605bc0be817102fe006401680f119be330c01d80890e0a1c1c37386e90e9e1c648af820f1a920804089515f832202ac05186a322be0d5c1ac836b058636a28b3c07f22b902a605580a922cb076c10c515f832202f4065915f22c714b470f5161a28a33fa8afc6a30336065c67f8d1922bb04140b7515b85864566057874d22a31ff43855149808e0262521c4351bd918fe52186ad0c8e18fc8a4830b0d25452652191490d1e37128a7c061056207941134a4394862a2c19d8699229212c42d68a8d0cda1b4c541d0b50d01290e5218a83148221845428a6b072e0e348a78a509507388c2e089b69487193c711864722a2290c4dc85b91506451c2d25157803a00c410550d7808a435a8aad14d1a31454e33986d30def203c37b880190021aaa8a8c397071a2a1c536886314a6453e1fd83e71c0145268a29148a29b1a8c8a5c07f02dd452670c8cff094237b285bc66d216d451e1778dc4a28b0bc46e2512781920d5a0f8d1270ec107be0f781f10cb5132e33284cb0b921a4237ac6f50ff1450e0a98176a28319b48955121a2421d8289fc7f10eaf20143ab513d8dc61e4422a513b8cee0ecc2555139819614aa896c6ab0a7644b440151378cf6199436d83090d2944d637b876ca26714e4898c66108ee1f043cf848ca25f14dc3ce912d900a1efa895c69b0da944a6407912790221d5287cc2e90eb31aac87c87588d0b1974342479f8fea1e7a3d6c7ad10221caa892c79b224720443d6512190221fba88fc79b0f4f20443d35119a232196a88ec72d22371fd43ac5119805a00bc2b05117866e1b2288ac2ad04ad444e1558258a22314dc239c7f30fea1f02234c469017211ca887c661096a11dc245510d803200bc1d4510b83d2079c8815109864e440c04081e7055a0962743ce871d2a0ef47444e87878e3a641e08e86a20f0b14882c7350ffa1d32195c6a306620caa881c6a306553a3619a86c8878f0f1c1dd8e8ca2031f7c39050ff817e031401950fd8cbe15b487dc6ab0f9a43e63fa880683d707a40f5865aa1ef020c64890f588820ff2879ca8b06622c8a878c445019943be28384229e0b3cb478284a11e4543b60d28524a1d719e434b50e9805e0482873c0b30182074a872c545087a11c2871c2d521c3031c0e950df8d462c8286ec05d01ce01c286dc05d07b201c286cc0eb06ea0b522a5c2a90c39151e2a585470d91149e21e8471016a14a21fac08307060fd2291c5270192148a86bc05d01d20f4c03850d5834a434e2a290d1887a14a21fac40d08760fd2321c6010ca2190c867c50f06721b22866c50f0d91432e27a869f07ce17cc27290c98d561eb4863c81110014316157825a8bd71a7c2f983e70bd5430e32e86830ace43063f887cb900a1f2a85fc69f09ea17ec13786ab0e921f8c40450bd8ca2190c30085070d9142ee34f84f507ce13aa85cc4f109cd119e22f8467019942de34186d3216b1fbc859c811101d42c60858168a15f12ec25b8bd4a15b12042418032a1571974342862d05cd42a62fa8a18a14f13c434f851308f61392593c4bb097a2c9a595cb4309722caa340c65d0d01) (ReplayFast.packedGroup 6 0xbbc8bb9242a3cf01f4070827b23cd49268bb8d06a48f48b43b8524583da0aac12f52439a0608bc68352418a5e148a377c74700261eec377523f99f61b3c67f523d8d0648ee35587f1100a200a39ec7e30e794546057915100d148e630d8cfe8deb1bd43d1523788e614e291ac66d0d0548ce0d19177028246540168019230a082a374c6e91a9d48c640987af900a1eba917c519159548b63fa87f2a45734348ae8cf2a45333c4913d15d1a151e76402879ca44b198c16d82e8a4471a8c5198a89067e28e2910c6530c8e0c1290fc3671a1544d61ad8761a26a1d823a1c24d0e861fb439b921da39a486e2be8614a43319d428b86d4a42f0b6c173521580fe1a8c12e825b005a031c8a6521383aa0972908c23f06ea46546908ca904ce349a8aec1a722b9061603f86a3030947ee03f86a3006a00dc6578cd7030b03fc0c2816ca293037c8a4518f856a26ae21f861a901f20444079140906734142f18d10814f0adc053885d0226193c323918e814f029c329864723f60c044198d51045e04bc63d4833906a068c3238653056a1a8c05391fb060245748d791ad06ae0d644dd89ab135e20cc30d8425088610fc222851d22b6036c7038df109c2344a28ec1570a3a345a8fdc2b5014e0be467891f91b7e12a46d951f9888a186a8fbc43f019946b614782911a9546ae6bf84a91aed466e1bf8012a28b10d46ab49b5846a34723a7c2b50c35029e15b80a70e9e1ba20f8c66303e1029e053874f856a1a8c8a282b50192186a306c4250c35029e0a280a683e30b6c0f840a78c1a064435180a714d226d4519822f046247dc0ab8c9518d2453401680190e8b15dc10740a78c1a029c0518113106a0bc48af80bd01961d148d58c73045e1d3a3a2c2170c9e191c2f18745045e466a3a2c19118ce321c0c983fd18d200bc8a6460d82260a4402c883505e22a348fc822f028a04f46338c7318c601e40ed80f3024a1c843ef87450c1a09248d691fa8e73049407b80f31989183602c87110e7202bc306821ea3f3044c10b864f0c8e466e2d5919a8e7f1ff439f4d219a4247e4652518f8b56463a907c059052a46428a3c081055a1a8c12f81d5228d48360ed8591043d087602c9165043a16446bb5207824a33a28ffc0d701a6317a8fdc0d723f6178c64351f7845208bc6364d2184d2099469046fd8fda1bf28e5c059045e47da374c2f110ba472c903811319ce1ba40c881931a06457c03f914d232a032c156802f230a328c6a583fd04ca356c2f18a84a3971a8c039807700f2340c6a581a923951ba642e8ce700ae044c9048295015e1c3c374871f23fe482e02b8124a41310dc6ab520781ae051463851ff81e203dc8ff5205895214b46b1520381b602ba0f8c2e703e20c62900c8110ec146b606b80d3235a1b5c62f51ff8282340a207c08307f232cc2078ddea3fb198c173913f0d0547ee41a80d7028a31ca3a7c8350352453407f8ccd22e605c414a9195194a00ec04487050e9e0b128fcc263194147de01b8066a3eb194c323915f060147ce6ad85911bb547c63ff8704a2b3456416251ef9a06164468750c78c761aac86387e4a3db1bdc36a51eb8cba1bdc8a051e981c6479e0248098a3cb02bc38786e90e6e08728f1c7ff0e8147866ad8c87239a035c88351df8e161ff438146e3806a1bc4035821b0df200443718779076d1b5e21d86d6a36310cc21b8dda8de71e0c05786f30e291bc639a873b0dc61bc437c87812361477638780aea3b746b414a86a3235e34146bb8c73086e301458e815723b302bc385870f0dc61ba437c877d236346c403551d78fda1df28eac27904b5474e03c82950d46474c2168c35180a2c7412082c50e9a1b8c3858735015e47340ab8d02a3a7357c6ef91cd086e1cec3788781076e0dfc8bf8df0a3a3075412f51cf85e236fa8e6c1db04351b5e03e86d6a397453415691c9805a097a8e3c0590d4608648b281d51ade4716156825ea38710dc6c851bf8bc60dfc27083f2a2bb01fc8ae518f95022a143028a8c90bb463c8c2883505de21746b84cad81ee46a242ed1bf0226463c177918505621a8c0d1835705f2217465651b980ce000c092485d99e201848e1819300ae034c1328359053601e442e91c5019a10948dc51c5817207442948dbf151a29ac28a8a7490bb020c42e85e31b69470e68591c1838245ca3a7c7ff0e9d46fe1778d88a377020c8dbc43b0199463e17781a3231d46a612280aea33f1fb438f51998e3e1fb43874245848a1c428c7c2b101be467c0f2804900fa466403081130d460d5c066835905f246548d48261235e089c8db8d890c9e191c2d18295084a0794030918f19e2015c8dd80d7237146ee02b8425190646ec21e91bd895232428ddc295235a46e60578713058e1d4e3788752a36f33c40c98d0aa36b46cc68b819b19c146ce0c9819719f546c600383b6a31f463c03851af80ee01e468251ad81b6035c64451a983ca0124105519f856201f48cc806102261acc35786a30506068c1ab835905de0be406f80cd232a467c8d48d7119e23624685829b032601dc212807d00ae456c06d80d71b7231ec020841b013946ae682819319d146a66c491a91a59452603e8187229146a61318d70a3431ff438d519f85de4684020919ea34f080451651a580ce02bc8a8d1510df1468e1778d708e531f7c39451a18d66)) (q (ReplayFast.packedGroup 6 0x6b60d6834b034649e4943c4a919e546fe6b9829b1bad06b61a5928724fe067c6709245235e064402a8123035a4a8c6b98dd7053602bc38687ff0f0e4a4c8df8dcaa47f46bc35192bd162a058407b923ea57b0c4c95dcce9257312a46bf434b818e0d2c0d0833b0ca6191c86c82fea56f49fc06480bb24de4aaa95ac3ff07f14ace1df8068a4d30ffc2294347848e49a41a352b18036089a957c6a3162a1384956c4a919ed4aae6709245033e4a9e0a088331a310fce2f183f2a4e30a64938528f881a0fe2943d27f086e10d40d28e1ea5030ff46bc5279834a068c6e85261a48211626d2c2ef1b7d1d8e37e879486970d2c3b18d8d035a06c46768da1095236423b1c34b0192031c6d291c30ec536961a58da51b2143d60f181e10bf6431a1f5c2990626003c008816107d609326d2c19f19c249148d7834b1ade0a640c88055015e1c3c3f6877d019202ec87a8da5078a49e41db837d06fe498293cc0c9018e15f42c09278a1eb1c443ef87690e1e1fb438f819f0696341c670819100aa43d46d492811b4206bc8ce8ceca50349146b7829924714766367834c86970324063861b0695290e11d83c50e3701548ec434b99c22174953871b19c2491442e929b14864aac0d28ce110ba491494d871b1486067c8d7819100aa02bc38887df0ed20d2c3679287250235fa1a5c19f19c249148d7885d2536064402a80af0e221f7c3b4871b06954a1601c823500cd290e0cf8ce1248a46bc0c8805524c6069470f8a43015e1c443ef8769068d1c6e670924510ba4a6c0cf91af0322032405d8055254e1c6c68c92630342069467f8e1f01ee290c057870d0ffe1c9c94781608e3701540cf8ce110ba491494d92a7019202ec38d92ad0bc64aac94292af24de3442942c6cf034a032405d9284a55710e495552af8626067c6709245235e064402a90df815e1c443ef876906991c6e8d7871b21be4ab60d081a5255346ac67450df83220c4c86f86cf25521d043ff870d015e4aae21b81a51bc94aa6351824b057e273a953c1a51ba2068467992a5895237228d8d1b11bda10bc70052a39ba206bc67952a18e1602ba94fc6d71b954a761798daaa53749d41498d72a53346bc68281db22c14a5e21a8d0ea52b10d46e45291a5220a7c1508d52a52335ac14e8dd6a51f13849378e00a50b49bc6fc52679ae635e436784e1180d48e63678313069946062f18b1099c306849489285033e064406380bb00aa1a8c6708ce719f601dc9479181247233a412f81e719ca08ac93f8cff053e4a548b080d701a2499c67652958b2233d28b0d161043548e694280c9018e48e4942929119f6067c67080c7252633dc27085e3181a1b3c8fa8cf2a527032405d926ea523194c32381b1035e0c12947c0c701761a8c0ea81db04be33a2946c5e31ae51f9e40287e70c754a2e19d8304a513076c1898261048d4a1e0d28d16a50b048c06386530c8e47d4182528380aa08ac01c8066a5030c4c1a3527f8192031c30d47518dfa1d4293ec57d0c3d49ee6c292351a9149e630f8da8a4ef10541fc527585320a3c6c652738bc637e20c2c035006e328c0c28ccaa4e30a846c2526f87060ff2936c57d044d46e61ac82d4a1eb0324063859b0c3d1c8e02a87230f761cec10c800d000a43d2391c0550dfe1c8c8dc526b8872290a934c35904c20b3a933d25b1935460621a8cf4a2f3004c05791790dc91d1e3dd87469a4f1a8c6938d6f01024602931d2631a3148d60f39234a4cb032c238526386263612930c3fd1b29497e0f38286a4bb0a8c6a547838ed61e0a92dc07d0d4609dc12d52598552186a8efd1df015d495e0f3820aa4ab1c3405752539ade0c4c6c65245810244d291ac6a3010209cc12e522f80aa0344044806924471bf4383519d81ee04928c4c4f108f6144c2734cc581d633128a6c6a3035234b61538356998b4574329864722ee493418247638c3636a20f8c0c71989050638d814122ba01fc35986530c8e1abc0cf91952312453417f416b8cba48d20a0c71b22ba07c40a0921500fe286432986470d46067c0b591951a5a07040df919d060a34c49118d210ec6349a8ced17705de349c1178d1c82831c6c8ce820b22ba194c323802d03ca05041825211857e0d828cec07f0d4600640cf816ea29b0c1489a828701d61fce1ba924c8ec70a9416741f18e3601fc50c81f903e2067c8a69195005a1d8c57581fd15111b5619f835a83e3286411c86d50cba48d43f987f50ee208d40fc871b22ba01fc031819f233a45348ca802d0ec648540f881fd06c22a5c90883751add07c638d807f03f2067c8ca914d005a1d8c3518063143245748ce8699145628cc0f8830714711b5650c823503f21c6c8ae807f00c61a64351819f229a4654016919d0daa07f43b18a8914662a1c0f8830914711d8e35986af0d460a2c14482a304bd1b5634c86a315d62ba4548922f06122a5c1b0833f0ede1dd440287770ec6206418c862d0da94676329864705fe45dc8ce41f1867e07c289ac6a3248907c616d81f1063208d489a52519026492e4028762998b02d416a471b8e36331409e8d0aa48703ac16a4d158f321dac384473981c209ec167471b9432043c6858307026205140a48ce118d2345402b80372486343491081990e721c6c3fe86f92496341c927c0eb249b0a9416a524b81ae01a41e18d0ea487) (q (ReplayFast.packedGroup 6 0x35e428d8dcb05620a9c308cd5b1b2a163e117920e8b1349ac03b81971be2036402a828d015e1c4c3dd87e1017a380462a86990d460ab489a82a31b96356c6ca86cf045e1844592861322b20c442c785890bea431a1f4c4e11be203640aa8e0124d6065c03b805502b235e414d80af0e1e1c443f687df0e3e1cdc3b4923907d246446e552d58d9e2c9291cc29b014a1a8c6ad92391b961d0c1ab52398536065c91c415980aa1a8c0408158a2d30bbc6da474380aa45941178db506ce365228dc4e107d3380418986cf0d462c920acd13504be356c0f3829f1a7202bc115803922d21c2a0aad17b0a36056403b80551bf2055421f92d5051a0aa415982b5055e36846b18dd11afe035c0ed822f032a4b5c1f48742a5af10fc02a92c0a5ab26ac0aa52d381ae10bc52141558a3637e403b80551c0e0364213815501960a3415482b3056a0abc6d08d631ba235fc11781db032a4b020aac1550c35466e213805506fe466a947c05523370efc1db41558a3637e470380bf1bca0dfc1df928f1ba205546bf919b239f473c8d952b7a2ca3384378519b877e146c6fc837f084e015495b919aa5970d9c6df52b79bf2109c06c807700aa1df43bf87ed0fbe1c3c39080af052e358c8c8c2f9233a4ada0aac6a31c0e036403b8055226a097c6b181d503ce350c115803900d61be43fe86e1002605548c8528f8a3637941df837f017e109c06c807700aa06541a58d7f053202bc38787ed0efa466e1db8ce18afa185a1a5c0550d4644d412f8d6303ce0a741a58d428a3733848cd80cb017a13840cb815900ee4a3c28d4ca981ae0344654451b855e0acc154828d019601546bc8d951ab6035c117851aa503035c21a85851485146e0ed86a30c2a15f48b0851b164933868cd82b5051a032c05e84e1250237246e58dcd07f20ffc6705281a3360acc154828d019602f4270819700ee4a0493792ca835b06b405752d1845e4582965c0551be236546ad80d90856076c11792c1a4364582940d19b055e065c940519b8c36466c27084431bb64b0425492b6a57f45dc6ca519b9356466a951c6a30102097c01192bea3374b0c8cd8299259613840cb815900ee015495b8df101ee036421580af0e161c3438787fd0ffe1fb43c887270e821df40ad861b1be210ac06c80bf018a02e46ed83bf24da4a8c12352cb93564b2a95fc6b30d5e1a8c040825b04be03340f392bea59705648cd829925864b2c30d52cf88560364966c3bf0a261162965c07709c237c406c819700aa10ac057870f0fda1df438687ff0e821c9c38587fd0f221be402f80bf0172376c1df926d048e4a8c0ad92c9800601a2936c05503aa00440ed83b724da356a951c17104c24a8c0258098a54737c421586b10d5e1a8c2118cb7010e2c1c28a8452a33713840cb807723364af4940d2a31aed466e6f8842b081e376a0acc15702b24a0496482b523363742964d19b1ba2457c6df52c7804a0332940d17b25014aae13180a6a5034a042708dcb056a457c6da528189c21a8c18992ab0046007c01280c3018a097c94051919c0e01dc21392c71afe0a5c8c852c79c0e109c03b9147258b45dc6d0519b80ee1a8c1898d7f010244d415792bd04be358c6fc81d503ce0a746a18039233626ac703519b80aa036421380af0e1a1ffc372919b1bc94b0e221861aa583372c1788db4a557138418992ab1aee4af46ed52bf81c60a2a95ec6a3255f0204157825f0062110c1fe52ab862613840a9815700ee029402a843525461124076843f24fe35e487a808307f2034401a80cd07fe022c14691dea54710d4270807722f6103e02a86a31af237c40409135055e03642075293851a186a93fc43f23030abc30d517b8106110c9374ce180ee03641df917a881f097c1df8d5b03ce0a7469c834b815e08ac01c81ad8e1e1bf403540a5818e03240cf81ad01a203640528c9d1a261b5c30d92aa814b06b406c80d10192031c35181a3034a0294207927f0c3633841a58dd11bf2387c18991808697338493f81ad01a2036406480a5081e068c351929316222c5495186cf06954a8e93f86a325262c5406380c9035a036430d81a119fe383424f85171c32152458652938346029467083131b91338667080a5252549fe05280c9035a034406c840f1bb602940d284e11bc9479e2a48470814b06940d181a1035a03640688ce1248a1a8c93f80a52576326c1898b11162a4a7c2f186cf036a479c67d529f9c3e12a467f4c9ba50e3742052d27f034a06840d181ad01b2034406b8ce1248a43d464d92790626479c0da84e1014a36828f3c4a90e7332f436b8e068ddf330c36b8e0c836b38046fc86cf255d02966709245035a034406c81a521ea068c93c83130342326c07b927f014a067c8d780c706fe138470f8cbd0bc61bbc6a191e7036a1ce293ccdd11b9a32bc270929e99374adc64d86d719f143d66bf8ca51af6138436b8d788ddf015401c81d90dde09320d6c19f035a43d468751d9800e01a238ac715015d43d60d6819f19c249148d7819100aa068c0d28dc9254649e405787110fbe1da493f91d898b313dc18986990d46178c27084e307d62c84125824d07de316436590f4a56f33ec2708cf6a3b349146bb83131bda47646f252a3a5260a646e45293a48a35da8dfd271237d49e606480c70c3649ac6f241ad835a4ada1a5c5e31b95) (ReplayFast.packedGroup 6 0x49fc6f844df85260a746a7440f80aa1a8c6ab8d771b220204157825f045e075410d43e5814a0552161cd7924fe103a0aac4450a59023e0aa808f07ca37941618735069a37448e78e1f0c260a6c21b807700aa076c26f8591139e45821a6c73500ee0654189834c8e6b034406c8738869b387c14d87e91bca10dc02a80af0e161c3c3fe87ed0df21df439a834d1b4232f46a1c6a3164a181458f4cbd80aa02bc38787ed0efa1c343ff87410e360edc5218235002238746a1824703ca15dc0288261041d0d363f48e1f1bca10dc14d8055015e1c2c3fe86f90e1e1fb43be873500c21c443ef87690e1a1ffc3a08791014a0a941788e07197a4a3c2be822703aa0934302834c997b020c1be8c5987f60ffc22a47359c3e379421b80551ac616441f4d1d9076d0b0e0aa808f1c3e0f946f28437010601dc6bf91351ac60a7c2c883e9058637440ca873487d3023c6bf83e501ae0fa41518da08e6b020c89a8d630fd2379439a871b139f08bc6d047e99bca0efc1fa8e068e6b379404180a505460d2c17883bf1c0d0f960aa808f1c3e37e41f280d701a2368465e91771ba214746bf85e306261a8c58f46ef8b56164458d451d8546496a1f2c155011e387c6fc843307ca37441618d7f0bc61474309cda51ac514760aa808f1c3e0b0c6bf8077029e1a8c26f8da1045e2874907851d139d137e05286a3054e4b2c1ab42c3814a01543518081226a0ab441a8d6304be0d5c130829f03aa079c1ac8d430456086439a87fd0e9a0b0c96243e582aa023c70f843300ee01540ca82a1015e1c343ff87270e821e1c1f292451afe178c1898c59049a00340ad43e582aa023c70f843300ee065402a82a1015e1c343ff87411ac60f946bf85e30626076c12643e5811e358c0aa8e1f086601dc0ca8055054202bc1f28da1045e020415080af0e1e1fb439b86a322b2098412e81d504310f96040870d0ffe1b9438587fd0e06023c03b80550d460a8c92d825b04be32f413081d5006a056691c808907ca05460a88012811f055404784df0fd2056406880d90c2649e20acc08f02aa056426f87e9196e0a6c041926b032e01dc02a80af0e161ff438187911bae21746c68dc9259a373437792788c2309943084dd782aa49ac03b8197011e056426f87e9196e0a6c02a80af0e161ff43c880a5054a0bc487a92cd1bad35461df80831aa143d66e682ef1b711fa618987e89aa34a3c1be851324d20fea3f4c6a30a322c92377c2650876184695a923889bf05643f481590dde184406b80d101b249e48bb84de8c23023c0aa86ef196e0a6c0ac926b032e01dc02a80af0e1e1fb439b8611257e35441fa90f49aa349ac03b8197196e0a6c02a80af0e161ff43c892ce8dd31ba46a852bf996e355c2c78d908c230554935808f0dde32dc28c8077032e0a6c02a80af0c2246aa8dccdc906ae0d9c6d946118c22375a8d5c0a50d46437e6a990df06ad184638987bb0fc20a6c30842f181060bc287ac29b00aa48346af4dd7a2ee3722377c15502b2023c0cb80770d460c4c96a8dd701a203643774dd7853249ac02a80af0e221f7c3b4851906990bc621d80ef258e0ff2047c155011e0bc49228d730c2745dc42e42f182b2020c30982f102aa023c65b8159014a1a8c1f48dd725220a5414f83571a9e437e1b38d509baf020c351825f00620fec1ff83fd0876079c12d826124d6065c03b8055015e1c2c3fe87032472105486f4cb78226375a178c08f05e235ca3f4c0830c250bc68d58ce905e235c2047c1590106023c309c0cb24dd137e65486d71b31023e0ac815507d2023c9228d7707ea137c2708587a48a361436786a30b0e2c921a4d24524e246e41a44587a48a35ec1df926b00ee065c02a9271015e1c4c3dd87e10e161ff43c88d850d9e313c34c83110c26161c2c6863b0fd21f8c3ee8c3f08aa17cc2f643e98106029435180cf01ae034406c90f504be008c066843b1b32496c65c408f82aa0cec9488159010649ac0cb807700aa1a8c057870b0ffa1c0c1f486cf196e096c12f803103ce0ff41fd843b011e054c5925239806a0232047c3ff04c20154057870b0ffa1c0c04790df012e26a286fccb9194632cc65083bf0b2208ac38d4cb78d9e05549358077032e0cec9488055015e1c4c3dd87e11aee352c308c5910c250fa604180770d46361412d825f04c200c40f383fb1a920ffc20a8039011a330a0acc4e102aa49ac0cb80771c0205641f48d7921be372c15882a7196e184286fc4e107d235e40ac828d02aa3804935819700ee015418986cf24720a946ca80d721bd48e619d91918ca6191c2c4c3050a3704c417e43e982aa49ac03b819702b20a3402a84e10546365406b80bd226a38041568dcb0d9e47cc05787130f761f84309415987d205542708e0124d6065c03b80a500aa05646bc829b0a3616246e58cb7015e1c3c38887ed0fbe1c7c39b8769232248e265bc0d7257d16266bc86a306261b3c44b889501da033228dc15509c238040ac8d79053649ac0cb807700aa02e428d80af01ae365416a83751b69146e0aa84e11c0205646bc829b032e029402a86a30e1e1fb438f8737036a372c1ab87432322356a0dacddb062606d40988db489b702e416a415982aa1384700926b032e01dc0ac80d701a2365492d8cb687d305542708e0109b6137c935819700ee37c406c83e90b12)))) (q (q (ReplayFast.packedGroup 6 0x764047864f0c8e111465b81511b9216346c8885d1aae2c6e2d5822f0ddf285450c86051441163605280cb0d4607648dc815183b2023c2228cb7087a193c32381511b9a16346cc885d1abe16ac2c8822f1429163605280cb0d460764047843d02a237341ab83671b7105460ec808f088a32dc22084250a2201dc02a86990d460efc0a8829b0dde2c6c42e8dcb18a213742f18b1f187e055c057870b0e1e1ff43f687910efa11548cd84030b1a47b258dc08f088a10f437781d9196e054414d83bf0882109403b814f00aa193c32386a30b562c6c2f18d43015e055c58f4b1b814a01546ca8d5b23e608bc8e946ef83b2023c2208b1b0dde45a46e546efa1a607640478445196e054435186eea1a7109403b81d9011e111465b8151053601540ab80af1a871c2c3fe879121a52c6e0ec808f02a2110406580a50d46350c58d8dcb06ae0d9c6da4b1b811e1114323864f0b56076465b80cb014a1a8c2f18b1b0b22437a6a1c1d9011e111465b815105361094065807700aa055c057870f0fda1cdc90691aa82a3023c22281d902a2350c922885d1ae5350e0478445087a05441df81d9196e110421280cb017e053c32786470d4616ac57f825b04c231340ab8d431baf1a8c58e4c4d960e01dc02a8dd71b2a356c1179158960f0a5414f8d4e95ff01540318d6f1a9608bc2c891da82a307640a89245234635ca0a8c1d9011e111465b8441087a193c32385ab02a22c1c57f8c4d0a3a45dc6b94c4d83b245dc6574aff8d621abc042840508462bfa583c6a318992bfe3518b01160e181457f415183b2023c21280cb00ee0294351815702a649841f281510a3a35cc1ab83671ae105460ec808f088a32dc2208425194a0544651526183b2023c2228cb7088210946bc8d5b02a30a7c0a843e5806a101404587050ffe1e4c4e741d9811e076406c83e521aa377a62ac43d1bbd0f9604781d901a20364930807d01ae496c9208313019e029462a926924ee0f92934c061054a033262ac08f08823152930d0d519710f9692c90d51be238342f183e4a4b743546cc5241a1aa483e65c851d1af537d66c2851d198531560ec80d901a2035c04786a3087a47546f88d99197214746bd8c4986261bbe2f18b1e87cb193c32386a30dde357a0ecc08f014a45fc0ec41e3810649ba0ecc08f014a0764212852c83b30f9414c819500ee0154057870d0ffe1c9c3a0878703c631240ec8dda9893078c0478c45814a1b2c2964b21854a186a3edc0550afa45841178d908d9711146f641e3811e02940f1852c8b270f0c1df8df50a8237c20f1c3e5053201dc0ca8055015e1c343ff87270e821e1c2c981d918aa1f6c030870f0fda1df438587fd0f220c4c0478511019610f46f883bf24da09346a183b708aa0e0486541e18172032c16941d986260a640ca80770d321a8c27184dd07d6178c1f7824d111a092c59083ff0bf600340ec81e303c20984365815b02e2021c8638c451892012405047db8b26180c1f2829900ee065402a80af0e1a1ffc3c387410e4e0c4c32786470d4616ac3ed8c4da3e62c723edc6030c8e193c2d583130532065403b86990d46138c26e83eb0bc60fbc1268b1b049617ec0ed81e303c2163462690c68b27023c2c987db1c0247662228da58566186a3edc08f014a36948ec4593a4820f9414c8077032a0154057870f0fda1cdc38687ff0e820c4c04785110d321a8c9078d5b1b2a076c117824d048e47342fa85550bce164c3ed880510261b444ea5241811e490415291d923f238028ecc06107ca0a6403b819500aa02bc38787ed0efa1c343ff87410e161ff43c88313011e029435191d92336273c2be83ff07ce1014958888d049614b413080b9088a02746615241811e483c700844524b1483e1f2829900ee065402a80af0e1a1ffc3a0870b0ffa1e44189808f23b202944e783e7049a14b40ed84451ad54766052852d23ab10f42228e0c939f0efc920845287cb023c4e783e49c3b020c220926e939f02948bf43e5811e0f948d889cf05420654047807700aa02bc38587fd0f2238749228d7721eb491487a91cf814a14b287ac43d1af6434e1df92609c3b273c1508195011e32f40a88e1d011e065403b8d570542015405780a51b4a0204351825b04c21c2c3fe874d0542364411782c49c3b0a8403b819500aa02bc38787ed0e6e1c2c3fe86f91bae356c8f98d95045e086c00280669baf01dc02a80af014a05646a78ca11b4b032c2964ca181021c2c3fe86f900aa1a8c12f81e7250a34720acc08100aa02bc38787ed0efa02943518591233614b4065843d04be36640ea92d082a3020403b8055015e1a8c15192350a3a096c12f826103aa05446ed870d0ffe1b9438587fd0e0601dc02a8d35196600e40ac415180ee0154057870d0ffe1b9438587fd0e06328401c8d491ab6328c1bf81509a9301542c8822b22c1328638687ff0dca1c2c3fe870300ee015469c8ca106fe00d40a8c151011132f61508077032a0154057870f0fda1df46bc8d4b1aee02942c8919b21a635ea4e7c08f07ca46c46c28081226a35ac19d9291032a01dc02a80af0e161ff437c87351b5208bc6f68739814a1ce41e183bf1c3238343f4c43d0a8214a239cc081014a0154351806b006a00e42968cc31a92032c8ea47358e161ff437c8d85010244d46b5928324f5184e21784291af2) (ReplayFast.packedGroup 6 0x1dc02a8cf3237e02bc38687ff0f0e34e46b0cd73196e0fcc0f18dca9a730d1c09c82a5248a0184047814f014a1a8c07580cd110e23b4367926299e70d1c590cb2102710d1e8bb834699e301dc02a8d71053602bc38787ed0e3e467467843f386fe0fca3f9c6a3162a145c5864347868e372409c9245068e161e04786a31aee0c4c589434782720d1c0ca8193253a33ca1a3c139248a1fcc8df808f00ee015405785870e1a1ffc3c383471ba232dc2208dcb06fe46e21a3c139248a1fcc8df807700aa02bc38887df0ed21c343ff87410e4e161c05c82a5011e34d41898161001a0d1a69ad2451afe1c2c3fe879121e9161e3f981390b0e4a74943458780ee0154057870d0ffe1c9c38587fd0df211242888447077e023c93083e3089204e425185868fe704e4922808f00ee015434c86a3088a110c67287f31b92314c6bb8de51bb60c4c14c8b11162a02bc2ee85e50d9a1c343ff87270e821e1c0af816107d60ed61da83ec99cb06540cb8dd08fe701dc02a8ce5015e1fcc69a82991b5534d609c92450fe635c2672c44319c91fce05c87f30271339609c82a5197b33840ecc70f0fda1df438687ff0e4e466c94781511b9505d630d8cb6827345dc09c808f03b249640ba8dc8939f140c86348df81024a3446f4175996e354c327864702e907660ec81391b9a354c047864f0c8e10fc6e485ab0b1632da09cc08f014a04e4212852d139d32ce8d883f51bbd273e4e7926b1c3e10dc8f949cf884a496209cc13903b2473c047864f0c8e10f422291d518aa357c0bac5ab0b1504e60ec808f014a1a8c09c925902ea358c6af8d6b0d9e03bc58a88e911da0334189925c82eb065403b80550272496494880af2522023c32786470b5647cc0ba858b8b2230120bac70d0ffe1d043938195011e01dc34c86a31c3e316c39a831303b62c4458a815f02c2091c58786cd01ea03f407d82610bea162c8638cdf02ea4524661413983b204e49488d35011e193c32385ab139e358c6af8d6b07b71b3c603849d076616046b08b6f07b6359a4e7c19500ee0154057870f0fda1cdc06580bf011e1a8c4e78591161e301c18986cf1afe474410f49cf832a01dc02a80af0e1a1ffc3c387410e4e023c34c86a31c3e316c7068735087606d418983eb16222c540af816107da17742f286cd076b140c07e80fb218d04e6065819503b201dc02a8443087e37c47038d5f1bbe0dfc14e80af0e1e1fb43be8ce109520edc67c83c30272380a0ecc1d9076a10948e743b5876a354c0ec80a50a5a023c03b84450882372465b8dcb0b220dfc8cd91b90ef61c6e3ff8786876b0ed42128429085a49646f643b583b202941da852c8a37020415180cc87f3020c1fc43b5832a0764047807700aa11142209291015e1c2c38687fd0ffe1e443c383b51aae356c6b5837f2356273a1dac077032a0154057870d0ffe1e1c3a0870b0ffa1c0c22080cb017e023c35183b5077e1b2c6ed851b07e20fb42f1800719650ed603b819500aa02bc38687ff0f0e1d04393870b0ffa1be42228441011e1c6c6ed851b076a0fb238dc077032a0154057870d0ffe1c9c38587fd0df2023c9308077032a0154057870f0fda1df439a8cbd0b2248d438d919b045634e20ecc1d919ca3722936c42b1bc9339667281d9011e49648f95261862648fe9648160a3e7379470c8deca3b70154057870b0ffa1be4035800522c133960ec8ce51b91474e20090c6a3730fcc1f68d73080a14746574ce583b2023c02a8ce51a6938663678c109a6b023c3518de51aae37b43678b15062635dc91a8d350456280a672c195084a032c05f80770d46110c6ed8d57053a02bc385870d0ffa1ffc38187270e821e1c28d83ed000e0fac659cd770a3a096c65982610119146e14e80b9017e01dc1ff8405196614740258d77251202721dac19500ee015400383eb00d635dc11592351a690766047807700aa193c3238429077e076492c92910b560ed46e88d53196e065c67243b583b249649488429011e01dc0a780a500aa194c3238195015e1c343ff872701d60ed404183fd004a0334151851b247d0ed638787ed0efa1c343ff87870c8e193c2d58429011e01dc1da928f1c3247cc2c883ed23570fcc2028d4b0a3a328a70cc70f0fda1df4214808f0c8e193c2d583b5251e0efc3518e1f1ad61cd424e85850626386471183d515ed0ed61bf83b51bf238041a5c6cf180d07661df8429011e01dc02a864f0c8e07646e88d53032e0d2c65b92910b5633962c880af180e1c2c3fe87910a2e11621a5c0cb0852023c03b80550886372c1bf834b199733848cd434b8ef61df43ff87ed0f0e1c3c1f680af080a0a5c657851d1ae507661df842900ee01540ca81d9252202bc385870f0ffa1fb437c877d069604ac0348007006e4a3c66f859119950d2e03b819500aa02bc38687ff0e4e032c05f808f029e1a8c91f929f069648d412f84a919ca07546a48ce683b30654214807700aa0764057829d1ac612a424e8ce7026635820ecc443019610a4386870f0ffe1fb4393877d02a2338494741398ca6191c09c82fc82a306540478077001e0dfc0b083130585023e04781d902a2035c06c916f22ee496a8d1c74f196d2c6e32786471aae2c6c6c84151811e02940a8852ca2df43546e6516981c249a286fd0d522ee3732869c08307f916368b780cc82a3)) (q (ReplayFast.packedGroup 6 0x1c3c3f6873719c2355c02a91cd081d1f6e0078d908e87076c09cc7db0c29000e007808f0c9e191c09c800310ba044c036c5ab0e71000e00180a5164204e40369245237e023c00183bf00ee0154057870b0e1a1ff43ff87910f0e1d0c65b8d7307e6238c22a92b51b951d0e09c806d248a46fc03b8055015e1c2c3fe8791011e000c1df80a50e86301e1898c4c8e87361460884590d9e14bc2948d7e80db003c09c8003011e01dc02a864f0c8e4a442d5806d0e8602ba036c6470c9e16ac1df80a50e161ff437c852d0ef21ce402a806d1ad51de6323864f0b5636346a78da91b421b3c2c88c068273000c3a780031b4a029459083bf001e01dc02a813924ea02bc38587fd0df2076462683131aa601b6117806c83b301dc02a800f24ea02bc38687ff0e4e1c2c3fe86f9047e023c929923e8273003c09c81d909be0a446a941d98272000c1df807700aa02bc1c092bd055e49f40ec438180ee352c117921b23b504e60078d8d1ade4af41578cf08007003c0478003248a04e442e8381032a339465b8d730882372c2f18c088703023c0078003248a04e442e91bf077e01dc02a8699015e1c2c38787fd0fda1e443be8779189a0c4c18a8cb718a23044604845908aa17842ed860509f64a3c33a8381218d31360478b078d462c4a3bccd731b0a304460486cf0c0a35fc8cd84411af104e600184450272339417c91b28273110c2228003248a032c007813905de0be49548779051e273a3bccdbf0ef24ab24e7cda1095233b209cc4430196003c03b805518b6110c00192450196003c03b80551ae635bc14989ce8007023c3278647027216ac0018743832a32dc39ccc11181218146024003801e04e43a1807700aa02bc39c870f0fda1cdc0018113241a1ba2001c00f02721d0c39c823f00ee015405783bf011e2c1c62680031a86358a626c6470c9e16ac3518d4f24a636a42c88b0e960f08fc0078743011e2bfc0018d5318ae35aa001c07700aa02bc38687ff0e4e1c2c3fe86f9011e053c11791db00d616440018cb724c6058257fcd8d18ae36a23a1d291160e044a39cc00f019602fc351814f08920efc09c8aff04b6097c130803100ee0154057870b0ffa1be43c8874318b2111c6268d6b045e1ce262cc3bf18b12bfe323864f0b562bfc6c247439a9e349c6d481d71a9104e606583bf001e029402a86a3088a04e4055819719ca358c6d08357045e0d640ba92b71afd05d606580bf0d46097c12d81d504c2441209cc445001e01dc02a81750272358c6d0822f052202bc8c58cf28273003c09c823f0e8646b414b8d4e8e8704e405280cb0d4605d41ab844300ee0154057870f0fda1cdc3bc87431ab51de603b8055015e1c3c3f6877d199504e635180cb02ea110c05f83bf001e01dc02a813904be07540f38cf31a6a0a446ad8d1d007208d403586f90ffa1de46654d358196003c03b80551a9e3654693837f007208ac03586f90ffa1b8400984a9093a03d4698cced1b3a04b46684cf3819602fc35183bf014a0d5c1ac813904b609842218055015e1c3c3f6877d0e6e33cc30b915b0afa08bc8cd8d5a99e7032c05f8d4f1a4e08ac8e341399ade352c1488138997b0c4c4e541758886032c05f83bf001e01dc02a86a3197a05d412f81e719e2354c6c68d31052208bc01c81ac99e3003c03b805509be273a65ec4430196003c03b805518b749d44e7ccbd015d05d6065800f00ee35bc6b98d4b052604e61178ce123b5003e0528139054a003c2128175139e186c65949cf82ea1094152842f11be0bc492c91b091bf078c6f84175884a10a421381e31bb5003e0ba800f032a45dc86f8ce4801f45dc007817502720a949228061011e029462a861b11be35844e788ec91bf373465b80ef05e2237c06649cf8d46273a476cd851ae635ec36780ef11da033262acc551aee1cd46e48de518af1a8c18986cf16291cd66f6871b887e377a007d177001d06d6057871b0e19003e0ba8139054a49140478077014a0154007861b237e02bc38687ff0f0e06d4701807700aa04e492282a502ea003c30d91bf015e018404780a50d461cd44e7c313162a221c36780cd01de3832007c1750272491403b8055001e0d1c8df80af139e373421e8dd0939f1c343ff878702ea0d1c09c9245011e01dc69a834d087a11048ea83f31be10d1e222843f1c0d003e0ba8139054a49140478077014a01541a391bf015e1c343ff8787001e06d66b98dcd196e0bc41f98dca801f01dc02a80af0e1a1ffc3c387410e4e14440ba808f0d321a8c39a831316222c540b0815f0d9e1b34007800d01fa03ec62d8e0d07ea091c0da85f50bca273c1f647358e221f7c3dc870d0ffe1e1c0ba8139054a49140478077014a1a6435187351af6313c36782f1162a303429084a7094635e418885df0bb20dfc1f683b589f6431a1a3c0770d321a8c221843f1be2373462b8d7b06fe0a6418980af16222c5438685dd0bca1b343ff87270f0e05841da815e82eb02941a3817522ee2c862968ce482eb2c8409c82a505f20bbc19d8347248a33c40ba4b21868e2c846798d6091bf237c6e54d61814a34e62968de499e72c846798d391b912c861a38139248a023c03b80551ace2c848df80af0e1a1ffc3c38d611c071c343ff878702724914052852d069b023c03b8e1f1afe0d341f98df89acf0d1c09c9245011e) (q (ReplayFast.packedGroup 6 0x36492d8d890262273a006c00301b2034406b80cf011e02943518d991b9a32e490782a9062601f444180cd088a0d1c4e58003011e1ac435686a300ca2bdc3f984d30a99000e047800f001a000c07d811310ba03f4904822f02bd03ee001800d084a1d3a001c00d011e1a8c07d81d924d605d4001831316222c543048214800700340ec800302c232da0ecc00d03b20acc30641d9801a109405281d9252a08762968dd083b3087486a82470d46023c07d831303b2358c11789ca848f00340ec9145045e03ec18986a3011e272a10ec0031bbe0034001842f086a37c470e8e0683b3003c6c8800d001e10bc21a8d951c3a368207dc00d000603ec935817502c208520bac00d000638340b0c437196503f68e18da881f7003407d8d77086a184c70e8d7e81f710948c0400d801e023c0ec800d01fa044c42e80fb02bf193c3238a0313fa18142d589fa82a30154117817481fb003415a800301fa26ac6af82f91b4a33e438d84a9068d03f60ec80fd051e003415a800300ee015411791650e761eec38980af032e0d1c30d40fd83b2000c00682b5231e0294351835706b201546bd8081226a20d412f8d5f04c20754117829122090036047815f001a05846e4400d82be0034001815100ee01540ec800f01fa491494d80af0e1a1ffc3c3870b0ffa1c0c047821d1b9a32dc1f98dcb01061b5c21d8611195d0876603815e82c30c4c583415f801a000c07e9245011e02946c28d731ae2057c62a858682bf057c07e80a5248a0bcc29692ba82bf03f49228c4f000635ec6b9800d1b0a054403b805503b2003c94d80af0e221f7c3dc870d0ffe1e1c04786990d4610f421d834d1af21b3c1bf83ed094e128c58a8c0d0a4217cc18885df07690036001815100ee01540ec800f01fa491494d80af0e1a1ffc3a08727056608740068dcd087e187c2be859b1b92290c6ea400d8566000c04780770d460c4c443816102be003407a8171048e098413282631356337465c8d3d1b4a013405c8098843b0acc9228d7b087e187c2be859b1aee290c6c140fd843a372410e8d57043a000c0a8807700aa03f494880af0e161ff43a681d9011e08bc8f28ded14061a8c3028b11067e0b2210ec00302a201dc02a80fd252202bc38787ed0e6e1c343ff87410e4e076404782c3043a0e041898d53196e08bc2c891cc8703191c32785ab011e01dc3518b11162a221c0b0815f161e003407a81710c0a091c66f826104ca013c66180e30131087607e9291000605440ec807700aa1a8c10e8d531ae632dc11780810b22103a10ec08f000603f416186470c9e16ac0a8807700aa4a4405781d9043a35ac6a58381239e0f6c6b143818196328210ec08f001e000c07e82c302a201dc02a9291015e1c3c3f6873703b202941178381043a4a8c05b86470c9e16ac0478739011e000c161807700aa02bc38687ff0f0e07648e78e1f07ea4a047008e2306fe0f44366421d843a36121c0c08f000603f416186470c9e16ac0a8807700aa4a44057870d0ffe1e1c0ec86a3017e032c21e843b07020fac12f43819b0a0d342c892668587191c32785ab1abe162c70640fd80060544007807701fa1c6c16192750bba0e043a18d52870301dc02a80af0e1a1ffc3a0872700061c6c0ec800f011e1a8c189888702c2057c0068171048e0984132826302720e022eec00302a201dc00782c324ea03f438d87431abd0b0e001815101fa1c6c8c08d7682a306548b78ce481fb054407e800f24ea0764047807700aa1a8c057870d0ffe1c9c3a082c31aa60c4c443816102be00340b8824704c209941318381994647a468e42c38e1e1fb439b843f00aa08bc90e40fd83b2000c04786a31abe03f46e6415183b2023c03b80550bba10fc93f92931ae6065405783810e1a0ee43ff87270f0e0fd40a8861b058602dc366c3ed07fe11b22eec1d900061a8c6af8d7b1b9a0a7404082af04be06541f5c1d507d50766001800f011e36640ec85dd0bcb364442e8d4f1b521acc32786470d5e1a8c2c885ab18062c3c4fd822b0bca08fc2f182411b2a299c36b82868bcb35bc1568d268bbb076419d8003001e3664301843f234507660078d91001e36340ca807700aa17746d482a1015e1c343ff87870006366404780a50bca49146b781d915fe0f0c1a687e91b3917966cc8779087a473a2eec00f0006366421f8da5001e36340ca807700aa137c057870d0ffe1c9c6c8800f1b1a06540018d99011e01dc93f8d6f24a607640b083c301ea03dc6984003800610a42168c4524d903f61178cbc81f708bc37440038006003c07d80fd10ba2c6c08945879c3234e2207d15922c2098490940fd800603f46e492450006161a07ec0fb0006023c07e43eb80ee0154057870f0fda1cdc117821881fb193c323806d1bd903ee00180fb01fa0bbc6d940fd801e36443a7807700aa11146ab8de5045e0a440cb9147015e462c6bb40fb8006003c047807700aa1a6435187db081e49146d2929b088a110c6728c531bb637946e48d77015e0c4c3868b11162a1ffc2ee85e50d9a1c9c3a0878707d605841f680fd01f6474a207c0030fb602946268b2100061f6c626800f00ee103c6a9918105221d0c6b9440f80061f6c1498c0700061f6c62686150afa01dc02a80af0e1e1fb439b800f081d3136007807700aa032c2228ce51aae372414e822f015e) (ReplayFast.packedGroup 6 0xc05280550d4602fc0658425087e11140ba806502be45740b7802d01e2097c1da800f1bb633d403d91a8801f03f435180cb017e02940af816f005a097c1da80ff00061114032843f018a003c113857d0b360bc21dad275253635ba178c3b51c1635ec6f88d9900f24b4a161c17500aa33346bd80372565003e35180cb017e029407e815f02de00b412f80ff01e24574001844500ca10fc0ba842500aa137c1ed8079015e1c2c3fe86f90586003c6ca8d5b2396336a161c1751abe33748e58d98801f109407e84df00061114032843f02ea032c007415f80061114032843f02ea10940658d071a22344c6878293001d03f60018141014a015435180fd02be34349158cb700fe05bc8fd802f058601e414d85e31b960ff46e48425087611040ba8dcd1ba20efc0cd91508587057c03682a31ae5057e07e80a502be0bc492282a50586078c0b042f185e2194c32383f30701128e351807f014a05bc078915d0006050402a807b0866178c67481250e421f7c38880af01a2103e8ca8ca487d3000c03286a300fe02940b780f122ba01546c28e1f07d201e493587210fbe1c4425180ae85e3057c052852d02be078c32380fd02be194c17883f3081d128e0688310881f191c32785ab000602946898d191a06345c0b080ef0d9e164404082a3122a0332178c0fd0006019494886530c8e0fcc06c91b1000634646818d110b220032161c6a30585058600192a682bf057c0b080cb01fa4914178915d0ca6191c17f80cb21b10bc60018141014a344c68c82f110650586001815f061e032c05f8141014a1a8c0b087351a1e05bc016825f1aee178c6ed82f11bbd0c3e06580bf0006050405286a3087a47542208d131be205bc2f1802d04be35ea0b0c15f0196000c052830f05e2344c0b08e06861f000c03280fd2522194c323830f07e74574182430f884a032c05f800302821a8c68c8d031a2220cc03d92350a3a097c6808c9d03aa03446a4415f884a02fc07e8003014a015435180d9061e057c032840f248a49c41c0915d02de03c41f9440f80060c3c0af806501fa4a44207415f819602fc00181410d9611040af85e31bb5103e06c8425019602fc05280550d460e048ae816f005a03c412f83f39aee33d403c91a887d71094001814100aa0f6c03c80af0e1e1fb438f83e90bc6049467b43e980aa049467f43db884a032c05f8055011e01ec0579199240d0e060018d0e861f032c06280bf01fa000c0a080a50d460c3c8ae816f005a03fc12f9271069a089c2be838108820d2c1dac3bf01b2109406580bf00aa00340478cdb00f200dc8a8438181fa0c3c8ae834d018a1a8c05f80a502de00b406582270afa097c93883bf01b21094001805500ca4aec03c80af0e161c3c3fe87ed0df21df41f4434da2ba48821a5c19919fe33dc1a4c5e319d10d1e057913d0e150c468ca8cc2861f036421280b90196000c0a080550d32311c68c82a1062249148d78d05106617842ed844100ca345c05786cf0e161c443fe87df0f221da43dc92cd069214841878531094e128c86343118006346415083bf01b210940a0864f0c8e16ac6818591062220cc2208d1703b20d2a188c00300aa48d428e8d01193a08ac37141d98006346468185910c8e193c2d582a101b21124212805500ca111c68b86cf122e02bc385870f0ffa1fb43c8877d1aa103f61548003014a1a8c07e8d0d00fe05bc01081d9000648ac22292a51ba10b0e03f816f0042076607580cc81fb0aa40ec817501fa186a0bac003014a034406c8cb9232a344a07ec003088a01942218425017e03f414c807903b20aa402a80af0e1e1fb438f8311058605d2188c003014a01543518d0f22ba05bc67a80f102490b0e001800f1a2237e48ae92ac81fb07641548003014a03f49228d0500fe0b0c07592688587000c682915d19d201fc2228d7f0952057a123d17d0df1076621f925880db000c05286a31a1a35cc03f806c81fb496412382a9000602fc221844501fa057c0478065053a0762123c0d101b2483a0ecc4250552000c00781759a260d1c0b0d15d095233e20afc003014a1a8c687806d1aed03f600180a50d46340c0368d4a811f000c05286a31a2235e4036d1c902dd01960cc819d19f6457468b400f99c2003602a807b0de6466a001c0a5011e000c06780d701b200340078ca91b3201f42f282b5087e457c2c6400fa2ee003600180d901ae023c006806d001e496c57f8da0801f000c00780d91b9245bc64d8dd1026612746e7400f814a023c00180d701a20364006800f01fa0a94178806d019e1a8c1898b11110e49a421e806518ae49ca032c0a5011e000c06b80d101b2003400780cf01fa1a8c4439269087a387c4e58003011e1a8c0328af708be1fca07ec06d011e000c06b80d101b2003400780fd195e32dc36b8dcb0bc6354c65b864f0c8e16ac6e48591180503f6351808f00da0c4c006864f0c8e16ac587800d011e1a8c5888b150c0a194c3238dc501f704c4182406d811e000c06b80d9001a01b4654925b1ade01f489a87791b2101b6052808f0006034406c800d248201b40309245054a35fc4768c55257635fc099849d1af901b600180d1001a37d4047800d0c9e191c036400f8d4636646e68e0d241e0c4c62b8b111c0e178c6f8844111bd003600180d7001a10fc92c8d91001a10fc92c800301ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3c05286a300da01fc0b7802d238a1a8c036807f014a05bc00c802d00ca003c0018141011e0d348ca9185014e082c690408f801e457415a91f480db019403180a30156003c00180a500aa1a8c6818d07045e01b40408835055a097c130835703aa464a036c22f00063444031800f02c2341415a80a90e76186c30b87bb087e15f43c08d132336343a031c00f00c601b4047815f01fb056442e406d80da003a047c06301060294351808f02de00bc1fe80cb01f9023e0318065001e000c02a864f0c8e340c6878d07045e0a448bd81130b5610dc2c89299108e451a031c00f00c601b6036917707b5018e0078063014a1a8c1588357248a023c8e0800f000634141479248811f003c03180a50d460ac41ab806100aa04e403f917302de03c40e280cd084a0494057807900f6023a092c0550e1e1fb438f8125001e0bbc001922882bf45dc0074139801e018c17780031a15018e00786530c8e018c036915d07b645341b3830080db035c00780032491018e0078063051a01b48ae91f480db1a8c00780a5051a0d5c0018d030522487c6834063801e0294351806d00fe05bc01691c50272019400780030282015403186a302be044c1a684370866482430386091aee08bc4ea824123c1057e09c84250e9e003a09cc06d001e03f4156813900f201ec6bc413980060504032800f00da03f415682b5069a044c02a80af0e161ff437c81750bc6163c6ad40fda2ba47d4007406d80ca003c19d80031a0e3444681806d084a10cc8d1406d845e000c688807b001e015405791470e1e1bb46824065801e000c05286530c8e1a8c153835706ce489c180400f8006029402a86a301fa003c686922b00fe45740b783db005a00bc0328dcb07fa0fec6e480cb084a110c21d844107fe01b412f91bf1ba201e40cd8215015d0196001800f24563434351807f014a05bc07880fd07b6050403d80651aa649146b983b50bc632dc09c815f033647646e8415f80aa06140574139885e3722032c07b0006003c9158d0d0d4601fc052816f01fe335c8b9817101fa0f6c8fd8d8d23961bec3ff870500ca066c6e8916f232a32bc202808a80cb03f40078d8d00063434351807f014a05bc07f8cd707b6472c37c87fd0e160a4403d8055015e1094218821c801f03f400180a5001e04e492283b502b201940418003014a0154351815f1bda36446878d7701ae05bc03c802f07fa0fec212843b08820ffc0578ddf1bca1c2c70c87fd0f22144c22b415f8106029402a86a303b2057c0b783db005e0ff41fd8425087611041ff8215015e01e403a840e842b1c2c3fe8791042a33e42548e06842b0efc22a415f800601540af41d9800601548ae815f9a0e46bc68c80d7086e02bc38587fd0f22078c0018d19086e341c06b843b0882344c68b92cd1c3105662218da48273003c00180a5027201968bf8064827303f426f8003027236446878d5701ae4574290413981fa003c329864707e6137c8bd800300aa34646838d0323de10dc06b822f2532078c0018d19086e47bc68186470c9e16ac21d84410272344c0ec88da801f000c0a0800f02be49140b0915d0696003c0af924502c21a8c03f80a502de03c407e83db22ba49c402a815919ee35e403c8185015e1094935852d1bf1061602a824482b3003c0af924502c21a8c03f80a502de03c407e83db22ba49c40ac805500f606140578425086210cc8b141858006050492280550e1e1fb438f8ded0bc6481a0afc159070245740af819919e9057e07e800f02b24a441c083db22ba057c28e8d9082bf003c94880fd02b20e0403f915d07b61a8c052816f005a03c40af82c3030a10c42198427042a38320c2d21504c201ec351807f014a05bc078917302e20f6c8ae8055015e1c2c38787fd0fda1c0c37c871f061e0bc40c280891946019c13c89b485e301ec178430f80aa049467642c38946473c1f44159801e03f4001814102b249140b0915d07b60d2c0b086a300fe02940b780ff24e246c402a8349058635e466d8079006e02bc38587fd0df201a41df8593061e14a2161c0a50a5a49c402a807b015e1c2c3fe86f900060504351807f014a05bc07f917302e210f418782c307ca178c188434982c24574001814107d60d2495c85e3253d0d261a48cfe87d733dc2548df8869b36546b785e31b51056600780fd25220d340ac42f184c208bc02a915882bf1a8c065825f07d50566323864f0b5646c40018d1902c23444681859102b2375c1a28c3882b3164403d80031a0e08bc06b81591a2e1b3c50b41398102000c02a86a30196097c0ea91610436019437883bf061d003e0078da5001e129c0af8d5701fa003c0af813922ba0f6c26f82f10a4308bc3918cf485e303f46c8413989be000c0528d111a0614b400191811a0a076c03d8d0701ae019468b92970271057e0078da5001e057c8ae84a701fa0f6c26f861b055e0bc46ca851d9ab633dc1178722894f000c052852d00c90f6e052919519510bc61bf842f00f6137c052915d00aa02bc385870d0e1e1ff43ff87ed0df21b9439b817505e2481467342f18d4601fc052816f01fe03c402a81db002600dc668822f22c905d6351807f014a05bc07f8d6f199a472c6a5415f801e000c6888da501fa000c68380a50a5a000c681822f0c360abc68281db085e01ec14980d700aa0194960400f81fa) (ReplayFast.packedGroup 6 0x221a4d9c6e10c25245e39686ed245a23b634886270d09237e91d8680863b0b6c18e48db83ce0962419c07b00f220ca443d23b0d09220e03b807502f121762c687b1108f48b434248338aa617b2408c47909d5203603d84330e21202e03e80df0199202600c820a900f012c04d4805809a08423dac0ed0f69200e11d87ff86fe0f141db824700d501960d280ed00c91ff633382108feb010404d47f3834e04140b347ed81ce1fae02290da8fd3066490547e585a6032c23647e3807201aa3f0c50d0d911f7e2a484688fbb1d3c1d447db86f20dcc36447d9854e03ac1b582ce8433075c10c92828faf03bc16a47d586e21b223e7d22301151f3634b84588f8b0d5c19987988f8713c4308417580be05d23ddc3ff01151ee614d91dc8f6b15140e947ab86d60b523d1c50b0d911e6616e91028f1f06c415a90f08f0f00d4033478585b60c5a3c0c50b09351df60188210843f455410f4013a202004a122c0df04891de601883aa8eef0ad430e45418a8211c2142c6fd00d5086637c918d04310a0614286c505011dd60c580988ed715dc1d647178e2e01a2044c0890ed31c1c37e80668ecf1a443afc70d06b91d3e1c383850cb51d360cb87108e2f1c5c2ee474ba342482a3a4c4f50c3d0c0e31d86eb0a6d0916238824508d90bee17d864d0605018e03a80628e871a6c8f64741809e43a2006c42f00191cee34d91ea8e7301d491747378d3642da39ac5ad1d0d1cce35191088e6303ac871472f964e2caa393c07524710f1e1e483c680d70154035406780aa019a034c05500d117b634e85ec8bd31a742f445e78d3a179a276c69f09d913a634f84e889cb1a7c27245698cbe15a22b5c65f0ad5056e03b815a8433016410c408d80ea0232124c0790491057603b815c876f016c1db408980ea02221f7c07b07dd087e02c821e8437016410d43ed80f60fb21f8c07b07e1022e03a808a85d3198c17442eb8cc60baa247c661091d1236330848c85cf198c173424d80f20932341c65d0d051b4634d86d0862f1a8418b44eb8d3e13aa273c69f09cd1c8634f90b8863b1a8418e431b8d420c6a18cc6a106311a1e32e86868917198424546d38d361b4a125c079049515b632f856c8acb197c2b245678cbe159a38fc7f50f551c6e3fa87cc8c3f201430f47198fda1f5a389c7ed0e311c463fe92a08bbf1ff42ef470f8ffa1e12386c7770ee91c2e3bb87668e0b1ddc3af46f18eee1d2a376c7770e611bae3e287c28dd31f143da46e58f8a1e8a371c7c50e5d1b863f187dc8daf1f8c3ea46cd8fc61e3a365c7e30f9d181e40886068d5720443ec46978ed61e6234ac7bb0fc117963ff85e48d271ffc3994691901a1aaa31dc80b0d55187e40186aa8c2720243554611900e1aaa306c7eb0c75181e3f2863a80271bac00945e58dca004a2efc6e10025177607b859380ae465a2c7c663242d163634f91888b171a6c90c44cb8cf2132a2c3c081222515ee04091148a631994875452181da4392050c07d0141027603e809c8a3b199c2bd43f781060fda1fdc08307f5089e030822684bf020412f42578102095a12cc08104b10976040825c864f1a8c19344e38cca1a4224dc6690935026e03e809a813301f404c409f80fa027a038c05d00e1137e332869289bb199434b44a78cca1a52196c6a306590ca63518328864b1a8c19244a380fe42c20b4c07f02d1059e03f816682db01fc0b6445787c602a221dc04321b910760018c98881f000c64843fd800632321f9c00319110fae0018c8687d3000c64143e5800631da1edc00318e50ed60018c708703000c636434d8006319a1a5c00318bd0d260018c688623000c64a430f8bfa1b22178c41b08d90b0e3f1874884b7035c8e54245883a151a10ec601050508560ca8059233905f62a190ec815345dc047c0a9011e194c323915d05fd02be03a80d304d200f4044408f842a02a40018145190e31fc03d819f22e605f40b8919522ba000c63b8c6723fe317c631829300ae066401d821d01121c143ff870d011e02bc644843121aa324210ec00304c2099490a8c72842b02a48ae86530c8e0bfc1ba8cc483b30a2407082d483ab00bc1d74151800631ea09cc201218502a60a880a91b5604e4054c6530c8e07548c89245000602a40ec8c7a8153000c64380a9193107660018c8305660bcc8fc91bd18cd075609781c5828a0bfa0c2c2a505a505d60d080cc82df00c41d7416183ca08420afc127021905466858003028a31a20a0c081218904e6001814518fd0496157861e82270174021807081fb0ee422c40ad89c6137486340a980061a8c6248c72814b020435986af0d46460c12d408f884e480a036c47b2195019621e80cc80c7477c046400f85520b52001c00f22ee018c00180fd001d018e0078003014a4914032815f232a461403180a724663482031c003001e057c42e80a500ca01fc158806122e61a8c1ab81c5019a111417c806319da066c6d04065801e000c17c924500c646d48ec81608007003c05286a300da020c001915d02de00bc1fe80cb23e9000e036808300ca018c05180ab001e000c05286a31a06341c0478d05055a0d5c12f8359006205441fe408f80ca000c6838d03045e01b46878063015a028c055800f028201543278647011e044c2d591ef139a26cc8e691850de21b5c1df8d12811f003c15a92c280db)) (q (ReplayFast.packedGroup 6 0x17c7a9844b089a11441dc82d70182043c01b80f31c321be437d86ff234247c431f87530fd2410470f8ee31c461a540b88115090e1362711c05f1ea601847eb80b300a6005480d8d9105220b14130809d01321054825807b0e22064c0bf8f7a9c3f017473c8037021e030402f802301161c9c0b8817304c23dec2bd86952012099480d4e1980ba39e482980611fae4a0c7d58d858aee36126e8cdd102920f2406280c10a4a380240dc81b0e21383633686d09ba312e46d5805d02923a226d5c2d707760ef449386870fe21e746d588cd09f2443a6d5c44d118236ac16b83b9073e175a6d5c3bd077e0174741805d077a0efc1dd81491d39365619f91409b071d5c17348ad8f96208e10185f90ad90b5e6c182d7104622b43478d95099e030c05980611b563f5c42582d51b2136ae1dc80c30166018402e8025002a0efc72e83ad109615dc16a8daa9b2b0b5c26b88b29a7b1e743df88af89f214e2456c30b1ba1208e18682d7099e1b6c16b8d831046137c33c8d951c1a22b482880611c323f7a456c4d7115d229e2fc8d3c90470b5c26b882305ae12c40128015114e0eb42e288cd11e6242c27c84772276447c62c48a790460b5c25888ad114e387627c913290470b5c70e81c109ae360c6ca9051077e208c4534e1d818a030402e852b1d0138662c2906e9a9f19ec1848d4e9c1b0174705908d07963a2a705c3bf077a3a7a703c3bf20a1380e2ff86c89c03017474d83bf21110c7e23b848a85af44dc33d80c30182018402f830b05f60c048738357063e0b5a6fcc06100ba39847c682351f9d37d6030805d07760f247304df1845208ac73a4ded9a260b9a6c1c30b1b0537963eb90389bbf017c02e8e9b1c8612847454d839b0636546edd06920a2017c2508f589baf375c7fd8feb0b023ff26ebcdd7211a160c8474dd78b0a16448524dd5a0a216448384c5f98be1ef22d4c61b0b51208e411811110d1374606180c100c2017c17d867b0602353c16e83569b9f1c3440c4dcd845239da6e5c015004617f430082129b9308c47264dc5818602cc16a4db3895a447c2454dab9c9e08a47384da980c2017472e8fcd046a3e2a6d0c22f04563e7a6c1c4d7061636546c14d9d80c236662ab85a69b2b031406085249b23017473c8d8d845e406a6c2c015004608426c1d0631aff0314059847099eb1b0467a4d7d85ba35ee1988326850b114c14287949af310541fc469581d60dac0e985430299057607a817302b9183e1f7860f0d2a1e326bbc33321990e2e1c5865a98d3037403847b38dc21eca3d6c32f18d105e63d681789ae71a8c19786c89ae319bc3404d6f8dba3a326b5c67b0ba2138a6b3c5530ac933ee315862d19f5358e33686809ac318d42b54c5189f231426afc4f10a2a13926adc3390c02025c1434d57871a0e7401941d5803207526a9c04b01411d6633187589aa319e46a7c6db09bd352e36d84cf094d352626a84a69a8709a47674d3d83fe15b269cc7bb0a7134d6372848a9a6313fc4434d2787ce429a690c50f0845347608e818e9a2f01f40408287050217fc6744d138d961d6a481c84f0b7a240a3acc7590b1d34363f8886d8eae163a422c86d03fa080c422486d907207fc4364d0b8aa6159a683c3e709c9340627d861099ff0f9c2f64cfb891a0ba467cc7050f4933de00b8029041533d63fe828899e7184c365856499e30a1c676c0bd01620b523ffc42f0ffd33a600b8029042117a64d985e899cf1a8430f4ce5924217d44304ce188e2108a66fc2db21f1337628a84e699b700d403492230e4d1bd637a848c99af02f405882d29487290c3084cd19892122a666c2ab03da089a665c2a519653316025809c998718a431a84aa997b198c3ab861f04da0baa65cc69b0bea18148a941f383e607d432d4cb78f5e1efc29c4cb383ca089a626cc4d0672026a657c52b195302d423745df80b2075c2ef4ca580f610c43884ca383520c8c0b34ca18ce61b4a64ec1a30199326e0758c99834a033264ac2a305a51f9e0f38256862b1a8418a87e699230d743b787710eae48b48554c8d8b762e0a644c5b50b5e2dfa407c80f0fdd203686086828537154c2b5424da462139a0adc405011503de27083ec8023064c07b815a801710cc2f1829b01aa101404587030e7e1c3c1f783f100160044406815704991d8e3b184548f771bac31d47b581a200d43da854508d605c43dd4c878bca1bea641c577042131fe028803298f7157463bc67d0cb531ce05c80b70c3510de21b8581076d15ee191857a98e313e48988536864317a419d823f06490b5e1ab83210f890b4616b80b705a131b688d877098d30d3c633c2dd0649318e57689c50b7a2b7a62fd0b30da1316e2a8856698b311dc259848c98a311dc6284c578a2e162c62ac53918a71bac40b4c518966162c246879f1029313e36d86c88763111430e43a7874e00741d84c4d81c60272624c6e50c75311e28a8c4589e214e2603c5f1106513b628c84ec9657145c25d8538964f1b742a64b218c261b842f64b1b8caa1474028838507512bde25b8af709192c4619d8326961f1efc29b4b078ab600ca57fc51509d12bde37287f90d09290e3cf848c940719b434249fd855a0d5a4e7c55b0ab200ca441c4fd1105273619886c8902313cc40841c78ce21a14923835c836f071c0db80cc9397047424d49b5896e) (q (ReplayFast.packedGroup 6 0x387c0a187d500ba0fa406b81df040a0914477822f0522361410c881c86d302cc012801501360ea40b88d90840b01741f483b9018a02cc00a8e2f100a3a242358c4d0a8d077e0ef80f301ae0ee406280c1016601840298205100a15ec1fa8693079a3fb483e829104b61be437d91a123e21fa483b83690f6a1d14846469381ae031406080b300c2014c7f48e8720f60a4412d83690df21bec8f887b50e8a42222bdcef7079a3bca102c1df01ae38ec01b83b90ed223bc117825b0df21bec8d091f10d26361440e82051de20f24779420583ae009400a857b04d20ffc102856307551da606280b308da1da46c28df88ed310341ff80d7006e019c37c86fb234247c46c28769052215ec2908ca48af7008c045808d02e60ddc13082651d1a3dcc2bd8f98994b014c77a8eef0e8b066c65241df81ae00dc02e83e90772018402f801500463d0c7af822f07920f347ae80671ec21bec8f882451d62077c1ff808d04c209a43a28f3a848b387c06280b3002a091420d8c4c9d1b017c79d8fb901e61fa2743c0d700c2017c7af8fe920ea08bc1488e869d130ee420c88049c770dd46e24e2f883620120c5c18b0d9136462438114994701846c88fd6852f0084148829d052e40a465190029bf33a7c6fc822b1f451796059801504f202620edc07903b617923eac05d00be38ec3ea8e89093e38bc7454e33807605cc08a4e2f818a030429647d580ba052473c437784d202321b8c3770fa9050e1b88149028536a62a4860686e30dc41dc81431aff031405991e68fb738bc78b83bf1e310dc60a18371027e3c621b8c7db00ba050c1df83708fb7050c09f8f1686e304fc717414382860ee4012801506e2141c28283a88e4719c4342437186e2050c1dc80c50166105c23543719cca04f43ed414380be35fc6d483710786050c09e8f028287050c25483718286018402f83711fd2127c7a143719b52017c1b8813d1e010dc60a183710e46127c8174723852235fc11780d70286066c3914da99afe050c02f8da9209e38c62548f569b53050c02f83c3093e3d4a6bfc14300be01746bf8e89095239026bfc14300be017424e849f1c750dc61b887db1c660ee406180b31c3e35fc3eb84191ade0b4a3edc7db1b523c841e48f1e9b530f0c1df8f268fb701746d48e3086e33a343ed8e6506e237123edc6c10d8a38cc06187db0fad3a3609e8e651c660ee406280b308e239941dc8e1f0832151a732ce651d1a0f0c785c3bf20c13a368278e61879241326e6c05d0a821cd46e683bb1d3115061e185409b9b017439a8e9c8a830efc1e2909c8287398474683c3077e15046e68f0b0a82050c6e68e611d1a0f0c2a2813d20d13c36689856c9e1704f48304e8d8a8237347308e8d1e160f2409e904c9e1704f48274e8d8a82050c2a28e8c8833031405984188ed33a7c06b80611f1a3b3401c82690ed21c9a74fc2b7045e37e2746c13d20a137966f2909a9d0f06643914e619b9a1504730813d1cc939de407816a9ccb017473c8e7f077639f2730c1431b9a15146ef4419883211b271ad2ab07b538ce062805d004a434c6fac45707d5373609f8540990f08ac7d74143828623ca477c0611fd237d47f3481d9f7a0f247dd4805900a0f241e5908a900b42041e690848a83050c1dc806100ba009400a85411e2238c44028f1f07963c94719881d075615dc6e6481d8286150402e8e31100a3c7c1e58f251e2e0f24790868f1c6623dc40e80d900c23c440298e35073e321c4774e3580ba38c41e58f2500c23c441dc876b1b9b37347854e338a82017471888051e3e0f2479085431e45321e33886810fe21fbc3e587a7198612ac2b4847d08fe00e40eb8c87250520162a08f230a8a181e1dc8d7e8a830ee406280b3100a0efc1e283c30c0e3cbc79585411e61181e40281430772181c6bf8e32908708bc4214e33877e38cc6c28f0c9c6701847898dcd8456210a303c80507860efc30385450a863c9a303cf2d0a923ca20efc0c5016611b20eec1df03ba181a6d4ce35077638ca402c05d00be38b47178149094238d20a1c3b9018a02cc02e852f0d2a20140a184711c65050e29784b90d2a20141dc80c5016601740a184711cf9050e0a1880500ba031405983b90d2a11c474a48418aae147241fcdcd1cc9201641f8805028636a2402c8410b5a1a5473083c3100a1a1c3fc86eb0a79201673083c3108220fc34a83b905ae03140598061004611c47f988051f8208ac42848058aee2012730c4b90d2a0ee406280b31ced210641f8da90d2a0ee406280b3108239841e681431cef11c48404e618972050c845484187860f1441f8da90d2a0ee406280b3028611c484e483f8d2a0ee406280b3107e21041e284711e55388e3ab82ea90831a541dc80c50166210241fc69507720314059883f108311c478f483f8d2a0ee41e18d7f108220fc16b85d6907f018478985ad05ae0e7c2bb8f0d0456214441f868709f64442420c3c3077235fc0308f130ed63c3411588409c3f009400a86690cce0eb270cc035234936a634a83b9018a02cc6d484711e3136a609f86950772031405984b91b5137466e883cd0786414a6e8d04f078a41aa6d4c47120c11dae01280150ed531c66d08da8908331c4420469587720b5c02e8dab1ba239e41e4904f0d2a3c5c24c84d88d2b37446d5805d1cf20f2482783cb20a2) (ReplayFast.packedGroup 6 0x306a682c60517c5340e3028ae48a4b388c3f843c78a4a0f1a408c479102244942454cf58222265a657c60506d132960288210994731b41b041398b7a04e2646d1230f79322600e821095ef11dc57b4c4f8cca313a641c80f0d0931c61d9859498a7145c29c48af8b16314c4574c69824612b257bc67115ed31662c58aea989b48b40b54c3b934e04445f64b818cba19845624b7d8c3e1fc40b54b218b0a0da257fc69d16412a4618382fa95070a8c16a491d83da0aac12f4917891a243631c82e892031a6c47cc66d110d23be91d8686919324742f888fe91331a8434e8a9090eb1a6c34e8aea90bf12ec443484395be17c4573428581b20a12307c4330c1d20ce32e8916900710bc401481d8d7a33d240dc43d195d003606c800c86ef00f41bb48058be2359a3fac5af191913b623d84ec8fd313c457f4739806a1ce239bc65d0e6d06ae0d58168853717c414d47d5861a352a3ddc0e703091ed627c8c588e4f034439347ab800643da39ac07700f6344468780791a0a491468192bd1a32193c32387348eeb1a8c0b6802f22e2032486981a9011d1dae0208c688ed313c427d88ba8e9718d4275474580ee01e418e42c3923e0b0c43a47358b2216ac48642c38cc61cd434e85ef10be184c03a8079058609c40fe884c8e6b1a742f785ff120226cc4194695840609c2349c2dd05f918fe01680190421185e06f87748c2b19641804607836214aa026c04d0241177e27985de8bcb179461585f7177517962f985f11769177e28084ff12ed161e282849a8af719dc3388675187501b628c806c8a8f19f42ab85a28a4b149439a454181ce0b5229fd10304e61cca1e3c5251d320f1c74e45258a82201224bcb8119122df2044c035011111ae06e87f48833079c107441381aa10b4031441189ee450a1bcc65b0e9e0dce2af803286d319b454186d085e307b42c3408981a2022212dc6150196185a0efc2a5044d050e2fb8564804b12dc25d88c88003009400081df0286017c030836907863d141e28f6b1b0a3cf40eb83b900ba0d341df8f6508223d3c148822f04b60bc437c436980be017472083bb1c7e181c2a2849d1c850bc68c683b3043505fe0bf809a852f13cc23c848a84ff1e743df853e848b1b4485a868480030004012c149004908663dd853e83b71e74245419b890a196a000c1df00c200041e183bf0336076c6e68ff3039e371481a80d7045e0a446c282191f81076e0a1819b039e15141dc81df000203cc1fa81db0952077c1e283bf028600dc1e180c300c2428c7fc8efd212a379403a837f04b61be42ef8d851f85066e1dc80c5016611c40ef8001077e0f0c06280c10952149484d4001800212840ef4001804a077c0a183b900ba091474a8429052e09fc0cd80f300ba014c90591a90e3a01d403d80010c7e38ac748841506d109fe02e80c301b609fa0cdc05d048a3a5406280c1033614b4700429780c2017473180c3052209fe86c8e74848b077c1dc80c5016611c402e854509523a6a012c1df00be01740128e390952009402e81df052e39f41de8e6500c2017c74085431b560b5c47b82fb067639dc47c41db818a02cc1784025804a035c06881df077e01740a883b903b6407c1228eda83b7009406881df07860ee406280b303b611b4238841b0a923b9a0edc1df077e00940688ee51b6e01740a880c30166005416a82d303820de41b9827f0136107c364402583be0f141df8061004a076c7ed9065250636147d741db828600dc012806700ba05441dc81db0822361463844118832387c06280c301661f5c236847105a6105c6b741db9b523742012c1df078a0efc0a180370772031406180b300c2017c02980230df647c40128dd11fc23d6c832854901e611ac1ff840d08364174775837f011a076c1308259201d009637c91a10df6077c1df814300be0a5c7328f5501e61fa48218547004a150c0b3c4a920c500960a181df077e017c7aa80f31cca0ee470f863f23e200dc06080250042005420883a907560da424384970aea3b9408a8e3302e2059a208c0c100420ffc2098411082a3b94045817102e6059e8738f7d06de059a2a3c14303be0efc02f8f5501e601847ed8e650df618fc37c80370772014c012801520ae01ec1bf85df03b63ebc805876b0aee121c24b83ab022a05c42f28dcb08450a5e1dc80c50166479c14b435fa0e2416c2f1900c852f01740a1810f040b017c0a641df840a1f540ef83b9018a02cc14b90530796479c82641679ae6059a14bc20503be1f540308fd7077200540118d7f209a036414b86f92506320c7d5429783be050c02f8f5301e6081414b854320a2066c3a542978faa077c1dc814300be3d4c1028d7f209a03640308fd700a60a5c828819b08560d7c80d8ca30522096c40d86f886bf077c1af80c301661eaa1afc05f00c20bea14bc1df0772017c1028d7f209a16b425880610a220b5c34a88f7052e0d7c1e6c33b05f50d7e80d904106d622641af92470d0d0a5e3ea81df077208146bf904d0a221a5403088431fad08160a1805f03be0174087814c83bf1f540a183b9018a02cc02f8e3b0292077c8178f4d07920f348169033040a11ac2a2849f2061081602e83e9048a3b7406880611f9e0ffc10286fb250636147d1420581a201847e7803723e2022c6c2817102e637e47d18f79052e08620efc1490772)))) (q (q (ReplayFast.packedGroup 6 0x162c577516f938a1704552516d8cba23ba558c5fb1561459627d84f11559458e193832901020b928b0c33305ca00cc0b2904291670004459515f8b1a29b2172c2e305ca00ca8aec07f00fa063a8adc55b03ed43e633190f8a2ab1a7c8a9c801224616328a8c69f0d3a302a8a6c513219523b63fd88eca2870a8c12c4f2387ce17b2606c6670d460b8c2ad865a96bf450c5af8ba7987e17d45464b5fa2863c8c331839f07362fec5af8c0d174e2dbc34e844d097208625afc663229a45441cd839f0a2611ec25c90cb16bd45461cd84b9170d453633191478d3e144c69c4e1f8a26387c8535143873e450c87bd0f70be617d45284cad80ae32b28a1cf230cc6450c8a3914d0736454425c8b6ca2a3454427d869b0c761bac1cd91530a2e14da8a9c44d16d945461cf8ba2a29b198c278869b066620042f690b307ce1454339839f17822ee433a86d10c0634628a3c39f1e464374604839b0d36198c28a9147225a45262268b84a28f0e7c5dd514387360e7c7919143174613ec34d86630c761bac28b8b6d089a131429b51458aaa18141908ca0a28713c433184bb120144fe60485f514d52ef661e85f51515294e5de85f30bea294a5deca870bf62ef289ec6e10b1544ee2e284dca26b43dc2f98ba2a12711348494fc387ce3f0a899c2d905cd3c8e7918bf69fdb0d3c7f64f239e463072898c1fd05cd3c8e1cf8a75175a0f9c27a8f22a24b17d453a50318446169a6afc6670bfa35da0acc5570b8a0562370c33b217117b6278869d1002448c30986e10a2a1fa46af814f0c6a18ac2f68743047e40c21b4c51709760da2890d0a71821056668c81590b4d3a2623d8e889e471a7433185f51002448c30986e10cce2fdc6128f231836155c35182dd0cfa196c23a8e88a17319ec16e83332171447e3b88360a22b1a6c34f8c0ca227135c2984f738d3e3dca888c76f06c138762598e1ca1730c9417890b8a21313e42788bc886f31a8c01982e306f143f610190fc94b71eb41a78a5aa20b09a417550f7977617ec54250f5985617e454250f18ce23bc2875c38307f543a60b590e5a1861fc431b8d82a1c718b46f650df8dd217dc31d50dd89f613c45d050db8c6e15aa86cc6630e5a1bb488d86910c660ba2866c4fd02ed431623d84e4973b13ec2788b9ca1730c2c34950b7840608044d850b1a16213d42788baea1632fe427d8ba4a1571454339508f8cfa157c32d5081840608044dc507b955e13d4563507585e20c92821d103064e0ab412c4bfb97f613c427d8ba6a08319744434bfb976213d45fd5039889a14da81acba909ea2fca817c5f10aa640ba46fc65d11bd40c619d8328a05f19b4814c13913f1402e38d856a940b07f4502499b85ba0d4c192497b933613ec27e897aa013140c49c499b9752140c4cd4953a0122abc2818952a01313ec27e894ca00714543d888150fd22c468a0814f16213ff65e384f517213fee5e784f517313fce33286a305ba19ec32d4fed860e1a4a4c4cfed09e213dc4c44fed978a13f44c34feb85ba0cb27f4c63b0dd2429a406c5f1101a359a7e1cf2322da19ca408c4f310213f066b38d359a6a1f424cac50113293ef687d8d669ebf1c147af4fbb897e122a4cac4f309f226526bbc6a31aed3ee627984ff174d3e6602883ac9f1b17d431d4f79902e19ce30286730da13dce23c8cd09ecb07fc8614f5f8c5a0b9a7aec4f309fe13e45cd4f5389e613e45fd409981be02627a7c63d0c82168a7a6c2dd0f5a0d3c33d830905e20bf27a2c20113753d0e28b86d09e7b0ecc2da84bd1e79123623b848c9e7b1a143fb86d70b2931c62aa860518e12c1e28e83a3160d3cee34d866d1de13cc6372831e9e5f0b74796c67d060122be28b88ae99a319846684f2b86761d0a794c7cb0535296e178869287171a745238a5b0be63ca21c4c38907153ca630986e11e4529362f88a4c9e47155430285e6944f17d42f98a269767110c0664a79865e0b741a78326949f29e42fc85f7149d29e653c85fb176529362fa85f314993c862608f1f8222364278bcf171e3e25d427d89889e3f13f42818b8e9e2f13fc27c850112f13c4e024809a9e2326442818b969e0713046c84d718b5e35c26c8ccfb1b2114960888cfb0a493c06042828a9deb1d7438286e50d2218c42474ef382222436486848e9de3198c4434e1d8a2e387276ec4b3182d31ee35182dd18f53ac628b8d388f3305a43cc4e9f86aa0c9274ec6750e853a6634e85530be23a5687d8566939b1a8c4e64e918cf216aa746c4bb17e9149629286849d1314642724e878cea14643a144738a7211cc3404e75805e434a423c66d108d313e19a8c4e9ccb197432f8ae09c77000445c48b7800222da719c92d0a2e23ca42fc67110bd38be151825e9c5700b4017825f0196434a6e5c0c70192372a70fc7af161d0c760a7831c88c7118c0664e018cca1b643644df9856e0d826f2c10f029e063a6e8c6a119bf198c66f474b867e05ac89087848c4b489489f816a8c471d2c31186250bda37363d984ea8e97200457f91230e9507d60fa81e70a39372e12f803121a5313662688149b8b130c5bb4dab834e36a608281689b231a1448bc7f10eae1e7448b448d99f212326c2c0ed08e12df634d8b7c9a3317142ab8d189aff04444d14c499892123a6a5c35505fd346633c85a29a2318145c14d0f8c0a) (ReplayFast.packedGroup 6 0x187c40983790716198c531879f16da3c8c5c5479f897e1e7a531cbef1e462f2a3cfc44d0cc61a44382861f0f7e14dc3cf8f7319a229ac4ff863922611e7e28b8bee87172f9c5c2919718110de65dd8bc3174642ac5dc432187160de419046ab87ce4482190c79f0652198c4438321222a43dc0ac8b0f10021aac31d86e90c3e204c19982dd18ee053c2c687339822451460243218bfa1e7c1c58329110e056419982dd0e66053c7bc833305ba2d941d1911502b20c845318bcf11d213e48b08bc694c713c45f78f730cf6387a190c3330bfa0b74399814f16ca0e8c88a866302b2298c65c88010d560c845e38fe922c12f1e33d8ff308ea387c668432194ae0c845e34cb982b213e45e54a6386660b745b284f10a2a18ec16b86e922c2139c23a8ff28f3f0e2c194879f110d0de644386790aae05641998ff306f231dc0b28cb90aae3fcc33c815916361adc523c30b09bd1ec6177832486f30ccc16e8b650aae0e8c1c883788f3f056488491150cc60ccc3cf90f718ee18ec0a78a468f3f0ccc16e85fd0e66053c33d81592212298c8bb8ba7227e33743d8879f052e387e2588c1f86161372531d109222a18ec523c6e917ce302466e8c3e8717056470f8b0f183e221c2e283290cc60ccc16e918f0d3a43dc31d86e90716291c5e191931821291e8ce8a6287171a7431d86e90716468c8d2438ba33a0e2c52383e714ad3fa628b82d69c3f221c6af868d0d16307c2e285cb0652056419982dd1fd2053c70f91349fd33fa47bcc6a922ee2e9c89f85f519ba145454086e91ef13fa634e8663234213e431d86e91fd22a348d2c4f919ba29aa7f4c66305a2468c5a88a211fd22e2a8d1c69d09f22004355863b0dd20c8466e8c04a343198c87f8a5f233b2fbc34e88010d560c845f150ff89e22f2a60fd0ff21ee0ca4331815917ce307c8c7c14f0666387c4438159226943fe1948159110e357c3468be70d16172c87f513586660b748218ff3221700b40188484a1ff0b445428b4b14322e147f4c2bf097e408260fd11509f218ec3748c3f09f233746044329984a0ca460e8159183e2f5263bc2dd0cf6410c606c0311819307e3318bf7175a11e463b4b8f8ce6306a194cc25066617f45c7832905ba1cca194c3a3110e2e3c3318c1f183a1a74892861f10261714687839106520cec6508c1a9ebb143c2fe839707462d7c8854cb9871a12125c7cc1f171e3074331918f224a18ec374814f17ee309423c851909cd307e87f8b8e97af13ec27c8aaa96f302e42954aff8c3e204c3684ac188820fda558c04b031d221e5bc8159161e221c5c08a2715822b3c0ac8ab115712b060ac888715822b145bc8ab515b22e0423c914d15d12b065bc888702b22e045eb887502b22c3c5608aff144e3fa45554ac182b22bfc5604bd782b22c3c55d8a27156321d44da488796f2221c6078ab117ae307c23c866309662ebc6138c778a32432a60fc4b3183d286e54382dd064e0cec895862d14360b9a5ebcab102b22c3c5298f72943707f450d4ab182b22c3c8a8866314a618ec3748bd717d2349c5cb488796f22ac40ac8b0f226a32e47ae84c1226a198c0ac8b0f18121a7463b8886a307079c8a14f5d82b22f2a65cd18f02b22f1433189b495632de47ae8ab115ff056458790f709823dca4dac67113692ac616e8159161e1a7c331918b0c761ba48ce8479066632e41f390bb029e440c11f8aff0c5218dc19990430036198c308922d0d0643e42d6810f15621cca65cd18317610c8665c86050aaa0c828cecc2102b22c3c8c59183896e3cea7aecf5d171e056452e869f0cc62c3c19991831fd30f9c7f4518385ba1a7c3318beb0cda145431d87430dd20cec193814f0b193d760ac8b94971f05645ea4b0f9eba2e3a204c479089a102414b83e70f3a460c58747a1897e1026226848b08121b343d05197897e3dca52ed1970bf617cc52e5197972617d452350c9a192465a8ccca271ee52ac63619194944f289c5588a2aa32f11e43905195831e037c04e519388f242ea8c8c01b00620ea28c7c69f0d3a2fd25c7cb8f09f613c45c64b8f971e13d45e24c778c563342399ce1f0e6614725b0c6670aae31da5aacb5509f62d8288ac69d222923b6476870505ce18cc316888699bb11e466e518ba31617cc2fa8a4aa3172eac2fd8a72a31318cc17351618ab615648b0510b8666387c2fe851d0722442c8b0517797ce17d452f51638d3e1a745e450ff89e62fda70fc6570ab6410a194c333064e0ca400f82e322ed338615f835a96bf01f404180b1017e3382102c05d0409007e03f801f22c52a9e5af84b309762a9a1bccc0d22c200842428378981b00b42428c0c9b8b0b9419243798cce30341bc90ff00c2030c30d85aa96bf387c6e28b5e96f317f45bc839707460e4419982dd0f5a2d941788fed0cfa45dc2ea81f4a2ef45dc8b04e1f97ae12f45b04b798dbe357a5b2c07f0052410a5afc4b516f12a9e25c8b6482b30e7c1cd8aa708d243dc5af852302b22b5a553c39f07362d7c56b8aa71c3d460e57585151595424e0df8cc5031d3f0e32e861e954f12e425d8aa69c3f45945598acd15ce2a941f3844d1c3d05668bf8fc3212619e40ac509395662b345738aa507ce424a8bfc5170a262b427e1cab3159a2b9c5778ae50a263f0a8bdd0f715662b345738f2315dd45de0618258a2e7)) (q (ReplayFast.packedGroup 6 0x2a7416047a18f4e42cc23d8519095a44ac091928a853702b456a80ad14520a6c4d7866d0f42270a4fdc519102926be0568ada853702b41378ad8815b02b425d829a91f318e427348698cbe0b06101886885370b0414d80ad02b223e2378c5f90de123e6278869f0dc243c2423c479102b1fc43f787af21662c4427347a18aa617c450d42c1815a12ec14d80ad0cbe0b0451585f909e21a7c47c8aea8e3719b464142c1853617c4278865f228d0a6e14d80ad02b21b845668c1109761eb41788fed0cfa0b045348c03040615442d78d712182159a160c66d0aa604e41608ab70406145c6578a66858316bc4fd42bb8b16211c40a429b815a2b34608866d053629a42f885530f410a6e05684bb053613ec56682030bf23044056866d167a1a1487487f10fde1fe491685bb0eae45ac85987a70dd6447c17382bb058218e46048c070cda145c2c584ab1c1a0d0c02d8609068e14f214dcacd040617e4608869b015a197c308871b1e760a6c74647a1827226ba390cded05351bc632f82030c221a5638d911b21b60b9a056ca4f09e21a7c1378b650cbe0ccc05686111002448c34a85150de2053c8af8721040618d480546f18cbe0ccc193833b1d0d1a561378a4f066602b4278869f0bda2d9434a814f04de13c434f8b650cbe454a34ac50d0cbe0ccc8818a8f047e1a443788695010a3472056c4f10d3e2d9432f8ae9145e154c3d086e9214e02b4578432989760ca2527c26f181d286e2de8f648bdb09bc0ac8c3104de308c1378b650cbe45441998a1b151e2a1c5368553015a17b250dc2dd04de2d9432f9151169a13e440091230d221c1430f88130666293c6208ae91816145466e814f1435293e1378b4d16ca310c32f915109f2200430986cb22462e740a78cdd149e2b3a5cec26f169a310c5b291510cbe13e4199861f10260c9c19d858a96cb17e42f88a86969b09bc5f64b3f82b2305259bc26f18612cc606d829522b12b261378c22956f1a048608d0a952f33e4247426f84de056460a826f152e3072551c2dd20ea1a4a54ecf5317b1093633a847b0a3209348954a9784de42e419d8bf7184a2b5c53a82030cea14648958f29102529565fb84f317a927e64f184f513f129366878c2484e3080c138426f9e9a09ba355c50d0d5528e662a912a8d571f543258bce84e33d14518426f82b209c41378b9d149a44543558a39152e198c56f4a39976e30bc571847b0a26198c86546ab9802145c33a8ac90cc62a8a137c15904e22a745269115066628e452a826f09e2197c54b426f89e2197c88a8801224609bc6938a8884df13c432f91151002448c34886f10d562bac101858d029e0b748818a1d047e0afc1374a55949a13c452a865f222a293454bc61f102644f2056c4f11002448c30f88130cea162c2c68b3701592956278865f222a184c3658ab7177e2954527c203053528e632f91150666293c5988a971e4628e254bc4f10cbe0ccc791861f0d22200454b88130e0a448c101858b0b1a0cec0a79133064d2cc628a84f10cbe2cc42a9867508f61d0c8aa90c7166f0cec0a782d9064d2a760ac8271182229345b24a4f966e2cfc5278b4c84e3056413886e1a1ea17d42f88a7a84e309c40a7911502b22a745e3851717fe19d42c686e9102e1b848954bc79802163427886e90c76198c5714a9d84e2053c88a865f153a2d94278915296cb29ac5668c090406154c85c833b0b16204c3e5856a9597317c29c4aa39e5642e254ec2710cbe053c5b291151002448c480c58d182109c60ac8271154605641388c3315be198c28b90b906762b4474e427182b22a74199850f0cca2f1c56582dd0cf60c2c85c910312020cec11f811d099e063c26e80850b5a09c45428d670f9242cc2c54acb8cbe0ccc33282dd0cf60c2c85c89010676133c56584dd0b5a359c3e490b322e52f1e5e38aee979f0474267849a978f0ccc287866505ba19ec1859103120208fc08e84cf031e137404285ad04e22a325b2c4f118212b462788bfe959744545658c5909e21bda554c60515012a8e87a85f514f52a7e18584a6953b17c487a48238d3a3ef2138c203104609c437887d2953313e487f4a639bda342a231c69f0d3a2ff222dc45b08c5293e23d914c949b293452749018d46410c881802d006212140f948878cbe3a62434d0fb05352176028820a8f431a747c644098d0a42d436943298ce22172190c65d120105660ac832115ad056619483970642056456183330cc245ea1c5c44107f10ca6443832102b20e2c20485c5064205641948d5f0d162b5c5618aef15ce0b4412d8d03154a12fc81e8a2d15320afc4e2440986422b5c190815915860ca488a8321159a13e423c8409097e122c3cd91230f42145466e82d7029e3d723d0cba71ee5102627c8661064221a45128aa915463d742fa8515029e4322194c32906421024557479fa246139a204c15906520c84555832906422ab40ac8b0f06520c8420484bf233110261908a9c86530c840ac833315ae0ffc5138b0f222a1e7c1ff8b0f15860ffc513840906522a8a3cfcab9153e198425f8f310c750e2e36d8d5f15ae2acc5138b0f07162a945618409897e10221c5cb0f15a22ae454f844d06f312fc28b912f221d0ca61f3866108f217b43d08aa88643221c1908d4f110e0c8419481590db6357c58785cb0b8a0ccc87b8663222a) (q (ReplayFast.packedGroup 6 0x54011839b120a214410882011f7e128479f4013925a12b406280c10a5623cc34d806100be014c28b867505ae377c8448ff91ed23c14707881f006e129407988e509e214e43df87bd0f5e42cc0ee90a70b1a162c1bf8013042919ae28b84f90a7226543df457f89f23c0a256ce33018a0304295813d1bb5004633d857f21ce004432584ac8a7b373c60044ad8962272c47b434188ee12ac4ca87a8802300441a084ad05ae22dc266834105ae0044030805f095a24c447988d1115e0cec0a482fa895b0314060852b05ae24c4479864b00c224448448ff911a21b4440b86eb1ac6272c41643418cf6004477888f2802338cc008433d89f6187a008c8f30afe227c33586850ff61c341a0835d0cd61a143fc86eb1ac614f43f787a711d211ec19484ad03261774418871d067a00421a0c66b0d0a14f433e87ef21661c6c1a183411062236433988dc90631a143fc86eb0fde1e9c3f887af09e211ec19490a70a6e12b403b8427195914f63fd870d0ff21bac29e80db06c1183619983268aff3d34719886f1e4638ec335867d15220cec1a78b150e3619744698915112a11dc41882db0f361b9430687a70ff2330c2bf86809c770314060852b0c9602cc02f805d0042005471d83b9099a0e547b48e9b1396026c0b48efd1f0a00d406887169c7738ec38d833b15213d367918f47897623ca4e5c50d13953d169258f289523018402f8a909e57054c2c64f2985b60c6276ac4fb0bee17b243dc4cd106323cc46987b502220704418486f91e60314060852b10f6145c437830720a121be479887b0a2e0314060852b1e4612ec437806100be3d1c1838ed490df2c8433e886e96431644590491188ee13e40308ff921121b440ed88128da319ac36885910cfa2442791c67b124d3c3628b88b89de3145c4984143a1f6050a76ac0611fae12a47ef4ec780c2017c32b864906013a7672e85911cf11bd637a86809d331fc44cac79d063d23de01288d1096623da4c4c99513110dde069837698ef17fc63b4b158d362c52732c6631cc93a3633d86d906163522738c057235132f665e8e709947328c9124cbd8d4a09ac65e91109ce3187c308876f223644141b04e4f859a0b2c0664e3589ea184270fc76b050137b608892249b4313fc8874d7181da47da008d18700211046208911d2449359e26485869ac713f429c4d43987a17cc5e0480f901e358a698c28b05120b2c12f437989f20de268ec12706010436325864d0219007e199807f010202ec05e87c5003d027606e809c965f459483d4b2d965a2cbc27f8b388ab314742ac83a89a1f195c32482fe9a1711e42474b5596aa13e427f8b58997319f42d3411b85ca046a657c4fb0bd9320e286811d22b9046e856811b006531de2ad82070a3907d60fa825e8607145c1814c5f9f6a3bac133900e965b13cc27a8b2c814f0f94053834a98b30b6c42e4bcf83fa2f3a58ac69f0d422c52586cc59161a13d457e4c5989e213ec57d4c558c5a44aa626c07f0102440a620c33f19c12ec68008d431f2d2e1e5c38bd909fe2ec2616c0831859302e60590051dbe099c7d34c0b9816098c1348ed498173b1c1328f9a90bb0cfc18c483587ca023c605838087b702c405e82ce814f20d4053826507b507a60f4885c901300b44044c2d870600ca610c2ad04bd302e3738e3497f3146428b8bf8980f39fc810822f1fb92e063318b8098070ac41134c01867e0d725fed1290b1d2f3e6708c6d0b1d2d3682290690d9e41b208dcb4d02360594099810c978f19f45b8865a978b00dc0344ae995d2393c6d08f8a977f07f42c74bb7816e02d41ab4baba11a382c84f4ba5877a0f2c73c4b7185be2e9253bc06101862b22537ca770a2629ba574cb7115d12e961708032973b0acc11344098cda1022122c66d04892bae28b8aea86370cfc895925106352e1e27c84fb17312dc611a82291cb92d967419025045e3f825a6c50d215a00cc08d849a967f063c0d9914a966f025c6904b118cb20bf218bc33f062d2bae28c8bc495d33f346d08e708207142470041018202040c32d4add83460d5a55bcab71f9a08cc7384ad59a1a05aa568c4f51d0d2b2602f80c106ae0bea55bc2310476397254ec65d096e34c2547cc4d1c192a1e7dc8ffa94e712f45524a69897a2e2a533c66d1019293e25b8be6945712f45c34a1b9e1a0b9a504c269011126c62d88c368f4319d43d049af8b7616f44ee4869839202b242fc5bd13ad1ece545820315d91e7e3cf88008bcf19e436c84d10b92138a232c46509e613d45cb4465979a13fc5d2445d838602b2137c46508ba03320acc4bd04dd02b60568159167d09be1ca8b7082b302b413781590bce30b425d87b309e22ff23d9c15904de02b42f38c2d0ce22b7423186e11de1179e0ac86e10bce1a740568ad10bdb197442f45e782b22cdc056c2dd015913a62f387b309d10a6e27a8baa815b02b414d8c1c8583438c2b3429b8bda0a6c05685f10aa621a43368139136217b414d8869015a40bc336829b040617c487485bb0aa604e405682c10cbe11ec28c90cb13c60e545bb4869815a30921b9c55d06e517b60568ac885830a6c05682c114e6080c2fc85ed184219b487485bd14110b062a985f10bda0a6c05682c10cda04e44d78a1b09e626c42f8869d10d1286e2f88553205126be09c89ee858317c434e865f14ee) (ReplayFast.packedGroup 6 0x151a41dc005109e16dc48748398ce22a7241bc69b0d3a24923c6c6a10d3a22323c5c4b70976232a3c4c087022205ea394c241010601f4040807f010e3b4c75b83e702a62232379c6f3117e13c445e46f389ea13ec46b43db8056009c2424313853239c2167c601219d083e27e8766800b001405e80b11256083c1ed82cf05aa345a167c84f041e02c405e82cf047208ec02a808300fa01cc00b8081005201fc10583131f3e3e947b88fa31d863e5411382f305de10bc1bf83c501a215f479b8fa1076e064c14c86f287b719ec2d686bb148d0c4e05e80b1002e00a4167820b02b9083e2d68d4e82bb08cc11d82391f11001618983db02ba24ac74685ad041e353c05f80bd0c3202ec05880050a5a143c0e9452d8bfa1ca2002c029017a089c05f80b108de243c002852d1ccd1ca61cb8b5e8b530b746264005810216a4041878d00fa01fc2c18581000a3dda2d4c5a90b0616047e445a9a02616147e5452d8b0a3a3a24cc08100fe0b7419543db817a02c42d682d51a9e24aa189c15d0b5a084e622854682bb05742d6892b041f19ec058801700e2135c60f415d82ba02f405d85ad041e084c48989191116353c1ab889d067e02f400b8029044e21241088e5f045a3942109c20f02ba0f6c2d68585042616cc42980bd017600a46a78357044e215441d83131cbd084e05e80bb0052241c48488891a9e0d5c44d833f044e397a107c15d07b602f400b8081005201fc16e832b0426083c2c2849910b221141138e4889330f6c2c280170052084c0ae85b3017a00a41138839106e080c724420f802e00a4040807f05ba0cac10987ad017a02c447e887110b6080c1138849059e3724724415d8a5a05741ed8083188a248410784a91d25083e10785e309523a82107c08119f10576296815d041e02fc05e85ad0cfa0be42d4415d8afa0f6c041807d0056005c03f8e371c4a390c71e84e1086a065c1bf883d07da1e243c591d70e520edc0ae849d077238b47208499075920f672180831c7a01fc71b84e100fa38942028e3f11ce02fc058802b002e0ffc1d585e708dd083e4958679017e02f405d80b100fa005c040802900fe16b46a78feb0616137c35b86bb0db2186c29582d5050e083c4308e691cda39bc367887c8627005c0148211010201fc19f889b10ce0c4c41e487d802e00a4108808100fe242444b885510fa0c4e1008e450626392a67cc4a91cd9218603e808105022184490824111210f6e1ed892a8a5b02fc05d852c87b701f405e80b1002e020401485ad1a9e084472983db195b0b5414043db80fa38a40408e6b04ce0f6c41b82371ce5311605f80bd0c352c1e2fe8b0697eb1a742f985030c3d2f4635488d98b7a23624aec4fb0a062572590c44307ed0a6e86e829b17e9026e14480e10135268633389a095c3324c5708e089623488c3934ae1877e379a569c13305fd2b263e586379b0618dc2b44a9181b2035c6cb4a71a4d21692514cbdf040227d23e6c0690f9a1c024e1c9c315a607fc514477d80a21df41d64a05a16e281453849a184f608324b9c63705cd24c633386650bad24b6333866917a227bc1008aba858317e4160491583ae086e148821a922310541d740dd87c2037420d8806920b199c3328ae10222268247bc55119e523be075828a904717c441140dd81c603741f048e98cfa0c12274c4e907ce17ac31a8dcc89d317cc1f384f509d1239633483390fc10b0610182c091bb094c195477980361de246cc2010581234e2ff851c907f234c41f8e5691a7234c117822b1f51234e7c882351fa500167f38fef1f9e001476648d18326065c7b648b98d661abc1418834916f00c4014802300360ccc6e2409d8a2a3832020c041013922be3d384aa912b11ec683487b84d2034c88348798c962c42437c0d100d52146157825e90631984280861e8f1b1e347f285811fe11e362c2858320fd16be2d7878d143d20b650889c7040626e240fc1fd03fe2b822d7c81f141e16bc50a481f8b6e16f4614478d986216cc61b45bf8b7e30c23a3c02b0755095e0f9825686931dd41a4473f86fe10bc1db471d806a01a2368c0190da11c6e03c80771d6d1b4601783aa8cd725cc4b6851512d5152e2ab85c50a391346073924c895b0aa426d854a858312b431482c0895b439434144a5822214046c844338a2631121f8c05104250fbe111820a857712ec15d43cd8cba140c477436f80a230b21b2c6d909a2138a16bc4b71d32280a124c5910b06414a0c6ca19031717cc4f3400b833e01fc07691b6800f06340c540058bc60a54219840500160994003800507de09243a3878c8017101413285e3052a036c219800b011a1c0c39f870f0496054c1f8429d834645d20d6c0550359087e08281aa842b0dbc1b286c883bb3d143b740c5a44a004e67c87b48023035c035400190e6004400981dd02920002029c4f9063d000625880c511e61c8c3f8879d0002014c43d88b880a71c8c3f790b300c2017c02940c58186018402f80c51591077600988f30002077416b84d71e1907762588931116e133433588d0818b0b741804053879a162a009c4ad018a030429588f300c2017c496869b00261974336805314061fbc85985170b1642247fc8f691e0a0a742528b2101e6066490581dd043d014e7a3801391e624b406280c10a56004c28b82d7116e21e425988d100be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8940c981b10e4a1e0c79f84a90942428c0728c9883633cf42cf83d7008622740f2805d0bba08442508e171e8e3e1a0c9cf3d0b3e08942be813b07ae0ee4021889d03ca01746f4908b1e4a03940a28211071a0e5c7a28f471f062c840c985dd0e4a1e0c079908b00ba127c8468445036206944058f4301aa3bda7a3c38d00fe355c0858bc69e8b19f409180811d260bfc3c7849f21193d0e79f901120ee41f421383129e7f10a448184a1212d3cf62a381609e6f010c108416180860582633c33118cd3cc63eb80cb1da1012602482109e4713ec8044f21a15e308c2598bec9e233054786c51718653c166128c4315de2dbc5f74a4d949a3072781ce99130213f45d64efd8b8e151a3a6c0770e993bd605a80c908e12b6e28c8ada9833146460c47a38cd21e8a518c32f0649272613889c903fe08045184249a0e609247f04ef19e22140427f89829dc30b4480f4ed980a20582768c0ef08e138a67148c429d9b01e403a8ed09d93110c1fc41dd829e0772761c3970ba9208e32f882286330cfc18c411381ca044a3a3c0170e8d3ade33785b70d053aae2e388409d532f9c2f98b949d4f08dc36a41dd83ba0d72752c07d05013a8e1ae924702d53a862f98ab298ab2c7c2f98b0280430054010805d18a923e610088f88633054c27b83189d372e44158861498ab04840a6478781a21e1a42ec33f18aa217257ecafd09fa256274cc4fb0a06267274bd0b31941383632b8e0c94c70b6c1008a6299bf14040888cde9d270b846ab4e8f961639ce4b08111152539be4cf8adf17ba3c7c618464d8cae1934329865903e6247442885a49cdb425484d8efd1d36304e202888a97f311ec28c84aa823f2fe460941198232047c0194e41896a39026b4c2e11ad139ae27c8fba9cd319d47a1489589ea225245cc6a311710db61e5836c9a970c2c6a540a7a30a029a733c07d22d11c76068871c90df00d4437429d854e0a7200fc02b003d15ee33f857a8e3701d438d41a7834e459a4dac6611369188e34f86229a630cd46984a638be2298a476c66311d92cc62168b309cbf198477a4e5b8be23f0272cc6711e79149628085249007035c40148358d4620d200fc017003d33762798cdc9caf0b7c8474b6f8a023c825b4cb6f0a2e2da2729c0df100d05fe06f817e91970a9464d436d807208e4465436386c60db43644e51855e236a30ac64b0c29392e72580ac9c9b133c54f4e4b8c0235da724d2370e4531a623a8c69172139162e48d509c870c2c7194e4189f23cc271fcccd064938f611181f696fb19745be4e3b8c022732701c6671c0538de27f82d69c6717248894e2d8b8a353a0bbc1110a0205da714cc370c0a30f270cc07500aa034470c4e25887e11c243dc22910f5383e0fe81ff15bd383617f8301056207ba6efc5051c01290e3308a429bb7197491e4dcf8402159e33186130d221b2c38289730acd34366868a029b9b2b642d24dc989761c8a661c33f0b15286e27d9038836306c40aa48f985b6286a2cbc6771986165a18cd1411026492c3d788f906313716042826517613646016803123222c1c1d64d738dba35ca07bc43101ed32a60648ca89b0702c405d81d2996f18443178564991b03fc0b44acb8a2a2b2a272c539191a13924d8c4f10a2a32dc27345bb97f2309a24bc497136216ec2da8c28936326c46184569840215a4175422d845a3ffc7e2822b1d4508b61168e6704723e4a6b4ca790f5a0d3c0828ccd0609352e26b867b09b9344e09482dd1a95341e31790c28ad3344c2b44cf985e223a25d9c08300c20acc5d94c998106110464c47f58fea3b8476482631db1336e35b86c506f532765d185f717fd31fe5fb85171821305e60d851518712e46325865905fd24b6030892c8c1f0dfc30749fb88f627ea5b2c60101591f8619986a30cd21f8259bc601166d2b6632b864905f91c46215819d0e212ade15a8c9c882b105487547f58fea401c1338fa88feb09a41328f9c892f125c3fa8b88953b012c6164a4791fa28a607082771929150e2a1884c925b079446b46ff80660e3410842c5807208d403586ff0ea60b120f7c1ef044d24661e28436922303bc48c48fd9d5223f475289111d4d213622090ec835b21340d6492584be35ec12c49219af60bc41964919855247da489c1f304bd244625081491d55243e0cc8298921303ac0ba490780c20bdc32d874f020e42b4242490386fe0eda162c28f04c60b1214cc0790532477247ec1311d4d235e3a78c7e9197036403548bf81b6116245ed0af143d06a619881a8913b199c0b0431380f20c4a44dce211bce16446b2489780a20eba445c0d119b5011e023812090fb012c333866910f92226027812090fb0e0c488416f8cce19a400d816e8f9b03641e487cc90cf1994334887d10ce12cc25d8ac490cf21f43328867125921f6333866510fa24b425b8c170402283243ec6670cca19a425984bb145121c643885830b0a37aa438cd690b023552433c4b715b1115668a845490c33334665828883530cac0d48324907f2adc5b2422d845a08cc72c415d907e219c0ae8861107e219c0ae8e4c90cf20fc11b8239045a396a430c2311c91216e33d8a4690b30c2c17d485581ce214e022807087e30eb401883f09093006c422c031075920ee74b83c52105084e28085031721001600289030b5a084c41d483d8c36) (ReplayFast.packedGroup 6 0x41b7480b800224423f9c001178d1f1600089ce8f3f00047274797800235c2005c0010015046e000811a8f1f0004616426f800209ba3c5c00116e1116e000845a85cb0004172477b80022c1a3b8c0011aad146e000851a8edb000464d47538002202a0dbc001036d019600080648e4b00043c740cd80020332233c00108cd00ce00080328e33000485646ff9b9e277237ac5f11709185e08880c486b70d6c11f82b71ab51776668862b2081170e3008c4e8aa3012c30b44cd8c02025c14442058baa14720e3c69f16d9050e27b879e818703ac54140b381de49a2030c6270c621bd202ed04f1fba16448364023845231ba00ac51720d1000600081cf002900862ff88e4802b212c01180150042071c10881430616030c059806100ba0b542e7815c838f008418589270286242c459884b10e63adc3f8879d0eae0e6c1cb88cd118213fc48681111052070c47984c1063d050e459867d0286171c6ce414380420c2c4258873119223fc46c892682071a7c71a40c18672025c300828a80bf0ce42ff8102804b17dc2a881428043227c2ee802100be00940e3405f9166030405984cd040a04740e940218bba19c402f88b309a6070c030802105f6227c45985c301860304030805f06760d5c1ae8f2f0ee248b41cd85af0d05071e030805f05f60cec0e345dd924e170e030805f0c2a3b1c7f98a768b7f3eac2c88fb68b3f14142a6446b846a398a22cc04f156110b67f687f2884b397c17486330c723122204c10b23290d1e33d8e4c8627039442942c78ab6079428e429d897612dc52c428f880a1c9a146ca05138509ee8bf8adb158d077e0d18dc0838b146444a41a3834626bc5bf85c1141d068e5c485bf143d067e1318ec483270eb41d485fd1081015e02b8112832301d403d8ebc82cf054c1264161896e2fba0adca8d057e2d4209dc331064904d66158bff112a2ed2086c2bf15150236213840508a6345404640a38322263a037c6af248a0a1a02bc3d9026a00141eb83b90086079402e819f00de077c666822718062e746a580c701960a342d783f7071a0e5c1cd8d5716e2051409d82ff02b604340bf80a304f603c40b083131eae059c0cc80571ce2035476f416784f60d1c8154161851e45c2051c1e5180633340218c67041501be0cf83d9026a00140f2804300ba05841c6839716e2082c037827908d605fc112867d038a068c0e087c480df05140b380a308b2079402e83d9026a00140b08043085a0e345b8859f0cfa067c03790d7113a0bfc3c78db91e8e064c14e902d095240da0b3c0a308b2010c0f2805d21ae0f6409a800500de10b40b0838d16e2082c2bc859f113a0adc14392451e8e064c112800503ca2494177878f02ce41320c8c5df0157140c5ca40a388b20f646a58161073601740f283d7026a0014037819f0cfa010c216838d1aae2dc45c0820b01e215e41cb85630b3e180c2be83b9113a07e40a2813b03220bfc19d878f156e068c212829d050e214453c80a30156350c62184651d0e303a055c0ab16a22cb416340ab8b86102479084b70155170e5778bef096e3242163c40905ae3c84055c1c3131d028e143885114f209845c0860302e2074c29785dd0156028c1638f4b203612a481142c7a22a22fc3ca87970e321d4c2e182c70ce20d743b6870d21661b4c5438bc3187e17cc34845dd8bba22fc3ca919f24163ccc77f81731d5d0a7629f829c8bbb3d2c81084a1203516864ba89830bbe26d222cc3d902c201740f290d707ae04d4002806f033e19f4021842d071a2dc410586bb0d8e0ce419a814508b1127e4d285f31301116617f878f0a9a068c0e9442d83ca151c10843479eae015c822431380f201ec80a40578332015c06d83471dce101482c428f83863c8213dc429085a109c83f415b87b2056c086419f87b204d400281e50086017410881271aad064e86b812f028a3d520adc15b07ae435c0a28f5520c212848264191833e0e5c0bf867d0a8e3d1c17f8bb3015246120c2cb4510be2d3a0adc135000a0794021805d030904d686b819302b604d47b34185820a1bfa09ad0d7026a41920adc04303ca084422c81e5173a167c2be85a1030a09ec1dc813b03260c4c2148043113a01741cb8191010249147a389071e0e3d8c7a88f351206036c3bd91f102b63ad413c804082b700ec0b9815a832311640c880bf1b4906461c6845903ca2e742cf818504f6064c1898043113a01746ab819105f2041c0478bc683232e742cf857d0852016c1dc8cfd1ec63d447a48f4700f6240c06d828f1e6a475c8ee819102aa234222cc27b03260f5c02181e500ba3cf46668227017a08446a5839b1aae049c7b58f631ede3d242f18a4f187909ee13d845887ef0e0c1fb4459870607940218f3d044e032c10883f7872e0fda13dcec9072e05820c2c1e50086332c1088f3d071a0e5c590804307ae064c22c81e504220e6c1cb838d01ce06146658f3d0b3e352c13d82a5113a01742a08375039e0dac09780a917223ad47b18bc7080a1e2c4624459825e3daa189cf61026a414a0d8c42d08b1064e1eb90d703264274250908483270f5c0f2804300ba064c0ef8ccd044e300c5ce80bd0422355c07881b1212240cc8089077085a036c0cc8312836306c490584a1033241e20d8c429233e128402b903b202e41e406d890e83270f5c1dc805d0afa)) (q (ReplayFast.packedGroup 6 0x2f2a3cbc6850fe21e7414b848b09fe2e8a1a6c2bb0b8201045b184b7094a070c4b842bb8576057c0a183971432062c40c834c8f130b7c45942bb800a0aec0a187890b5a19f44ec804109a606ec2a38d9907c20acc3cb42bb80820aec0e1916f13e6129449e4789828616b442085fd0bde155c469804103861eec3c48819896e27ca3ddc875137e20e44e047898f121eec4ef850312691eee25284ff12651e26190883313d627dc4dd878912810d361a689c485770aec26189f28a4b16b442086c50d5e155c469867d0cce00141ce838d0fe61e2c1948771024e25a40858e9b17220bc488181cf15b90d364f38a2113e613fc79d40418082050c0af839b00820d343dd81430082057c1cb89ef069a286434e818b0a491eee2db8c3905ae2f8a321c69d143918ae05b88068b6b089c15282828a4b0c84315434d869a16dc5f184f918350d3650584f913e50b4e85489b683b702dc065846e82bf057c4ee85b71705057e2e085b5142901060a1815f0736050c0af90af000a0e741c683970aae19f433385ad03b60f5c4ec8d990a3a234c11182250f7617bc357825900821fcc6058b0f222a11d46688a5e84f712dc48841db8286076c2d6867d1b31076e0a1815f072e155c333839d000a0e341118b0f0a4600cc09385ad0a8e0d3430187f308ea09ec46981f903b62c3c88a82d311da334456142d3987e17cc5e1427b8286057c1ce82230416050c0af85570b5a0e5c587851d0bde44540c4c6712081057e0a185570cfa00142d682d318ee234c0af8393073e169c558805707f620620afc67f09b22a9c16981430b5a155c46982090bfe19f4333827b0722057c6cc833900ae0ff43ee82f70312070436f8e0284f719fc26c8aa7028616b42ab82d311a608240fc916f18ee2a7433e8667000a169c01983a90f16015c4e183fd060e1fcc36f84750c8626242a383c70c0609ec46081db0a4a2d9a337c5570cfa00142d6851d0d5e0e941c9903112d90b4e16981430af22a3217bc2ed05ee0532169c143151a17f42f78a9d0cfe199c2d6883d019602e41698853198a28fc0188393070a31ec12c8aa709b22c541e38c0b147a2d543374a3f82862a342fe85ad107a02e4662885301960b4c3578a9d0aae19f433f80050b4e088c1788ab1154e13646058ab7088611141e38a3f148a145c7364ab7828616b42a34ab18aae0e944b6483d828616b42ab867d0b4e089441e42c78cfa0b1c6cc4a8d828616b4420855700a219f4546820a953b050c2d68a9d156216b454e8d8495630e5c2378c730a8d2a7621f8546952f04646b34a8d858e169a337c47719a118ae820862b0cde33445f24a83800a1dc24f7c4b7097627ba2adc55b044e2b6253bcbc90be62e3252cc6bb1c7d27be5e985b713dd293e094835505f5115e22b8db486a30c1c1a8812905f5290e09387c4940b12ec58449d980ae36624e7c4bb17b1270e093830100ae0ff4483c101029909168c584c114b9076e50182450fe2076c575434d869a0fa4254840e8e833c4c143466b8cae19aa0f4c65703d119ae324866a83d307a428e411382260532335c30105fe0b1c601415f80a2155c33e80050b5a19ac1c985a70f16088c4b680330e3204643ba815e8cd701442ab867d0cce00142d6919107522c6c26c8aa71b32015c1fe8b610e82241c176814c819302e406481d284f7262433f8aa704f624343358f1f16cd25f627f897c937b044452149b5972207ba4d7cc1917e526b625d8b74930f13d44c34983816a2de24bac2dd069e29e43d68dab19f1029e6fa80a692db19a438c87f2924f26544094921829204cc1804911897627ba40cc08f05de05422dec50b0b7a126c1c781188b7b0e8438c43198abe19542ae8119093501261418049050d0aee25b89d8828719fc2d78819039e19fc15d8185103216f432e81c3127a27fc23d84f71442146418c89d105ba24844b689110285248619d8e87122317c450c48198cfe068c15d85bd14160aec25d86710d0a1fc43ce85bd103227cc1ca89ff13ce1a7c76a48198976014a15dc67f0b5e0aec0e7867f0346249c4cf8c33168a25d45ff851906322c6416e847b10320cec4b6891102871a6c32e8143029e248240cc51922821d7e3af881892eb267c33f8bdd096e1404737416789ee059a4b6c2dd0cfa03ec349496b8cfa0a9c1548dcc92d30b8468e46d58b1e31b436a492783860aea40ac51908f612dc27988150e4524967538d0c85770aec60a4329844632e215dcadf141e249415d8dc916321fc416d875705ce44c40fc8a7b065207045a243299b921fec3868b190d4223345da85e5195d0aee16e83290c1a30cc19d82ba8653053c1948bfe924b30544cf84fd09763c347244911872a1792485c51709760912481c90b120625aa487cb5b0a0625ba23cc4f308f22a5c912490d8a322da20f5c28703d6012212ec1f304b913ae6d5830482f305e427546f5954a2e245bf86f511b22772485c4f70a062d5a481c4f512d123fe05b90e091e7143424d8483167d23967a58f39046a38e246bc9bd040626b2468c78b060123366fc80c0899b0ce426641d983b20a0a465c4bb16e5232632a85aa918339244b648bf8ce2376a04fc0e1013d000600088ca8233000408c48b380023a4a44fc001193121ce0008d9086e700041b9485f800246ea425c001153920a600088d686df) (q (ReplayFast.packedGroup 6 0x40c5254b7398220a5c5f74b718be630fa5b4c14f21251bde37b8ac296cf044448bccfb122e1a025accf0322d92d5e7d88e7f046a40824eac6a113a92c4625e89028f7712ec3dd4a33946617ec5ab478796221e1a550c76b0fda0a02209c29f08252976363828a8f7712f455045dd8cba177452e87bb1729177614b85dc96af29d42628a408bbb2e8c2ee8a6a96ab2f8c1d98b6296a3333411081d889d713ac6bd462b9a6218ac12f4b3f83861b7a57ec2231c7a3cb443c812913f91ec666687b08987130c14b495d92ba2bf2596cb2d146904360868a1e878f285c50c40bf817e02c403883c70ea12ce6040807d016202f465649f98a160e545af87189373076c3eb493f927e27a404389b8821b04345a74923924627e2596c5fb16052b1e5638a0e96432ee42fb8c2896133b745ef4ac78bee279a4f6d0af208127864db85fb13cd24d61cd85d4924713c427d89e091cf24d427b850113d9231613790ee912730f42f88c30905f0adc7804729924620bc4498863118a1ca44734a9994c22e5c043899083371d3c0cd4a1d896e287252bcffd09e613fc5cf4a058c522b1a4a8c9510a0213cc4cc4945928a140427b8a56928f12dc5024945928a13cc4a34a559532295247bc65f11ed2c1e06382591d3d16ee2dd8a8a960303246c249019202309257fcbef1a0a2f9a4b2c96518611b2e3098cd10d96358257dc0b701721872575c69b15fd20ee41d83cb1c163a2a4b2c5f71781026e04d828292c725944b14adb899e126c35c84a695971b642534ac78cbe3a5255dce2920e12ade4ad906e8b7717e4618411f8b76144c08f4ab183c23b4254ecf0311bd285e2f88a0e940f00bc1d648ab956222aa452c8a51cb927c654e8b848a0b14146b7487f8a4621fa458c8b10b06161482a48b19fae16047f148aba09e3c2c73f48a59fae0efc7ed487f921a41a2235c46b1be239541178fa688d73f442358f8e809f013c1d64857882e1f72412ca0713e20de450b47519162229443f8857104a1ca445543f18aee0fc2164cf8b1d96099c7e3406785921d44033498d84e6460a486c90d16d2144c5bd48fd806e00d447e47e581de1f922f1d0a52032178c84c483390662632558cab11cfa0eec73c4ab1878639824c6ce8320ca0efc829495b92b62632557c5c51aa12a766888b8a939f11345e0498d984a146463f495b8a2631fa4acce0720c518d633086130d96159431a8cd092a32f2c27b898e92773a643548a331276273c27b8b9a8b2b15543028673093a16524a6c94d0a0626324a1c9430a0613d44a34943928613dc524494f929e140c27a895a929f2bec27b8958926f24dc4a884f3129d24de28084f7157124d649b84f31269258e4b184f716712a5e33884bb11bd26f634187f1245a1f2c4de4a8d810201f46784a458c6a123a51fc08100fa0a224b2c50112c902ae35480aa947b12f45ae4a33897a12ec5ac4a1d897a2d8a1e6c5f3079927de3b587ed051525364a684f512a125562ea8c7685c7255427b8acc823304741988c4d05c604624b2c4f312c90b8e1718253220606a464649ef8a2e286a4f5c0c1018613324f1c2891c5e0a2a4efc78f166d273e27e916c938717d451d497792a6187a2eec5fb09fe177249dc93b12ed25ae152896a8363036c0d849c18cea2fe2326c6450c9926be31389ae90e700a4439477b87221dea037c6b300dd064603b8190937f198c65e487b852221ea2f4c69d0bd126f632f8cb689cb13c427249bb89e22b2a4d7c6a51a0d265e15b8dc490e7006c43944e989ea13a23acc6a10eb1263627b8aac92ff17f428e446d8c962322030c04122da01848b143c788da0f1a4bec4b722c525e64bc899709ea25fa4bcc4f70a062e824afc6a10d3a19bc660895f010e2c02204c6c30d5e196c08084088bbf08fc19545a18d6e1aec14140ab8bbe02ac2d0493b89e225e2109c93b042625f24c3c987131a13fc4bf49878a02140c5c945a18d4e177c4c385a08c871a6c32149938a06267a4c5c4bb1415262625b8bdc930b091c39f49818a2e26ba4b4c1650065250625b89ce9277084c4c54933926617cc49d492597ae2aec27f8aae922324444c984ff1309244628085031731230679189e309fa24ca459c5f5185d1d063a08282908319fc553483d81be0a1a41cc839130213d44cc48398a0613dc5d14833974a39f41e2904c8d0b0f9c12080871da5177634285dc90332e142fa8a408f2f14044de46f7852e2b32342c631091519be350869d1465170619c8e028b6b33342da45b79d1e0baa051c5df0145149608382fe8a133a845734467986a17cc5dc434d87262ac2163c4fb0dee39a215dc5090dba445a0afc3bd0681050e16e914480db17fc6b74041828601b4020839b02bd01060a1806d00820aec2bc866e857700142d68393074a0b1c0ddc719152d01b602082bb0b6e01b45f18c390b6e2b9425b8723094a1fec4d1870d03922d1c4928b1d05ba0ccc40a8c0480db050c03685ff0bfa0aec2bc81430b82010400285ad069a134c29281cf03760514168815d044a119c1f0434d96c62e2c71b8b5c80db050c15d85c100da2a945618aef072e38dc559406d828619c4020865d069a0e5c2698685096e2fbc5ca8be700da2f2a342c005028616b42ab884100a20e3433e89d9072e199c32e868507fa48b43f984750f2e2e5475487bb8206) (ReplayFast.packedGroup 6 0x292205fc0bf0283070c58840bf815a2c42051c0410002072c2ab806121ee028c58a916d0d0e1fc43ab922d05a2199c1d283930426132405f8dbd028a0ff205fc4c9028209744b6807d1816070c4a140a3808243dc88a916d08ba20e2030c0a321ee018402081c3015a05845c3866d017d05865be8940815731cc46440a3808216a2030d0f700c243dc02080a302c10186020867f015601820e5c1cb0736156c2169115161e01042c3455b885a42ba109c65d22da2c345978a49177e248a0e5c67f0002084c216855b0dbe072c28685ff067217545c641cb8cfe10b400080410ab6084c2bd86830fe219742cf8b1521ee072c30f459f8b3e02b22adc42d00822c3c42086870fe21e7488a855a8b531a1c3f8922d0f3a17722cfc01f074a0e4c4aa811a8b2b2d442da45878d0e1fc43ce855b831245b2046c0d5011910b60e1821286e32c0c27a8b12853b1a6c34e8a2a8427084c1cd829c859720e46ed429d84260a7421680410af60b2c1b8869d1622376a165c57b0d061fdc36b87f10cba156c34e8bf51bb60b2c534455b94562df425e890e885b0e6c1b1c36314790dc625e8b5a86c717cc25e8b84867b17cc5b88b8513de307214ec21307360a745e1833d10720c8219ec29d08ce2eec2aa86051cb22d7214ec0410d0e1fc432e829d187e2fd44d4429d8af6010434387ef0f4e1fdc36b829d0642140c165c9a5120631c44d1429d88ce17cc5c283b31382302212fc4bd1359084e020857b0d061fc43fb87ef0dae42cc12f82cb1d520a744c382130b2a2442165c4b704bf0b2c020916304be028c45f42cb808215ec34187f10146265212fc6a904bd0186030916d0d3e1a7443a8cf522c50a7632e897d0c3d09160659126839748b43ab80ad0cba248c337833d177e2c320c4c31f1d5100060e08000817f2c5487b8941128e0a7413d889913d900060e78001048a0e6c78b8eab0bde02fc1a78b150aae171c46981890082072a122c001073602fc2bd81cf1e2e0d3c020842d1e2e0d8a0f0c6550c9e383205fc0010736073c85780be83973c5c4a0824516f902fe1838001017e072c2ab85c71d560dc466d8efd12d6078430d41cb817e073c78b8307000201040e58587124a0b2c2ad83708b0f0c1c3d6830594f2333418241cb860e336c09983d50cd502fe0e78f170002010405f85c71d5638542f7916c817f073c0008f170082197405f81cb162a15ec34087f104be187a0e5c307065e16a43d68ccd05f6049c0e582530ee1072e15181e1121102fe0e783071e2e010432e8cdb039602fc58a857b0d021fc42c38335100e0a2a2c3d0f70c3d02fe18381cf1e2e01043d68ccd0af60bec097846b0c8602fc46f442d885a05865be8160885b12dc754437187aa234a1b1cb1511be097e7548509085a0816088849e817f3aa42848933022210b204fcb15153900060e080bf013e19fc00085ff066a0b344038853039e2a9c1b1862b10c217541a7825e8003027c00085e3146601043734001922e02fc36e809f0962335c3f281e10b3e00041b5837505f621e40958586817f070448b867f017e17fc19a828305161cec0408557074a0e4c5ca8806817f027c25889170cfe0814183866706e21b1435980be8dcf2c445be45e3897612f45bd4371813e245c0e7867f040a257c19d86e706e21d44189883486e319fc519804104b617546a987f50a460dc48758a8914de178a4afc09f0962245c33f8205060e199c66d837b0d5a02fe1d28393017e155c0a0825d12da1d4625e8750817f175428e866b017e290a102c1b9060e1a8c16e8a79040a128c5b049178cfe027c0e78aa68c5717fc166885305960a241b185d503e9124e12e834c813f070404f442d9d52245c284425f91a60c1c56c409f8c56027c21682cd100e214c12f83638bfe0cd414480810aae19f433383a507262d643c58d31123a43ac6fa81f309260d8a12fc42d0bfe0cd404f862b059a201c14482cb0cfa4644886825f14f20c1c68981688ab30404444442d92ea027e315867f013e10b42ff8335059a0b2c2ea8807074a234c63b82890c92097c0408d690f8910b631581cf008243dc7818b790f5a29e48a182f1005a0d440b443059b560bea04fc62b0cfe027c2ff8335059615642ea828910c2234c0fa86570c920d3c53c842d0609249658a90f716e9027e87b862b124a027c020867f0baa257c54ec0a322d9249631587ad2322450a1d4c67d23220ea41c28c7b10a3247442885aa906b155c33390eb106a0d340a0825c8c57070449285570cce2a742ff833505060a2c68b8807009618ac1c98b9596b2247433e8c730b552d66351825312d918ae8c883a90c560e1463d4a9d924a25d60208975162a073c87b8b5884bb0b7c71e41418cfa0bc40a088c904b924960e0867f153a1cee2ff833505061cec4924a9d839e15ec33f90f7060e01041028b1515392e36333851d0c9e1b222acc5d50096156239dc73b0c9217544694b79962a2dd62bd88de840b0cbc1a78aa319b6192410249258baa31dc315466b8cd6147239dc7ad04a617fc197834f05ba16d427543719e06256c39d436386c60dc417e4899924a07f456a433d815a22645138ad7067a2aca532d1491839292e491818d1bb5292652584fb09e2292237bc7f10f3a1bda528ca27159a040c559466f815a19bc87b865d14ea34045284a4b94ca)))) (q (q (ReplayFast.packedGroup 6 0x1040298b8916c6140450e8b668247014c5c48b8b008219b44068b8480a72a947468b770246014c5bf8b8b13ba08040f6861715f22ff42c541ed96522e2c7468b770caa048e19d812315f20b7433d805316fe22d40e3830b1d1a1a4c17f8b770266129c26e86bb0b5a0c940f6868116c616f45528b5d0bee13ec37f468196ee12cc43f46178cf60c24340913682472e2c19f8b29154a3a345bb81c10c86185a029c30b0cf63a345bb80531652070489b8643154a25c43408b630222031457c40539d1a2ddc5c585170cea014c19d867b06160cfc57c82dd0d260bfc091875f0962133c5b1847709f236ca3afc4a722762962029cb8b1d1a2ddc2c588130f3a1d7c59491370c8612c40298b628ebf2e2c7468b770cab1d7c2c5464b8cf221ba30bcb630c2e25c229ec53d1985138e3ce87570a023bca19ec6050be20cf2265c1f901350fbe0fc886c83ff19f433386a3069a0b743ee41938cfa155c1c8839f0746169c1f7819283ef25fc00041299c86138c26581f7061604a20fbc4e3041a07dc74684cf0996196432a830b15fa07fc2de831308d222aa0fbce8d099e138c26584830cb2192c18583471c661aec1898129029a08340fb41ff841a0b44291890d20463ecc0ff874683ef2a8c05682f9019207dc468474790c22d12328ca6b057e27fa271c4cb099e192c32a85c50b4e120c32c86510cd2138c35b892d0a95132e2658c451a31132e32584cb0db2131c54f44cb802e00a46c18c830d8a1aec26589f90e8d1fae07287ea90f70824103803284370b9419641d783ae21ec114821a921f160c1188a1485470a2414582a30a81146e35d86b705a207c428d828891af014402589e283ff07fc46b408380fa020c21149099cf63a042708e4681f7010407d48df808219b46ed46cb805e1b2a0fbc55f03ee460474844db8196136a46cc019140d234658381692085232e33d8aca9193391c7be83bf1ef523067718e27077e3b9245bc9591d01187621f861c914f0b8488c41cb873e072a44cc25b0a46047c55d473780821cda443c9fd1a5a0a1a437c5c509bd218650782bf14f5211e2808340849f094c1274841999a300c1924741866a0dac3a0483d98ee00cc104877a90770e9438c4741907a1d02292c5250cb506ee1c981ba906b20ec5d54807873e00023f2c5cb1a951f564e18b4a8087010c09b88d0861f143c18747d1a26e04cc42c47c98cc2198c561479987220e8c3c547978cc2198c55e47798f1e108a2b6c2d10346175c7d4435794c204444a54319872a42c20ffc20103fe289215ac201110d04a61a386b9099e19ec26e85d106321aec35686b70faa199456d8659090612042b681290f2e006c111877905fa0ad41ab8b590f321eee0df82d51ab51e5e24186590e3220a402580c38516030c144456b8cbe15aa3c0c781234e26da3c0c1ff040627123a8c69b13a917e62fc89b68e7719ec33289b505f51b9e34d8eb087130e241fd40258cbe13fc01246cb8f020eaa340c2dd069e2b4a318c4770f2d0c0e34d83028af7249c73445658af615922b5c6cb0c5e18c469a856a8af718c42bd87d08cdf11341bc466b934e140c5e04643899e44da315cc23139e2e222eecad715261a8454b45a98bf243f22cfcd0315cd161e25e88ca8af71b94735456d862605322adc253116d00ae00b802b0759126e527812915ba0bea15ac2b50b55124e0408ea48923488c437446b9d061e1c775442d9cea452a018c03119110ff65e888e687530ea427884f713390ea65fb84fd13310d8e1f38a18867b316c74b87c884bb04e407d4189800209745da825d0002264c19e8041031222fa19ec25d0002118a162c7fb053b1c3460042758cfe2624737425d808200042f2825d008219c4406897884bb19744de86290c4e33ca09cc13915bd093e2af825c848313cc423417989ee05e2109c3d913b1050606b82c4827317dc55940bf858226da04dc041017e026c0a0813511b2288209ac5f7178502fe04d80011865026e04d81410002179409a866d0d3602fc2a98139149502fe0b587f10f9602fc50c413582d61fc43d789810269026e0e181cf0002084c2f28b7d01362302109c66d0d3600044bd8ddb031300042f2414195de000433f8c630282299c57341618bae37020a0c00115bd03ee4d78a051bb502fe100856c813f1fc43e588a681372df446c895280c3131450d40018cfe00040e580610aae17fc755809f11a6026c286811d067227dc0e186df004219440a881490935026e00081cb00c2027c3338557074a0e4c59c91150bfe3aac05f804101f624ec04d85e306c62df204dc0010396018459c809f017e010434387f90dd6199c2ab83a5072644542ff90eb1d56234c33e893b22da0cf404d86b3069a1fcc12e8223092209d4055885308d6062c4f2409b93ee026c729891d167219f44f1828b049e0b546fa8c7311921fca07dcb390f1619f40dd825d0446093c9218e53014a1fcc57e8add01f502fe2ab8393074a1a8c5ac8492813f02fc0e5855700c217fc75580010082199c0a08339143a027a0a0d1910cfa278c02583a901360a0c04882d5001e08942d5409f8d0e1fc43ce809f0d52062205fc1cb00c217fc755910d0d460b7433e85570147199c0cd406180c20e6c000867f0082197487b80a3053a22fc05f81410bc6097c3dd872f161a05ac3a5922d0482) (ReplayFast.packedGroup 6 0x3f5c0048171043e00ba045c3f51fae04ac787800902e205cc7ba812f005f3d042548fdf035600bc121408987ea002201dcfdd1fb204ac7878e5d006e0fd40d88fda8013023402881b31cba00247e6803b107e022413080ce807700247e681b31cba02340288577114a1ce41308265043900260d988a5036609dc1308e5d011a01440958f0f011603d47ba807f01e63d0400480f11fb6035401d805505721c741ff84050dfa3f641c1878f1582079c7ef8fc7085603ac3ec8fe31faa06743dc408d82563c3c046808b01e60452046c08d04ef39740958f0f011603cc7a08fdb0e720f240998fdc819f099492b8fc6811b09840428055061e3254164408b811a3f740458fd7019e0ffc1c5827683673f5c0468fdd094204560978f40819f3f6c7eb8429011a3f74148812b1e1e00ec067408b811a3f747ed80d502563c3c01d80551fb2101404587070e2604540d98e5d063a0ee4429431d82563c3c01d8fdb1fba3f6420280d501161c2434b84270966114a0d9c3c9057102367ed812b1e1e00ec0a38e5d011a3f6420288a5057102360a38e5d02563c3c01d88a505720ffc7eb8383036612a4046430f9cba3e2c7e68ae914110ae638e80d10f9d04ae0958f41027e3f742508fd6851f11140664277893a3f7a0dac5231fbd06ce5608fde836310ac29987cc82eb09a43c340eb8552110c0ba40df8796014a067c0d508aa022a046c1331e81015618e808d016202e402a80b70eda3f340728e5d04ee0c3c445408d87fe01540768fdb080a0e2c7ec405580aa3f5c05c8fdf011a3f640d980b5016e02e43a98ecb01d63f3418780b5016e02e40768fdb0ea63b2c0728e5d085609dc06784550e4d02360768fdb01d63f3405a80b701721d4c76580e51cba10ac1bf8405011a0a3c381870f0a260fb2046c0b7061d01560768fdb1fbe10ac13b80df1d9603940758e5d1f9a00d40d88fd9080a015404682b9050906c60728e5d006a03ac7e681b101da3f6c2158277019e0d2422982850f262ba48f8872704c209940da4349817206ce1ff83f883633f8c0d880eb1f9906c60768fdb04ee06c43ca86fd01ca06ca18ec0df1d95015672e803500aa3f3403a80ed1fb610ac13b80cf016e10140468453050a0984132879115d23f1c3a687110fce3dd41918fd4861f098413482651f16236c7e3429187763f5a13bc0ed01ca2292116c4cf0ef9087620c8fc6836b39447e341b38e3a39720cbd157101212120abc0a70ff5045e13085770325044e333830e8213063c11f831c8183030415b8ca281ef31dc2e59190815306bc86840a78e1a4842052c22d095a0572049cc3b15d901661d185ff00b20e441cb809308361dac1f9831100a60ef41f440938d66024c0388855016e029414340938c9e191c1888093081a434c1f483f308860ef42d189f10839024e053808e80b315dc35180a9123a04143ba87350d660ffc2ff8261072e0e444fb834907020ed402c809305160d2c6fa803d081a4abc3d583f3083a065c20940938d4624741da805901020ffc13084150126106c13b808f07d60fcc1f2842701b608a41488109083a1c941f4840f06fe03dc0cb81b482132cc44ff815713a102a635985ff0aee0a2410e8415015104160e080970a1e0ce42ff81b3020a348404183910212063c4f5887b02ca10b471580cb0f7504262ff81050722143c0418117105904160e0882f0722070c0848c77020a20f2084c50f0a5904161c888610366070404b850f067217fc3338117031e04140b2810b0212278c44383f5011e0e5c2b9830f0cb621b4344811290c30e4443690d710c121b60e1850f0a5a070404b83390bfe04f40c789eb10f615dc0b283971b0a3cc406581f51ab521861c888610386143c2968097067220f41cf8117031e04140a6839709b121860e0882f8aee27aa416c1c110f627aa3c2c70d0dda0d84417817a86b7094c22e40918d6e0ce404888ee83bb077408792250eaa1d5c900876f06b61e120eec50f012e0ce40ee818e88b70cfc04b8c010ede1d5c92592251bca3ca2212c66108490e6622d839913bd207e22d8b3690331b9452248158a2613c469c41df8bae077a3cbc65f0f2d1ee603c87b88deb0d5c5174681841a3514306c82d0c1a207c8408a2e8c1b284440f8a7c88db22cc53f42af872200020f6c6d91a91048e33c913a80a71a045c580531652048c0e0897080a7014c5c4816b0fde42cc3f8916b024625c445a86f503da218419d833f15f20b7419983250c1a2db40b28163055e0004236839f16c620642798b7c88db094412983a304de277a157c33f15f2048c4b8833b05ba18340b28b6d0666014c5c488b5055e21ec40a839316c50abe19d812312e20cfc57c833305ba0c940f386a3170a096440c82f1228a0abc5c1846d16c121860298ea317111d7e30187368deb014c5c4816b0ff61c345bb87f103da2a944ee866700a60d6436f87ef21661d5c091897117121bd452085ff06722db428a8d9515f20b743f0824116c51bd602983590dbe2e2409189710cba07f415f8ce1188244c419d8af905b20ccc725832516ba2db411f90be83db014c37a412382462a920e3c207041206ea091c68100a62e240b88123031207e4481865d038e07b437fc6911ebe376a0f6c12316ba17cc5c2412380a62e2409181ec8d03014c0208b888247048c1cf8b7e83db)) (q (ReplayFast.packedGroup 6 0x15fc08e89f281230474012c2ad109e009413d818d064e0d8c56389e705ba0ccc4e286630122014410881e7064a288419d8ad113fd0246156827b0122026c1a54091855a213c012827b031a0c9c1b18ac7141e09344918a0b0122286434e88230bda16b442d8a1e81230ccc048821f0186012c08d8719070e3fcc36f40c38d6e030a10fc253043e0b542d043638666143435185c107260e9408d8253040e087c2d087ad01220b52193c24d141609ec0c682ad13c2248c1998025138a198c4ff850d0d3e20048918b690b190ab613d818d0666009428689c50cc6093450589ff0d3e0e540298a2108f612e440a82ad0bf20e7c50742ad812e063c0a789b0831b0ab450f8041049a24f40128a0b13fe06341ca83f300a61a1c3fc85130dd60fa20c6c9ff0d3e09344e2893d141613f40c4818d03f20c82156c93d04f6009412686170cf60b741a3830b1a261aec56d84a322060c9c156852312b63c6c7bf817301921d4c774427b93fe0934505802507de287c289840504f6279c267836300a611a4226852321351016258840500a60d8e13d802507362b1c50789ff049a248c4f389d10d42271433187590c261e043668409127a0ce4479808506c6102a204c27b004a0e6c563824d1246274435089c50cc6282c40091231e55101612684b914150fbe13d89d107e6093449189c500821a848b68687158e1fc41f7800084f7274401289c5049a282c13d8a1f00820fcc34387f10ff21d5c92586eb0b1e07e41cf8a0f0f020424510893d09fa314a1f9c24d131509ee012864313a2093450589d70a7a2882012c025143e09344f9827b00821a1c3f8879d052e27fa012c3f3004a06ae26b9136804b093451089f3138a282c012893d02223872012c3f3004a390c50a402587e600943f28a0e804b2714510869b049a0fcc52a89f3004a06ac2fc8781080a159a012c9e7004a10162d68d4a83570ce42b189c513ae213c287809713d6116c0c7863f13a2058c0d58d5b1336490a1f9c9ff049a282c52a805313e6144c25f8d3d221d078632481e087e319a428243298abe0ca21f6c4f31a150fae0308aec87d313146b143e58d8a10221dac3d913ed0b1e34d82c683c319040f0439987b22a821c5c2ed0f610e0602883f0849b28840e1893d13fe13dc0e789d7070227440a9833f04990e060e1893d13fe13dc16e8e8d143e01041878b7d13f60cc4169435b8cc6187c87c87f105b60c3c4e8834b8c2e287a1a4c7850f490c8632e86fe863b0ccc626896920850c662c781f9100d0c3e020816a85c717cc67f42c999a22f520adc15b14410ae62ff828885333c643478f268523310c19f8b4e82870cc40a1427780a2147212ec2dd09d5095646088c902e61f6a124d0271f6e08d474242438a0617ec308421f84aa266a10ec8b10491074e41289da838f08ac2df41b59392284c53f81fd15c506ce3068d28836314045b341ab86b609441cc41a191fa200a0bfc4b30d3619847584139872e0002036c66700d901860308ac3096e1bdc391406182fe2acc09c8ad709f606840c481f90082018412e8ade80c306ac566813915ae05fc5598041098a1a1c3fc86eb0a2601820d0c041034204e40bf8ab315ae13ec5138b7d15dd06860e081a115be04e433f85ff03621b7c3f041b182fe2acc09c8ad709f614242ee41ab8736014a09cc13915be06863388ae7032b0104406413982720e6c5394139959a05fc559869f09ea2bbc3368195027241020cacaef140648b40bf80010cba21dc0e38a5082ff2b341cf8ae700821a74421817f15ae12ec278916c82ff070c1cf884302fe2bba0c2c33b1af905fe0bf82e3064105fe1ca8a728213143c19c8097021213320abc5071c0104ae742822f204d045674e8e8481eb176c079c33f0e6d035602088be817f316c3e9870505ce18cc2b3409f81aa029c04f8b45141e29ec33881570d05027e06a80a70f02027c51680eb15921fc204fc0a701aa02fc04f80eb8ce21a0a05fc0bf1389035602080a795160b44086820d0c1a15b40758d250b7639940c280a701aa070c4d3866b0a020e545f640a7943e029c34840eb98622a2c5768b4f143e22b43b7921081ab0c6452a40cfa24a3072046c19505310226002807d0102335c3fa886280d33fd48508591210901567fb8585210d00ee6048513183900be05b82a914e100267eb808d1fba12747ef800921aa3f6a004cfd7011a3f740178089007604bc72e83c300123f640958f0f006e036403486f922fa1cfc2be842f019e12ec02a81a103a644dc44c403b9fae02347ee849d1fbe022401780091fb210bc29785451fb60eec01d80cf80123f640958f0f006e036403487010d2e114c1ff84051ca63b2a046c133005d0226017813303863f5c7ee849d036900be7eb8f41011200ba045c323184100be72e802f1e823f5c2548fdf01160ee429088a4811704ac787803700123f647eb842f21aa3f6c06c876300d100be7a0802f1fb60ffc7eb84a11fba0f3c3ef402f87fe00247ec8fd7080a3b2c025817f1eea00bc06c8e5d0113051c2508fdc805f11240958f0f1fae12847ee81471cba229401b8716801300247eb81331e8212a42a18fde801300247ef8fdd093a3f5a004c009005e3b2a01dc12f1cb900be2208d78801304ac78780091eea05cc044400981160f8c01d8fdf21aa0f8c045803b1fbe) (q (ReplayFast.packedGroup 6 0x110c1fb407f81b210a42e3805b077215f439f877f23ae440405882dd0f12193417a807f201e41240468f8081630e6c2e38dc30aae199c33e8b61033602ae078810702163d6c2c98f80804f19f416e82fd067601042ab8a5b05a2009c2e390250b4a1d7c0ad40278cfa366433e8a5b05a20b743518b610aee02ac023401f861e175c33e8a5b021a0b742d6880704aa01fc04080270162007c672832d10a6222441b833b05f20c8c258814c86471a1c8b687fb0e1a0c6a12ac5d7021a00041d18599100e0abc35182dd0cfa24c432d8053044600cc085852502021fac12a431b91ce2514670896284ab0d5419d8001074619f452d82d1044a088c16e82f1063a410c18d855104a90c6e88a815912b629541b1425584de230412a817912910c3e498867d05ba1a8c4048cf712590436029867d14b604341688a8b1b120b7433e8a5b061e0faa055c67d0156214a187c10d013e199c168892b004a07f41878f9f186e20240f2867d10510c3e2be85b90baa4092160c5cf0356174215cc64b0d6e152a133ce8d14a9099631786a50ac9097e3288b3c834f01040c8cacd14d60b045ff410982121d84466418f831e099c1348d6c831f347c1328d2282f32ec44cb82671f3d058e1dd8052827f0e4c79b413d9d86173a075c48d04bd004e00982ea818719ec60f408b866a0ae2043c10f021101ee55a8957010e28ba03bcae7156a255c5678a950d0a28ba039c07300ee01ec497830f0fe21ebc27688e080f30104075407583fa0092039c07900e601dc03d8075011623ac23d8178811701dc03d88830e56448c3f488e080e701cc415407992523a3447a4073925204fc7468073015a01dc03c808b125e228444786750635022e47a8517125d01ce1f4807500f6022c0398191034e3acc2918ef909523bba045c52300e60fa4045807900ea1c6c0d38ead1dae12a4766408b80e64abc06189fd06f6148c1f4807700ea3afc760808b1d75030e0398dca81171b3c47d851311d501ce1f483f30672143c039818f00ee01d409e8eb880e70fa4039832307dd01ce2ad816507d20fcc19c86651c9601cc4ef8051018501ce2068b6500e601ec03a80791a423b4c0c8825304a2058c04589ab103e3bb477d8527065d0fce29190eb00f601d41f4895b1df10fbe03a807906163b3a197c32f1df10fa647a809711861da403b807b00f2247c47085f30c450dee6e58e2b22950cbe367892e827f04fc49482c389aa44da09fc8f5125244dc2678a5505860fa44359137099e231c26b88a9061a1b6c332807500f223ac291866f0a2e390445d8765102e1d142c5888506760cbc6bb837b027e209c0888a471e290fa689b84cf07d21ebc3df84b107de311c46a43efa26e12c403b807b10210fa603d90a683af16440eb425f84be2b5a1e3c8ab00a507ae0f58282874b16b447b4393a4be0a2a172c03305ca23721c3c78114f50d8e0208e77174e45b2126c24d15ad0d6e50089f513a611e44e3434b9126350c0828bbc851f334c66a86c8834b06941474327816e4992192c1fd040229ea184c4b500a506360c686d084e70cd41bd827314610a6e2d8805282b3056414d80d5a22a035214dc4bd0536014c1ca839b0bc90a6e25b8be7053612dc8b181590be2035214dc4b722c60a6c0ac8bdb01aa17c44c4429b943a056488a84b7072e3aa406a419585d60faa0acc195038605620cac29b032a0ff449b4195853619c425e8309032a25e41ca896e861312f427b830912f20e545b543098ce2065214dc4b7053613dc5e584f710720e7c5ff429b931e20e41cf899e82b3056425d8a55072a0e6c14d8671032a40d212fd225162d05661d4895b14aa12c412f85e3139611d42408483097619b40ca8a55008219740ac86f30612201c0fc887b15ae02b456a8b1686132fcc8658ba882b30e7c0ac4303846a3eaa156c1f1101509ee6438e7c849b163c58b421f89720c0a108c5f30d3a13d41f385eb1bfa26ca107c3910061063601680270b7a23620c5c4a30d9605a20c2c30902a105ee088820105d615a440c875c823b0804012411b8bee13ec6e740ff8f96080431b404795d2009602389c5012224f41268a0b09fa009408780ff244a0bac17489d103f218cc30b8a1f1432288446f857f142e201c4f940ff804a043c1268a0b0eba1b9407f87b513e503fe012810f012224f41268a0b09fa1d74371817b0dd603fc4f3811b080e14ec4ff85151441046e4f3911b138a198c08189fe81ff011c4e28091127a093450584fd004a043c510869b06b60e7c1e34047812224f41268a0b004a043c4eb811b023a0b4c02390cd029e03fc3ab876f030a0d7207fc091138a046c49e8025021e093450584fd008e05ec042811d05a60cc42f782eb03f21cc41454047823a046c16983311432062c1e385ef012227144eb8025021e1cb4371911b0ee60bac1b0835d03f20adc19d839f051635f407f8046823b02444e2893d004a043c4e8841113fd046e1268a0b138a024449e84fd004a043c08d8dd113a1046e4eb824d1416024449e8025021e271427e90d9219a053c0bd866314321a7410789bf067635f44db4091849a282c4e28025021e024408e89f3018a2742048c025021e093404889f30236287c51082dd031a19ec505830b0a2e314419d852305fe04b4834418d849a12cc505411b938a0094087824d1416) (ReplayFast.packedGroup 6 0xb74195823f1afa0cec00c87f100f2204c351801d14aa017e7548aff17de1b4c65086210c5217a45f0401d80be2bfc61b8ca117e1006619882dd0bfe028c00c8209003a06a41958289012a05a200ec23f01460824000801d07f60404351819304b62bfc086805f172e2fa41088bcc821b3aa48b181968147045c24c810d0f8a153c16e916322d61a8c0c98165065608fc051805f14aa066c3318ea90c3d066e5558ae705c62ae20c9d16306621a8c2ff819b1d52065c70084ef0325066e5cb8be917022fd44c8419794aa064e3e4861e822f040416e8331022d043608082dd0662043408bc0790fde42cc32e9163022e064c08b86a914ee17cc4fd8b98832745ac30f8a57228a2a1a08bcb9317d62f2427a89fa821b043433d8b9717d22e048b185f308ca187a086c10122d61ebc16e810d0cc6064c5cb8be90d3a045c5e6419386621a8c2ff91631d52187c2778e0114a9045e2f98748821b199c351865b08ea2aac55f8ae70aaa2ae485d82e3029e177a080c7af05ba1a8c2ff8b6100da04045628aab0b8a2c6c2f38bcb15ce349c5ea4101866217fc080820900960a2414582512485040635182dd16c2155c33e916b0eae17fc33387dd03363aac08581f912e60b7403686a316c2155c33e85ff1afa0cac11f80a30b8a01de58d807705de169a051cb9717d20b8c5e64027808216e461b401f8786014a001c67d0cce155c00186a305ba196c01382610146040433e8003004e098406c810d0326028c0ac86a30cce155c16e865b003e045c15783a3032e098423a82dd00f21fec38687f10f3a1fbc1ed84850216440c10d833306760bbc18d848b17de1e845e541978006009c13080a30cfa303435186670aae0b7432d8117055e121408382dd05e209641a988e8822f043408b802681470e7c001880703f2009c13080610082117405188390161028e13090f6804f000c35186670aae19f416e865b004e028c24c814d80ea20ea051c027100e07e40308041029a028c0e190f7128602c2051c14d00060184013880703f2010405180ad1e0505361cf8027804e070c030806d02b201040a6806d14bd05360d889488203065c00040a3a1ee02c2013c67d000601b40ac82dd00f21fc435186670aae196c23a80a2803f19fc00f802681b30c1c52d40a394aa1e742458a5e80db19f42ab800302b20184036810505ba1a8c333865b00f21fc43ce80410146042c6be833b16e6203c28c8bcb0362266203ac207049d01b633e800305ba199c3518101021a1f72001c15900c201e43f8875701b2163c03a806d029a000c0d0810503ea13cc52f41f580da05340828a6a8343053403080790fe21d5c06c858f00da0414001879d00ea0c7c52f40d9829a01b40828a3501b201d403040d980da000c06c8003161601e43f8875700c21e7417386390915055651a85f5163d053603080790fe21d5c0a6800103f2163c581414d80c201e43f88757000207e42c78003021a1e745858da100a501b6001806100f21fc43ab806d000207e409c406d8006043450e807900c2000c0a687fb0e1a05540d08b0b13e607f452f8059167630045f740598a0e016403641a182aa000c5ea80790ff21bac2198bca82ab010403081b100f21fc43ce829713310536001806100f21fc43ab81398b1e16da001c061100e000c0a6839f00f21fc43ab81f90b1e01045968138829b018403c87f10eae201c0fc858f00060534020839f0f1a2234440882102b20f320a6c807040e000c0fc8061069a1a6402c80790fe21d5c2c7894f18aa01be0208320800704340a68807040e018403c87f10eae07e42c7867d0fee1cf40208891069a000c03782b7047a0092037c3390bfe155c0aa9185050e01bc04792bd0b5505563b58577062105361cf815900c201e43f88757100e07e42c78b2d06e223b209cc94f01610436030839b021a295435480790fe21d5c09c81f905ce18cc0ac804107360e5c0e18a9c821b018409c839b00f21fc43ab81f905ce18e431983970f3a197430f815909163aa2080c20907460002078c4bf04ca18d206cc1c314a902c619086270c6647f2055c6670ab101ce0399178814301cc738408d80e61c52044c07324a901fe2bb8fae80ef1f942e3839d065201dc105867d00fe010403b821302a200142e385470aae0e341ce878b16c20ca454186670a4a04041cb8ec90162042c2be808906620d54195853f02aa09e4269811f20463a0482881a120b502261c6807f000a0e743c5867d0cce155c2e3832900ee084c0a88cb9044a15e45418525072e07d456e81c10e8101de03f80051d561abc1c686670aae0e743f9878b0d8a171c469839b057201041cb867d065232e43b882f1021604041f283892086028403b808912961bd45368411146d02260498f0903fa0d6a03fc5c7072e155c333867d1b8602341948cb900fe0ae4755839d0736234c1c686c505e202243b8878b0fe6042c08083e520863c74050838900ee317c1ab407f8b8e155c65c90531dfa0e5c1dc857d00ae3a0c03f843f07f2417439f87830e0202ac03e871d1dd502ae2e39053077215f477e807f087e0e5c1fc905d0e7e1dfc880839d071a155c1948dc30cce1dc405587f280ff155c2e38cb900ae414c77e807f07c102c60838906811b3bf42ab81390b8e32e4829815920d601fe2e380571d060f3c832807f20ba))))) (q (q (q (ReplayFast.packedGroup 6 0x34400b8171001634dc6c98cb5046e1f8c91180ae80171afc360800b0171034e026803d00b6050435f86c101a6321443e840d0172047c005c00b08b105062d686410c7a0acc2d1817281a7034c01e80b50176050400285ad0292038c06e814b836e11ba0a4c0d3016a32040268c6b002e31d41dc803d0cce199462e811f02e202bc38391d701de1cfa08fcc6b002e31d462e82690d7a1b0414586670cd20754332888903121bd463040d3816a32041bf80bb02820134635801718ea016c1dc803d07fe106c62e83770e0e475c21b873f192e15f41598618816b02d401e40bb807a199c33283cf034501ae0b9803c80b700f42d686670c8218f433281b2807b02ec1e780bb009a199401e843d08be016c0ac811f10ce350202dc05b017500f605d805b01a602ec026803d07a201aa008c235002101ae1dc80171b4635146f3823501ae00e403586f922fa1cfc1fa8dfa807b02ec0a4804d1a8a15f401e886708c205bc6018777037105262be81e282833204645843d093a323a069c0d30177013433386650176175c6a280171b4608d43338669074e106c1ff8175197d02ee33386650bae324a01ec03d079e00f449881491b8100f6026803d01760f446a240bb807a02ec069c3d1192502ee01e83b9017615f400b803901a6363c6f38dc7046a035c149806b0df2463448a8d550b3637ac0a081f51aea378c04082ab00c9034e01c80bb007a016c1dc857d002e190431e83d11b46374c2d38f4f046a035c14982b300d6034c07686f91c3645f444f873f1bf5034e0ce81ac80c708d4012405b87a2384a01ec04d0cce1994029814b007a175c709403d802e199c334823318ea31f4640829300b60e9c206841b07fe321462e842f007a034c1348063033a1484647423380a6005c33386690786363c1d3841b046a0ffc0ba8cb0829731ac69983c31a7d02ee0a58549017601340f18e1b1ba606746498d450072005c6d182350526035c7098de7035b0f0c21a81ac8427005c06b849d1b1d052e05d804d029611a40ed83b90c3a078c109414b809a005c36086bd0296106c1454213802e324c6d18d451ba6386c71080d7046a00e414981f5833a10e40d641cd846a12441bb40d1802e035c0688ca6829702ec02686670cca096c2e786671a8a374c71081f51c3502ee02680170cce191436086650cd21af421e81cd0176124c62685290296070c0c4872883c7199c33285ce839b199c33281cd07a217320e6c04d002e324c6d18d4501ae08d401c852100ca15141dc81db00d60ffc20d86fb197e47c41bb41b990e2226a0bcc017046608c463a41738cce084a077c57d0b5d0336024820c8173199c3348383081a0eba026c051002e199c36086690d7a083401887fd075e106c1c9402f8476009200bc0b9005e199c33285d7005e03340778017192610ec3b58179055a0132066c0ef005e199c33280cd0ba6125c42a8c92819b03347a740ef805e014c333866501de05cc6ee83cb0bae379a0b9c0ef005e014c3338665077e0f142eb8e0881df00bc02986650cd224c405c8de70786384c2a484d8819b00bc49840b9805e02d633386650345013635f86670cd21af464983a711b221cc0228778805f00bc00bc017010200a403e881d19ad00be0179243054e0a9431e86450b1100be1ba802f014e013463c40a7825e0f7c6778daf094236ea026c1c106d60dd41dc86bf0cce191436086b50cd21af40538d291342083431f8273009a32ac130816d051e1ce40b98d08814f073c1b583750c7a19144338ad31b7500be1dc80cd005e02e407380ef01c207341f084b1016a078c05341b38b4e16ba05ac66914aa038407780e7017202d43338665059a093c2dd860d047a31ac64f8c4b1a6634ec5f685af0e3a10a42be86f922fa0edc23e8cd0805f00bc0bc802f019a0ee433386410c7a19942d78c630afa169c7a781b3087e110c22281cf023e37dc6f18e050e7e1e0c38081b91a82086e028889c8373199c332866906da323c1eb8e111612080445e41b3805e03340d9402f819a00ba0d9c307036606e43cf4179860e3702066c159008205e46e040a78d7e199c33286bd0846259433486650cce029c13080cd18c62fb433286670cd229540128c311e4208042b540cd992638246fd8c13197d00be26d81f10cce190431e8665019a00bc2d7821a8407080c482424f8cce33a43cf820c8367199c332820d036508f633386650d01086e332825b1c523882109c6650b5d0846332811d07d5082e6158605186507d636781b483a30cfc3b341bd899e030a084c10f0211068619c845a833f0b447cf419b840246246e7405f8c3e1a9434e805f15cd065e03c87f114aa3f0a0c9cbbf004905e60a48e1282d31fc403c41658a12163c62a414b8a0e00ac230808280d32ec40bc819f1db5015661b862b08d2175402a8068822f19fc000813d11a5033e06784c122ed04360e881bd0a0e09bc462889f164d04061898832816317d44d240a38d62215a04ac7570d42163c4bb405580aa160c2c08fe68087052c02140778bfe0ed202fc0410161007634f87c2803300643f8807910260b7419886a30bfe35f4195833b047e007403b805f09de29547008ef080ef35f416e80190fe201e435185ff00ee2d8200ec019003a1a8c16e8b611afa1fc403c85ff00ef01dc2e28bec80ef155c33e8076803b) (ReplayFast.packedGroup 6 0x14a026c00b009a29ac0828ba300b617cc604405b80160134535810517ee2e8c22684fb1822198c10f404d809a304413083590016097c01281fd0daa02b4589404d9d1a00a2022c0ad161900a66048c11008a303c0058029020a00040fc833900f21fbc85987f122d61d5c5668ba30b1e17cc1738b1305b245140018c04808b303c03c87f10f960104604880517fd00a65668a6b001600a40fe80908053303c604913f00f21fbc85987f122d61d5c00582e70b1e0b6458983330e66303c02080030321008e08480c08017008c6078e8d0015008e56680790052266401187f08053013403c80410fe200a40c481f91592253455685f701f500a600580290992238c2de402980b6013416f80290ac6002c2648045034d016e589804d00f21fc45668757023a163a026cacd13322ffc1cf804d00160624104820711c606ea026c39f031207e403c87f1245a1d5c17386330cba29ac1218ba2808b16f4016801b071e046412982e503520e540c5403d8b9619ec1b2402389c62f2a005c02317ee2c4c0058b3d0a7a304201cc00505ba04ec1298d7b1b5617fc24c83310d4619ec12e82ff0716152c5b0810b1051008e01c8a6b00162cf45fb83a90046303c4ad803d00a612e429c87c70e1a19441b0403d87522b34608869b0de21f945ff403997ee008c607867b18220b7401c833b1af636ac18582fe8073002c32a8b3c806f00142778e3b1e05008e608899917ee01e43fc86eb09fa2caa005c1cf17ee14bc4ad800b181e0104608852f0cda0ea425d847280172b3430b8e8d17ee002c58980c50222266200bd0bd1acd002e3218bca800b005c002800b0cce19941ec8f4f0b5e05146e040178016435c01140118d2e0232002c005028a002a002c0050022370400b8d870016199c320863d0cca16bc01285a7046e015c694401187b2002a002c00500160044011c00b0d7e199c33486bd008a0e9c1d683830ed6108a008c0e91c4900160088db7000a014c01183bd1b5d008e00286670cca0582002c00b000a029c6e0400580160f5c00b8d870022001400586bf0d6a153407281a50566002411880248023002c1e986670cca077a006c0d700cd002e01280370022003400586670cca008c01e803918de31e40bc8c930bae324c1ea8c81191612840988c6480731af400b86c10cce0834024801b050e00c431f8665152208ec1178d5d1aca175c1dc857d0cce19a443e88971aaa356404b919b02421e0c01c8cc8807b00dc35e80170d82199c0068023041a012400d8287006218fc008857d001619943348d9718ea353454881791b46175c1dc8d8f10fa225c6c98097233604843c18ccf00731c045e24037806e079c02887fc806f00340128023806e008c635822f1a35008e11a8022806f005c63a8d2304563532008c00d002e199c33285cf0b5e324c6d18d65045e0092006c0170cce1b0433286bd001a173c2d78ccd1926368c00880371a8a0a0c11a89b6806f005c33386c10d7a079406640118cce098410680171b4635141318d80801b199c332800d041a004463583eb064a0092008c0370072003401e800b002100e600586670cca0ee42eb8ae080231994333809f041a0044301859b1c12379c11e8d450852026c11a8039036a0ffc48582848023014c3328667013e0834320863d0b460f5401282351a7e199433481cf1e41003601b86670cca003464985d704360f546358c8b04220564618400d807a00340128235043634ca006c03d006e15f400580170d821af4006859b1c122b8410d828b1a8a21f401c8011009a37ea006c03d0afa002c33386410c7a19942d185d70772005c36086bd04360a2c43e800d1a7637bc01c8985002100360068d471bfe00e4008804d848e466a006c295004a08d469b8d29001a0bbc1798d2f0332338a01ec0370afa002c00b8da31b2e31d42cd8d8f1b4e01346538d8705de0bcc6c58ceb05420664006803c809b005c6d18d970436348c1df80530d7e199c36086650cd21af4042828b013e183404d81b507fe020c1ea888b04da063c5be82ab021a295201bc21b002e00dc63a8d230472009201ec87d1b2500de0178025046e086c635400b817600f4026805b028200dc00580651be5002e00b8d9b1a7e1b0435e887d081a002c1458cbb0312047a032c0bb006e322c00b8d9b009a34fc01c8de1007a200c2be806a806f00f402d8141000a005c069807b006e038c03282131b3d00de02680af007a16b405a80bb01ba01ec06980370386219a01bcd3301de00dc0c38cc6815f02e403d80d3009a00f405a80d101c602bc6998c9f006a03ba057c6bd002e1b0414586670cd207541dc86650072004437d91f101de32c413480af02e222240c486f519b103be333866501de200a071c04d007a005c33386651b1e348c11c803901de1ffa05cc0b50cca19a42308f2080f7034c05a83b9009a005c03d83ff081a106c69b8d93039a32d203dc0d3009a00f405a805b02820ee405d80050b5a005c333866900f6038c06e887d0096376469b8d93075e00e4008837d0df245f448c8dff087e052a03dc6670cd20754069804d007a02d402d81410772005c36086650d7a0a2c05c8889031205246918ca7199e2a6403d82030de9052602681890d7a005c360828b0cce19940a4860d193d052601e823b009a0624332893e823f19941348a8a8173)) (q (ReplayFast.packedGroup 6 0x16400081f9038601040b587f10eae1a6c0b2800103f2018441c83208033070c00c8061012e1aa407180a51ce62bda052c04102d61fc492587571bda0b6c4d280a512cd038e00b8061008205ac3fd870d0fe21d5c0718017014703d462a4097802e01840e18019008205ac3fd870d0fe21d5c336869b1bb6025c051850301c62c0c07ac39f1615038e18c8c011675028e4b08319131d025e336869b0082376c0b587f12496197441889a512ce25843128c5901e61d2c24485e10629006600b81c3008205ac3f790b30fe245ac34d803d009a006404b8831134a050c4d14097802e00f400c86a905ad01b633f8195040a0faa026c11300d900861cf8017807a01344cf8017001601e4916803d08c6197427b802108da1842010c0410dc22df200bc097007a30ac02680a3002e00f40108027007a267c2808274802f00f458c804d0146038c01e804102d61fc43ab867f0cba267c1f580f517ea37b491286dd176a2f74087801681c701040b5833501c603d601e82c51689028e02680a3007a19fc4cf80f516de0faa07ac0a3009a00f44cf84fd008205ac3fd870d0ff21bac3f8867f0cba009c5ee8b191802339c0ac8f11168a179429b83950892014c2eb830702010136020803d009a025c0b587f10f5e072407a810914f2053c0058c1519ba009a084c0f5009a025c020803d00c22c640b587f124961d5c56a8087099503d6012804d012e0724020816b0fe21d5c01e80ad01c62b7c5df8a7a812f00f4619404d8cfe027c026860100f21fc49258757007a19fc56f808701c62cfc04b404d8bca01e4916800b007a197402640e3807a2c62052c0f5062d028e01e8c14813b13c40054055827a07da01ec10900c100e6279800a806f198c4004027823200645ee802700a6008460a84b915be198c6198f110016305423d84f10dce139460a86750bb226ea010c02700a600dc61483b30072008426386d91ad500e619886a30c02055c2e6849704b6082c848403786620b7435180370c02055c6188c3300f2002c4fd84f70386267a01bc67d00162ed401382dd0d460f9c0718e8d099230c402081590bae425a013c395176a009c7218c3100f21fc43d78c33038a002a013c395176a1794614802115be30cc1058663058e3a3460a40219852179461880790fe21fbc8b590b3028630ca00cc1190042009c01b8bd500321f945f6804117de2bfc1b4401989320b743518b6100ea01b41cb8bed0ee238b40858018806f008401e8bed00da00845f1833105ba2fb403c87f10fde2fbc8b590b3228a0e5c7544027823200840298027006e2f8c2aa8e8d17da2bfc72c40378bfe126419886a300da2fb40ab80a2804f046401080530bfe0b743518a5517aa009c01b8b610b8a2fbc58d810512b600e425c8675067628e201bc25b15fe0c2c5aa9054804f2f545f6807900da1fbc5f78aff2166027400540218bfe1a7419886a3022601541cd80210f5a185c53c83f1047e053c1cf80a480430824089811f093206ec16e8113023e0cc44208499107600847f98571037900864ad852304b6014c01285ff06621a8c1f585d5004e1b7c85280210f4600dc6eb8e290b0e119c87840a58016256c0528bc11c5213a2052c95b00160b7403c87f10fde48b43d790b31202029433983e717710296005895b1202400c5c74055814a0e6c08987ad199a17fc35183f10c2e0e7c0e5825b00a902962ff84990226047c41d833105ba009442080a505160484098839b0ed504c649a815c82430e6c7f9876b0ade0572052c5ff024209443eb8541014a0e6c02983470db2148c4ad88b70d1a20d2052c5ff02260484128854105ba047c1988841073e0094000839b0baa38a405241218662266c0ec411f8bfe0cc416e811e82330cc416e8c2b17ce17fc0898119023f081c129915b0f5a165208cc39f022617fc19886a302320e6c6ef8c3500a60ecc5dd846914ca0c2c8264119893230f4000807902b208243fc86eb03763074219800a8227126416e86a3029a2d82086c1f90691042603c87f1008203fc012404f892a013a081c5990b3a01aa07dca7b145a23e451a40f1945a044452f40ef8d862972051c5ff0aae171463b827703fd021e2c7922503f2021a002c005014503a600281ea81cb001429240e3800a0e2206ec005114d035e00281ee81a7001415d40d1800a244a066c0051c9503060028d728177001449640b9800a095a05ac005059d001e0028006815f001410a40a7800a31ea04dc0051cad025e0028d76812300144e6408d800a07ca042c0050e9d020e00286c880d7001432d406792d61f5a032d1770c3d01360818bb4805319ec26f400b8052002c02686ab001600a40268067066e1b6c035811303922e8c5fb806500a630443378bca80d701ac2be802900ca013403dc5d11a9d01ae014804d1a9e16b430b806b18122ffc5668b1314c60092035c0290b8a3012033d137028e0612026c04d16790196026802903562cf2026cacd00523a340268c110d362fdc0328d4b0b5a009408d8ba3072a295415a8c0880cb00a4746830b009a014c03280050052019c5fb8c110d36158c005852312b636fc25c9069099e1a2c52a8bcb0b5203c453582cf1939019e2918ab680cb00a47468bf7182216b40de80c314aa2f2c4ad84b106f219d40af405b979e0092026c0291d1a2ffc014804d0fca) (q (ReplayFast.packedGroup 6 0x3b44017901a823b3a341858ef521a2030c0a68e81095204cc71c40f5844a26aa029c0f5029a014c73e40f582c23a0a079c0f50cfa0d3c53c82610c2e05cc16e83071a2603ca07ac3070c2e0d3c3d6826102e60c12079cda905fd010602080f301ea000432f817101a618441f5811d0d2901061f58041008a05c404b810f030635f40a7800b07da1e943768176830701940b8810f008a034c19d84770cea123c3cd90b3000644aa020c171008105fe0bf904d028a39e20bfc163003e39f2058c1430681010604080278ac6121c01380d301820194331869d00b20a741cf80410d21017e02680b100be05ac3ac417989ea02920bac17108b905ce01d81718386002c0378171000205d40b980650d3613c432f90de82e705d4278806502e602020bac0a5019a070436f417387ce3a220b8c00b07d6198c040869d020a00f405283e709ea18ec3748e8900c905be82b906309c23df20b5c00104020faa0b4c169022e05940b4839b0b5d05a62d681bc82cb0524012416182aa41920afc5190a260182051c4f109ea028a0aec5170282358a029c3bd00a50566228805282af112c0294155877e014a0a6c3c500a5052e1e08052829316e402941458792014a0a1c3b300a5050625c8052827f143c0d0411f8036235a03ac075023d04be259812e809f0e14027413d85524b0c04786a30c3609141b3845682770d4424d413189f205fa072c2e101c904be27c857a81ab139c3db86e90e16205c42e407d89f601f2069c00b09ee025a056c6c7083e1df4144409595ae2c5c146875880ab16cc19e4023872a014c04085f10d3a008c58b84b9102a002a011c02300aa14f456b402385b6008c0fc872080e71d5c9258086807f154c2f8869d01aa01b40568095019e034c33a84fb0a2e0b1c6e882db0eb21d0c3058609007e431c0fd8345225a11fc23e844f00e500060008c30824300041484119800242c2049c0010125045e0008c36822700043d9410f800230ea085c0010c5504260008a52820300044b240f580024542079c0011125038e00090f281ab000445140d380022bd2067c001168503060008b4e8163000455a40ad80022cd2052c0011781028e0008bae812f00044d3409580022a6a040c001187901f60008a0c80f30004511406f8002308a036c00116a501960008c4280c30004613405f80022c1202cc001164501560008af0809b00044f4404580022fb2021c0010082016444940418002350a01ec001069500ee0008a8a8073015c021402d841630a2010c6a305ba01aa00ec183010500663b5843b027d005e54082bf168d000e28c800a8003005c001800b002e008440381f9003200041cf80790fe21d5c126922d0cba059400e4021802e000c0168001804200043d68ccd069e005c012830715b20bec0ac8039131a04cc0978c06807319fc02a8188805b00e40ac802c807301e43f8801914aa2c5432e8065002e187c75483a300c21d5c58588cf0b1e07e400180010072005a016c025002e006400080790fe20084030804103622c543ab8a55005a17f44b0858f177e07e44a48335074628fc0018039822e1f14183812703c100b632e849f0c3d00860e080018cfe006400b86df004200b401d800100720352000c5ff000207e403c87f10cba025402f84ef0122257201dc5ff0cfe1b7c03c87f10eae48b432e8105001600040fc803b0fc20074126403ba22a065a016c02100f21fc43ab867f0032005c1f5803d169600b42f98af316660c64082803b167500f601080790fe21d5c00c8017005a00f4082800103f2059201ec0170cfe0fac03c87fb0e1a1fc43ab803b007a300418c8bee807b005c00c8021005a028a01dc01700320084016867f07d6121c03680a51ce615fc58b402d8cfe0fac36f80790fde42cc01e804d004e0b74243802d008a00ec036cf05135100ee03c87ef2166010401d8a4d12b62a3a01dcb6f0076268a022c5f3019a119c5e18bad007742ac005402d866230fc005803b0481008633f8019004a00b402283eb0faa00840679177094a01b40aa80ad01622522036c0790ff61c340208c4101e61d2c2ed8a848043011401090f6808b19fc1f58017008200b400c8b7d00da00040fc8ad5008a3c0a036c01900422952016c01900f21fc43ab8017004a19745d3802d0182187c01cc39f14a900b65d380790fe2197400081f917f6017a00cc01700da0e5c03680170746025c0378019002e010433f80030baa00b4071808100fa33dc0e48ced0fea2192016c06f002e01b42fe867f000617540f4839104b6056404b839f00322e9c020802d10120c740fb8b150c9e034c8b682d102b640fc01c8afe81c719fc0208017003201bc001807900da17541c887fb0e1a096c04b877b006607940e482d102b640cc7e9903f0b220d845a4409780da005c1cf801900de2e9c012865d012e01e43f887570c3e0306319869d151244c443a409782d21a9c5d389a910622fba037c06d0032005c082839f02b219fc5f789a9094a0faa036c017000207e400c867f17860fac0058b71222a13d4037401980821a6c33681c3003201b487b82ca80db005c1cb8017001600640e1804102d61fc43ce8053073e130c020917712a22df200cc1c3008205ac3f88757002e17fc00c8059000207e404b86a301820fc427780e300da2df2071c0411d522df204bc0170032) (ReplayFast.packedGroup 6 0x2abc2be8037226e12c45f78bdd0a2e1a6c10082b502360bac71187550f52204c00591230b1639a486289c10542183a021c0011aa216b45578e45005e073c0e08037004a010428b804317ba0804291877d1f65010e000802f039e295401b91370962044423b899f1cb62692020c1c1006e00bc5f78111135100160009137028e01040e08037000a1d44017854914aa112433184b105a608645ea8631127100160009137000a051c020c151000244dc2a4804108d1001600091370a9203b40178043155e11c45588147019600146598381107d001600091370a92051c0a884690bfa03b423880cb02662abc0178ae9044e19ec39d801b05be00140574043800200bc027807b0001010620b85c2807f145c60d403d9a9e000201bc037007a2b7c7168000807b00bc5618001007a0b0c56b403d95de167c0974037800206ac000830d006e0b0c0178a55226e12c456184771cb62b9a01dc5170286211a01bc0010b5a0a6c6a88ae4805f190c0004027983a309402a8c14804700941008b188003008c1f5803b000200bc0408037020a009a01bc3eb0cc600dc0054023801600040178023073e042201bc065014a11ec01e4023804605e41f58023006e146403240378d3e00dc8918081112a029201ec5190105008e01e8001807600bc02083eb00b6016402f803f072a01cc3df8043000201b4067872f18a50006020817500b6017c01f802f0002197c011404380820fac02d805900be00fc021813f013a0182021c03b013a033a01fc05f00b20fac080803f02d6019a01fc05f0002010432f81750076020401f810100b201e4026804280bf070c0204059808205d402c404180b6010402f8065012e059c005405f808200ec090405b813e00ee0e7803a809300d444f403b807619f402480f301b1013603e804c8093012402d8e6502020c1c042806f08ea002c0af80a30106017a042c00b02be148c6df406f860e016c01d809b0016057c2918ca500de3eca041d0cb010101be0b5802480cf04643ac405b809200bc1cd84690216002c183815f0097148c8314049805e0e7c01783950346175c183800b02be148c83740458286413201dc02f0076073c1cd81170baa059401e84690216050c842403d873e00ba01dc1c101a616bc1f58001004a0ad40404035818e44e2017c065006a05d4017806f14aa0114330803d0d3618ec37280930f6900d61f58059008a00d404b86a1007a337a01ac0590d4200bc52a803b008a198401e86910e0a1c2c01a808707d500d601780350002016452a803d07d6044c3ac4035807a0114330803b00b200bc52a81050d420fac3488705006900be0e7802e8077009401d802f008a029427f8661007a019434d86910e0a01240e4813100dd01261f58045005e025c6f680f300b100ee1f58045014a13fc330803d00ca1a6c3488705005e00ec0fe8bbf05d601644348092805f0fac017810f008a034c01e842480871a6c0e8402f80ca0fac060869b008a198401e817500b2048402180a509fe18ec37281c3005d010e02c81dd00b600ea020c05901e6010201ec043010217d435485ef008a00ec01e806f012e012402c80e3009603041f580930f6a0434009404b810217d4079803a809300f4021806f008a01241f54043810217d401d803d0086025c02080590016030402284770d52054c032851901a9012608780c4806b064c01d402f808a3c8418f402b8a16170c3008083151a1a2c015809b0b7900ae28585c30b9217140174029809207942d0400f805619e400784a71d1a00a42d586571241003e46c83a70c0200d435d86d9023e003a01ac67909be168c35d811f06e500a648e83a70c0208943be80351a9e00a435d81d8806b24741d3877d099a18044248035009634c43988280806b3a34007c3ad070a0e9c300867b109215740538851015a23643c7877d099a05b4444839900ce166c04285c30616003c3458083006a09f4023400f894e31cc00785a0810b04f445c40678cf63a4403382ef05da023c0424067801618042918909006a106c033816e812b0e9c746877d0d8e143c20f80ef0e620e9c30086171a62047c422406b82de2424033c15520a23dec270904a809f013c86b800c809f0e9c20d8e8d061616b486b838115620094574822504460964370806900ce3a3452a8a5f14f6013c53a40678d3621d4695827108c5013e2598634806b3a341c18423089219ec1858151010a0b742ae800d0b8a00d43cb804f09621a2c041806700160cd458a86e108f6295410c82c880cf12c422485c50f2e2954580800b13d61a7c37082190129013e74682f71d2210fc6c24035801a171418581511d1a19ec26786430a160e841c7818d16be1e2c1b9806b005f013c094400d86160544746867b1a9e06f442d86b70d720034741905300a6055423483ff16be106c0178f31204a019c7da80350f3215cc12d80bb043a20fc0e940bb8176453c07240679dd6037c741402f86160034741905300a63a34234841b1dd60ffc0de8d4f005e00d47da8067204a037e11a826908d500d61078f98805f19ec68c80f51b310036185800d00a639e418580df2099003674681bd14aa0c2c6a78ef508d243441ff811d1b5a36c473c905108361034771904b006a10c401780cb087e41543eb901b04760a540a68787001a06741358766829b08ec14a8e18805f)))) (q (q (ReplayFast.packedGroup 6 0x32cc1af80ab1f66167c37781fd1509001602180051036076c654905b01da217a002c0010032010c002801113060314024905e8023096c8384005801e005400080190022010c0418025010a025400480a7003e001425080a4814f00d41589046812b164460d805b18722b9429a869b0cc61d9c04a8b20810b000400c8025002a0cec25080a5000a016c61c8085067e2c740328692814b000400c85810b220024042809f130600d40248cb31f5a02543c0820a813f41bc027820d014a1e047d9408580020064666801f006a416c7ac812704420dbc4258280806f181c01b852a8107407442690228087004424e8014803f333465980650b42012a008c0010022003c1e880828033015403b4011802a0044299852320a1004600080252036036c6128bad008623c415e80190856147c00880fc803336c482889830092412c04a8085016210042018c15074a306a000c31300020f1c00a846901760e7c0b485d120a6007c741400182a20054031809f00ee012c35d8025002e003c77a90d10002006473c803f8606406a00cc01f093a3a02000c03100a20eac000820c802b005404f80a70032003c86b803f00490006000877c807f301c76c8b568033018c02586bb0d6e01dc02a809f007e40843b580191f620a2c3c080a4814f005403b805500c6012c051809d001e00fc02ec0e708761dac053403f8186413a00ac0150a4641a201bc1af012d005600a803f1871005612d8511209e017400a8b4d05f238c200ac0c720d600dc00a86b70191005600a80c980ca012a01bc04f0285005635d8ccd002a00dc6658028818f16b401540c5806a0ec2061c16302aa39fa060c30105f60b7404340bb861205045ea402b80ca013200bc14502c639e2000c02b000100360068000800b001400b40b181860002057c005048902b60028b00815700140ad40a7800a146a052c0050e8d028e00284da814300140f8409f8246000204ec0051e61026e4658000812f1cec00040958fca0002049c0051519024600289b8811f0014064408b800a23fa043c00515b9021671980008107352c000408190b2000203fc00509a101f600284ac80f700145db40799fe6000203bc531000101ce002873080df135c000406d89aa0002033c6d90001019633d800080c719e40004061800a0b5202fc0051695016e0028b4680b3171400040558b920002029c00505a1013e2e58000809b1374000404b894e0002022c0051475010e0028b4080831a2c000403b86160002009c013131d003e0008e8d0096000400784d720c212748264037800a1652007c00f006e413401d857700a500de000800f045a00da01ec00100ae00342e2877c801f009401d827b00120014007924f203d003e0008005004a003c15c803d008a005a01ec001004a003c15c8faf056e08a411a80091cfa333470f400f804a00147d7800f007639f411a8ee0801f3ebc01b8261001e407c0208ee5007a051c73e403d846a00f2020c76b00c639f2007c005001e3b943b580e1004a09ec9268008801f00041308faf006e133c01d8e7d007a08e413d906500121a2c2e8859b074e02543008091001d00f60008037099e0e9c1ff87868077051c01bc001000a00dc33c8123094e1adc35d803b0ed600641518001006e048c01d8679094e1adc35d80191f5e07b483081410519006600c820c8077418473e801f209900de830904d003e39f43b590610296007c73e8ee510a6001483287ed203e2bec2e8906700fe15dc13481d7001233341cc815b15522a12003c421000d00be002815b033d008e2678000802b001410681b502b60b447d34013804a00040098e8d17a9004e011800106160504009801517de0014000830b02822cec33d867502ba14f428b8c570f821ef4585833b0e3e42cc35182dd0d2631a473482ff026e00340818afe802b00142978bef019243b400a40238002004c3f28d4b15862f742d682b517cd004e1338000800b00041868025000200f40d58013006e44dc258802f0c2e353c2d68041008600140ac8157004648941748b0b163a2c94316803a804700040d58013226e12c4017875b0eaa1d7436b90b30f4e1b943da8be316aa2fbc58586770a2e39a42c584ab0b2e12bc14f834501f20282002c0010356185c0028d4f0cf600f40118013038244dc258802f053236e409681e10155010e0008617005e0b0c52a91370962010a020c0010c2e00bc1618a55226e12c4020804381d62f52020c0010c2e00bc0e0803712c203144c7403d8026070401e89a3007a000401782c314aa06ac0e09137096201044ce898f0cea145c058403d806e044400082c3005e2f5401180430bfe353c19a81ab007a004c0e080370db601045f18b550c2e013409c81f900ee0544701804f199a16d4045841f01ed013e004822b1cf101360008517226e12c43ad87550dae42cc3d385970b16085c19d87d08087010c00081ab005e0b0c00981c1006e44dc2588617009a0444020899d134604e433a84770286145c4578754809b000401782c314aa070401b8e8f22ee1d62021c037005e07f407881c1129100f600981c1006e00bc0a48d7f17c5008e00982c10079004e00081c1006e00bc5578d510b5a009400982c314aa2f544ce817b1829004e0008043155e01340008037018a004c30b8022809b0004017852f14aa010c0128d510b5a) (ReplayFast.packedGroup 5 0x409b806f00ca002c17f8653012e02dc429400b800201bc03d885280130004037806500a2002c09b807100ae078400482fb004201ea005c00b000201bc2bb800c8023019400081330181002e000806f0062019467480390ba20032004ce9b19661852002c06b0015000e036800181360004004800500060054015804f07ba083401280111f56128424e88e501523eca008ce0f070d00260018052800b000c002806300ee0154025805300bd0016000800300ca013402785ad0136014c00780050012004404f90228023019402586ad013600d401b40098006083400a8533051a12747d5400580ca013402785ad0136000c029801f0cea1b8400483e3000a0e5400585190021002604d825b0011004634d879714aa2bac30886ef005a167c88d819a8013148c22340038002006412d801f0006026c004852320e1002600f867500120cec895881300ca0134000804f003216b400f86ef005a03fc2cf400980ca012c00480a301960134000804f0d761ab435b80170d2621e406880e880130004032804d00220f440044011800201941ec804c8013026c00b80270022002401a813b0a550046032804d0002013c00c804b0d761ab435b80170eee049443c80e88013002c00b806500961adc35686bb0126000400c804d009e009c0078029006618540838009013612141ca8005004a04ac0178c17002100ce03280dd01d202342b080330042047a014c0430001009e04d8065009602842958001003201f4007804d009e1adc35d8093002a005c00480250052375408a8533038e08ac01880510f160bf419d8026805301940268001009e006461482b700020064032804d0b5a2b9402d80ff22210006032804b013600a40004043802e009441f8ae9009e00c2014c09d00860f1a00bc017005202840518e668053005c02e806500961aec35b804d01360124014405d80ca013404d8ccd14520154000401780ca026c025804d002a1adc35d8093002e333402a80010142028c03f80b302fd005e0498289050e015c05080a30166332c0078055002d010e051805c803f00ac03380191872019c04d804f0b5a020c0128aef1866309410084b317de0e5400f8135008602fa033c0670107026c00a406781360504612405f80ce0002024c04f000100be004805f0255007e012800f012211a40ed80190c3a0124017801f001200ac1ee812b1872017e08a85911b190126027802a805f08340da802e808714d400a40118c06109c1f180010032408c06d8295004a010c0048ccd00220d7c80680a7187e246c02f8343067e0afc04491e30495010e012890f045e41bc1ec8e80802341c48118ccd003e)) (q (ReplayFast.packedGroup 3 0x14012800100de0c9c30e809d089205440118a5500ca12c4574824901ae11d45268aff04fe122a002c00102660004037800b001a05440118013002e00641d38575221a43b400d83f90009006e000806f001a01040a8816d0302007200cc0cb015e025a00bc00100de002c006801302a2000403780150032005c00840198cb2019406b8017817a1e642e8401580ca0c0417f82b1010d004e0f0800100de002c00680410012008c52a806509620b7403c830105fe11d46668c03067621248c8801b1abe01d4009805309161e9404c870d00d20d74022400b8002008c032813703c2002c16e807906020bfc8858c028017) (q (ReplayFast.packedGroup 2 0x2e0aa803e800f0014000806f0012003402c80410b5a008c0a88065026606fc00580811722343c112807900c20e9c3be80b5000e02e403486e101f60092005c005000201bc004800d00b2008c1d38001026600140378009001a01640208151016a03341068053002a0bd40234009828e0002002c0090016) (ReplayFast.packedGroup 1 0x1d8003004a0014000806f0012008c0038133015a023c045807302fa003c008803d11ca002c74084a91cf1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34585 : (runProg 6 (evenMask 217) (s34585,get4 s34585 0) p34585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34585 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R Z7633 u28 28),(R u1 Z4 1)⟩,⟨Z879,(R (R Z5170 u84 84) u109 109),Z879,Z879⟩,⟨Z1926,(R (R Z5827 u109 109) u127 127),Z1926,Z1926⟩,⟨(R u126 Z2818 126),Z6672,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4380,(R Z7823 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,(R (R Z5304 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u121 Z2117 121),(R Z6002 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),(R Z6845 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4683 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),(R Z5538 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u62 Z2367 62),Z6240,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,(R Z7046 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5009 u56 56) u120 120),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1674 1),Z5696,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,Z6486,Z2619,Z2619⟩,⟨Z3649,(R Z7360 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4068,(R Z7693 u28 28),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u98 Z1969 98),(R (R Z5849 u117 117) u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z2933 57),Z6710,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z298,(R (R Z4459 u56 56) u120 120),Z7848,Z298⟩,⟨(R u7 Z1149 7),(R Z5356 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2198 43),Z6048,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6882,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1485,(R (R Z5583 u117 117) u127 127),Z1485,Z1485⟩,⟨Z2425,Z6356,Z2425,Z2425⟩,⟨Z3427,(R Z7154 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5045,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u98 Z1756 98),(R (R Z5728 u109 109) u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2657,Z6524,Z2657,Z2657⟩,⟨Z3712,Z7513,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4150 u84 84),(R (R Z7734 u28 28) u99 99),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5255 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R (R Z5871 u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6760,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4542 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R (R Z5378 u90 90) u117 117),Z1196,Z1196⟩,⟨Z2254,Z6095,Z2254,Z2254⟩,⟨(R u126 Z3206 126),Z6931,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4920 u84 84) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1562,(R (R Z5635 u56 56) u120 120),Z1562,Z1562⟩,⟨Z2485,Z6390,Z2485,Z2485⟩,⟨Z3519,(R Z7217 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5078 u84 84) u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1826,(R (R Z5750 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2686,(R Z6562 u28 28),Z2686,Z2686⟩,⟨Z3760,Z7557,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4244 u56 56) u120 120),(R Z7759 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨Z2067,Z5958,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6811 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5406 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2310,Z6172,Z2310,Z2310⟩,⟨Z3317,Z6990,Z3317,Z3317⟩⟩,⟨⟨Z625,(R (R Z4976 u56 56) u120 120),Z625,Z625⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5665,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6436,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,(R Z7276 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5140 u84 84) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1869 u99 99),(R Z5779 u117 117),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2732,(R Z6638 u99 99),Z2732,Z2732⟩,⟨Z3824,(R Z7595 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R (R Z7645 u28 28) u99 99),(R u1 Z9 1)⟩,⟨Z909,(R (R Z5174 u84 84) u117 117),Z909,Z909⟩,⟨(R Z1945 u34 34),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2839,Z6682,Z2839,Z2839⟩⟩,⟨⟨Z268,Z4400,(R Z7827 u99 99),Z268⟩,⟨Z1127,(R (R Z5309 u117 117) u127 127),Z1127,Z1127⟩,⟨Z2143,Z6012,Z2143,Z2143⟩,⟨Z3103,(R Z6865 u99 99),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z430 65),(R Z4692 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1427 91),Z5544,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2390 126),(R Z6254 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,(R Z7085 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z691 80),Z5014,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1703 65),(R (R Z5705 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,(R Z6496 u28 28),Z2626,Z2626⟩,⟨Z3665,Z7490,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4110 u56 56) u120 120),(R Z7698 u99 99),(R u65 Z29 65)⟩,⟨Z971,(R Z5201 u90 90),Z971,Z971⟩,⟨(R u7 Z1984 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z6724 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4483 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1165 71),(R (R Z5362 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2207 43),Z6060,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u62 Z3191 62),(R Z6894 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z4723 u56 56) u120 120),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1497,(R (R Z5595 u56 56) u120 120),Z1497,Z1497⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6362 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3446,Z7164,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1760 98),Z5732,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R Z2664 u99 99),Z6532,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3718,Z7520,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4172 u84 84),(R Z7739 u28 28),(R u65 Z67 65)⟩,⟨Z1046,(R Z5260 u109 109),Z1046,Z1046⟩,⟨Z2030,Z5898,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6793,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R (R Z5391 u90 90) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2281 76),Z6118,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3210 126),Z6957,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z4934 u56 56) u120 120),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1577,(R Z5646 u127 127),Z1577,Z1577⟩,⟨(R u80 Z2498 80),Z6400,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3531,Z7236,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1836,(R (R Z5764 u109 109) u117 117),Z1836,Z1836⟩,⟨Z2700,(R Z6576 u99 99),Z2700,Z2700⟩,⟨Z3775,(R Z7571 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4266 u90 90),(R Z7763 u28 28),(R Z163 u12 12)⟩,⟨Z1088,(R (R Z5288 u109 109) u117 117),Z1088,Z1088⟩,⟨(R Z2077 u120 120),Z5968,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6820,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4646 u109 109) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5413 u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2319,Z6188,Z2319,Z2319⟩,⟨Z3322,(R Z6998 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z647 u109 109),Z4991,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1638 80),(R Z5680 u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2584 u34 34),Z6446,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3610,Z7287,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),(R Z5146 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R Z5784 u117 117),Z1885,Z1885⟩,⟨Z2741,(R Z6648 u99 99),Z2741,Z2741⟩,⟨Z3839,(R Z7614 u99 99),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R Z7671 u99 99),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5181 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1955 98),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2849 u56 56),Z6690,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z287,(R (R Z4412 u56 56) u120 120),(R Z7832 u99 99),Z287⟩,⟨(R u7 Z1135 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2164 98),Z6020,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3118,Z6870,Z3118,Z3118⟩⟩,⟨⟨Z459,Z4702,Z459,Z459⟩,⟨Z1459,(R (R Z5562 u109 109) u117 117),Z1459,Z1459⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3386,(R Z7100 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨(R u98 Z1744 98),Z5712,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2632,(R Z6508 u99 99),Z2632,Z2632⟩,⟨Z3689,Z7499,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4118 u127 127),(R Z7715 u99 99),(R u65 Z33 65)⟩,⟨Z977,(R (R Z5207 u90 90) u127 127),Z977,Z977⟩,⟨(R u7 Z1992 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),(R Z6741 u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4500 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R Z6074 u99 99),Z2242,Z2242⟩,⟨(R u126 Z3198 126),(R Z6910 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4730 u127 127),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1535 126),(R Z5604 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2456,Z6368,Z2456,Z2456⟩,⟨Z3458,Z7170,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),(R Z5066 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1764 98),(R Z5737 u127 127),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2669,(R (R Z6543 u28 28) u99 99),Z2669,Z2669⟩,⟨Z3737,(R Z7527 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4182 u84 84),(R (R Z7751 u28 28) u99 99),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1051,(R (R Z5265 u56 56) u120 120),Z1051,Z1051⟩,⟨Z2048,Z5918,Z2048,Z2048⟩,⟨(R u121 Z2959 121),Z6797,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5396 u90 90) u109 109) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2285,Z6128,Z2285,Z2285⟩,⟨(R Z3232 u64 64),(R Z6975 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z606,(R (R Z4944 u90 90) u109 109),Z606,Z606⟩,⟨(R u91 Z1585 91),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2509 57),(R Z6412 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7246,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u98 Z1856 98),Z5768,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6592,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3782,Z7584,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4296 u90 90),(R Z7767 u28 28),(R Z190 u84 84)⟩,⟨(R Z1101 u30 30),Z5292,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2081 u120 120),Z5980,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6829 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z387,(R (R Z4661 u56 56) u120 120),Z387,Z387⟩,⟨(R u91 Z1373 91),(R (R Z5417 u90 90) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2351 62),(R Z6196 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,(R Z7017 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4999 u56 56) u120 120),Z652,Z652⟩,⟨Z1643,Z5687,Z1643,Z1643⟩,⟨Z2590,(R Z6456 u28 28),Z2590,Z2590⟩,⟨Z3616,Z7309,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z853 65),(R Z5152 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R Z5788 u127 127),Z1895,Z1895⟩,⟨(R u62 Z2777 62),Z6656,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,Z7622,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,Z7685,(R u65 Z21 65)⟩,⟨(R Z938 u27 27),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u98 Z1962 98),(R Z5842 u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6700,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z294,Z4442,Z7840,Z294⟩,⟨(R u7 Z1143 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2177 98),Z6028,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3124,Z6876,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z470 76),(R Z4708 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1470 u30 30),(R (R Z5574 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u43 Z2413 43),Z6292,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3415,(R Z7132 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1751 98),(R Z5716 u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2643,Z6516,Z2643,Z2643⟩,⟨Z3696,(R Z7505 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4128 u84 84) u90 90),Z7727,(R u1 Z38 1)⟩,⟨Z986,(R Z5243 u117 117),Z986,Z986⟩,⟨(R u7 Z1997 7),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4510 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R (R Z5374 u90 90) u109 109),Z1183,Z1183⟩,⟨(R u43 Z2247 43),Z6084,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3202 126),(R Z6922 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4914 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1546 126),(R Z5609 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6380,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3503,(R Z7205 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5071 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1818,(R (R Z5744 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2676,(R Z6552 u28 28),Z2676,Z2676⟩,⟨Z3754,(R Z7532 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4232,(R Z7755 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5270,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2055 u56 56),Z5942,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2963 121),Z6805,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4630 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5401 u90 90),Z1235,Z1235⟩,⟨(R Z2289 u107 107),(R Z6142 u99 99),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3302 126),Z6980,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z618,Z4968,Z618,Z618⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6426,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7254 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),(R Z5128 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1860 98),(R Z5773 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2722,(R Z6630 u99 99),Z2722,Z2722⟩,⟨Z3801,(R Z7591 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4306 u90 90),Z7792,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5299 u117 117),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R (R Z6841 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4670 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1384 91),(R (R Z5529 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2360 62),Z6216,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5005,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1652 80),Z5691,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u98 Z2605 98),Z6472,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3642,(R Z7346 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z864,(R (R Z5165 u84 84) u109 109),Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5821 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2790 62),Z6664,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,Z7627,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R Z7636 u99 99),(R u1 Z5 1)⟩,⟨Z882,(R (R (R Z5171 u84 84) u109 109) u127 127),Z882,Z882⟩,⟨Z1927,(R (R Z5828 u109 109) u117 117),Z1927,Z1927⟩,⟨Z2825,Z6676,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4390 u109 109),(R Z7824 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,Z5305,Z1124,Z1124⟩,⟨(R u121 Z2119 121),(R Z6004 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6846 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4684 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u62 Z2368 62),Z6244,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z7049,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z682 80),Z5010,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5699 u56 56) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2620,Z6488,Z2620,Z2620⟩,⟨Z3651,(R Z7381 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4074,(R Z7694 u28 28),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),(R (R Z5192 u84 84) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1974,(R (R Z5850 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u57 Z2935 57),Z6712,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4461,Z7849,(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5359 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2200 43),Z6052,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6883,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4716 u117 117),Z493,Z493⟩,⟨Z1487,(R (R Z5584 u56 56) u120 120),Z1487,Z1487⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6358,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3428,(R Z7155 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5048 u56 56) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u98 Z1757 98),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2660 u99 99),Z6526,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3713,(R Z7515 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4162 u84 84),(R Z7736 u28 28),(R u65 Z64 65)⟩,⟨Z1038,Z5256,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6761,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4543 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1203,Z1203⟩,⟨Z2256,Z6100,Z2256,Z2256⟩,⟨(R u126 Z3207 126),Z6948,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4926,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1563,Z5636,Z1563,Z1563⟩,⟨(R u80 Z2487 80),Z6392,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3521,(R Z7220 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1827,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1827,Z1827⟩,⟨(R Z2687 u56 56),(R Z6564 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3762,Z7561,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4248,(R Z7760 u28 28),Z141⟩,⟨Z1077,(R Z5276 u127 127),Z1077,Z1077⟩,⟨Z2069,Z5960,Z2069,Z2069⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6814,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R (R Z5407 u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,Z6178,Z2313,Z2313⟩,⟨Z3318,(R (R Z6994 u28 28) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z628,Z4981,Z628,Z628⟩,⟨Z1634,(R (R Z5669 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2560,Z6440,Z2560,Z2560⟩,⟨Z3591,Z7281,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),(R Z5141 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,(R (R Z5780 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2735,(R Z6642 u99 99),Z2735,Z2735⟩,⟨Z3830,(R Z7596 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R Z7647 u28 28),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1949 u34 34),(R (R Z5833 u109 109) u117 117),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2840,Z6684,Z2840,Z2840⟩⟩,⟨⟨Z269,Z4404,(R Z7828 u99 99),Z269⟩,⟨Z1128,(R (R Z5310 u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z2157 u34 34),Z6014,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3114,(R Z6866 u99 99),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4698 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5548 u56 56) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u126 Z2391 126),(R Z6256 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R Z7088 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z692 80),Z5016,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z6498,Z2629,Z2629⟩,⟨Z3666,(R Z7491 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4111 u56 56) u120 120),Z7701,(R u65 Z30 65)⟩,⟨Z973,(R (R Z5204 u90 90) u117 117),Z973,Z973⟩,⟨(R u7 Z1986 7),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z6727,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4484 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5363 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2210 43),(R Z6062 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6897,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4724 u56 56) u120 120),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1498,Z5596,Z1498,Z1498⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6363 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3451,Z7165,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),(R Z5059 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1761 98),(R Z5734 u117 117),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2665 u99 99),(R Z6536 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3719,(R (R Z7524 u28 28) u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7748 u28 28) u99 99),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1047,Z5261,Z1047,Z1047⟩,⟨Z2035,Z5899,Z2035,Z2035⟩,⟨(R u121 Z2956 121),Z6794,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4564,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1210,Z1210⟩,⟨Z2282,Z6120,Z2282,Z2282⟩,⟨Z3229,(R Z6961 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z592 76),Z4935,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1578 u27 27),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u80 Z2500 80),Z6404,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3534,(R Z7238 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5107 u84 84) u109 109),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1837,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1837,Z1837⟩,⟨Z2706,Z6580,Z2706,Z2706⟩,⟨Z3776,Z7577,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4283 u90 90) u109 109),(R Z7764 u28 28),Z164⟩,⟨Z1092,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1092,Z1092⟩,⟨Z2078,Z5974,Z2078,Z2078⟩,⟨Z3018,(R Z6822 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4647 u109 109) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2320,Z6190,Z2320,Z2320⟩,⟨Z3323,(R Z6999 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z649 u109 109),(R Z4994 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u80 Z1640 80),(R (R Z5683 u109 109) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2585 u34 34),Z6448,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3613,Z7288,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5147 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R (R Z5785 u117 117) u127 127),Z1888,Z1888⟩,⟨Z2743,(R Z6650 u99 99),Z2743,Z2743⟩,⟨Z3840,(R Z7615 u99 99),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7672 u99 99),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R Z5182 u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1956 98),(R (R Z5837 u109 109) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2850 u56 56),Z6694,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z289,Z4416,Z7834,Z289⟩,⟨(R u7 Z1137 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z2167 98),Z6022,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3119,Z6871,Z3119,Z3119⟩⟩,⟨⟨(R Z461 u12 12),Z4704,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1461,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1461,Z1461⟩,⟨(R u43 Z2402 43),Z6276,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3388,Z7102,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z5020 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1746 98),(R Z5713 u117 117),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2633,Z6510,Z2633,Z2633⟩,⟨Z3690,Z7500,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4121 u84 84),(R Z7716 u99 99),(R u65 Z34 65)⟩,⟨Z980,(R Z5231 u117 117),Z980,Z980⟩,⟨(R u7 Z1993 7),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z6743,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4502 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2243 43),(R Z6076 u99 99),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3199 126),Z6911,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4910 u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1536 126),(R (R Z5605 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,(R Z6374 u99 99),Z2459,Z2459⟩,⟨Z3489,(R Z7178 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5068 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u43 Z1773 43),(R Z5739 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2670,(R (R Z6544 u28 28) u99 99),Z2670,Z2670⟩,⟨Z3738,(R Z7528 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R Z4184 u84 84),(R (R Z7752 u28 28) u99 99),Z88⟩,⟨Z1054,Z5266,Z1054,Z1054⟩,⟨Z2052,(R Z5926 u99 99),Z2052,Z2052⟩,⟨(R u121 Z2960 121),(R Z6799 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4586 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5397 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2286 76),(R Z6130 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3233 u64 64),Z6976,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z609,(R Z4945 u90 90),Z609,Z609⟩,⟨(R u91 Z1590 91),(R Z5652 u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2512 57),Z6416,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R (R Z7250 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z808 80),(R Z5113 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u98 Z1857 98),Z5769,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2716 u84 84),Z6594,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3783,Z7586,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7768 u28 28),Z194⟩,⟨Z1103,(R Z5294 u117 117),Z1103,Z1103⟩,⟨(R Z2082 u120 120),Z5984,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3029 57),(R Z6832 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4662 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),(R (R Z5518 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2354 62),Z6200,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3328,(R Z7018 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z5001 u127 127),Z657,Z657⟩,⟨(R u80 Z1646 80),Z5688,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u98 Z2596 98),Z6460,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3618,(R Z7313 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R Z5817 u109 109),Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z6658,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3860,Z7623,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R (R Z7690 u28 28) u99 99),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5188 u84 84) u117 117),Z940,Z940⟩,⟨(R u98 Z1963 98),(R (R Z5844 u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6702,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z295,Z4448,Z7843,Z295⟩,⟨(R u7 Z1145 7),(R Z5350 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,Z6036,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6878,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z473,(R (R (R Z4709 u56 56) u117 117) u120 120),Z473,Z473⟩,⟨(R Z1471 u30 30),(R Z5577 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2415,Z6350,Z2415,Z2415⟩,⟨Z3422,(R Z7134 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1752 98),(R Z5725 u109 109),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2646,Z6518,Z2646,Z2646⟩,⟨Z3707,Z7508,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4136 u84 84),Z7728,(R u1 Z40 1)⟩,⟨Z989,(R (R Z5244 u56 56) u120 120),Z989,Z989⟩,⟨(R u71 Z2007 71),(R Z5868 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),(R Z6757 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4523 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R Z5375 u90 90),Z1184,Z1184⟩,⟨(R u43 Z2248 43),Z6086,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3203 126),Z6923,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4917 u84 84) u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1553,(R (R Z5614 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2478 u16 16) u64 64),Z6382,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3505,(R Z7208 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5072 u84 84) u127 127),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1823,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1823,Z1823⟩,⟨Z2680,(R Z6554 u28 28),Z2680,Z2680⟩,⟨Z3756,(R Z7547 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4236,(R Z7756 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u117 117),Z5272,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2057,Z5950,Z2057,Z2057⟩,⟨(R u121 Z2964 121),Z6807,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4631 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R (R Z5402 u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2299,Z6148,Z2299,Z2299⟩,⟨(R u126 Z3303 126),(R Z6982 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z620,(R Z4971 u109 109),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5659 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7255 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R Z5133 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1861,(R Z5775 u117 117),Z1861,Z1861⟩,⟨Z2723,(R Z6632 u99 99),Z2723,Z2723⟩,⟨Z3803,(R Z7592 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4310 u90 90) u127 127),(R Z7819 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5300 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5992 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6842 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4671 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1388 91),(R Z5534 u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u62 Z2362 62),Z6224,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5006,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1654,(R Z5692 u127 127),Z1654,Z1654⟩,⟨Z2608,Z6476,Z2608,Z2608⟩,⟨Z3644,(R (R Z7355 u28 28) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z873,(R (R Z5167 u84 84) u109 109),Z873,Z873⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5822 u109 109) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2792 62),Z6666,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3864,Z7630,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,Z7639,(R u1 Z6 1)⟩,⟨Z887,(R Z5172 u84 84),Z887,Z887⟩,⟨Z1928,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1928,Z1928⟩,⟨Z2836,Z6678,Z2836,Z2836⟩⟩,⟨⟨Z247,(R Z4391 u109 109),(R Z7825 u99 99),Z247⟩,⟨Z1125,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1125,Z1125⟩,⟨(R (R Z2131 u107 107) u109 109),Z6006,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6847 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4686,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),Z5540,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2386 126),Z6248,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z7050,Z3373,Z3373⟩⟩,⟨⟨Z683,(R Z5011 u127 127),Z683,Z683⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2623,Z6492,Z2623,Z2623⟩,⟨Z3661,Z7392,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4076,(R Z7695 u28 28),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R Z5196 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1977,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z6714,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4472,Z7852,(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2204 43),Z6056,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u62 Z3181 62),Z6884,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4720 u117 117) u127 127),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1495,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1495,Z1495⟩,⟨(R (R Z2449 u107 107) u109 109),Z6359,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3430,(R Z7156 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u98 Z1758 98),(R Z5730 u109 109),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2661,Z6528,Z2661,Z2661⟩,⟨Z3715,Z7516,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4168 u84 84),(R Z7737 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1041,(R Z5257 u127 127),Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z5878,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z6765,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4548,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R Z5380 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2259,Z6108,Z2259,Z2259⟩,⟨(R u126 Z3208 126),(R Z6949 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4927,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1569,(R (R Z5640 u56 56) u120 120),Z1569,Z1569⟩,⟨(R u80 Z2489 80),Z6394,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3522,Z7223,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1828,(R Z5761 u109 109),Z1828,Z1828⟩,⟨Z2694,(R Z6568 u28 28),Z2694,Z2694⟩,⟨Z3763,Z7566,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,(R Z4252 u127 127),(R Z7761 u28 28),Z160⟩,⟨Z1079,(R Z5285 u109 109),Z1079,Z1079⟩,⟨Z2071,Z5962,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6816,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4642 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1280 121),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,Z6180,Z2316,Z2316⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z631,(R Z4983 u109 109),Z631,Z631⟩,⟨(R u80 Z1635 80),Z5670,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2581 u34 34),Z6442,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3595,Z7283,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5144 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,(R Z5782 u127 127),Z1876,Z1876⟩,⟨Z2738,(R Z6644 u99 99),Z2738,Z2738⟩,⟨Z3833,(R Z7612 u99 99),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R Z7649 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5176 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1951 98),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2842,Z6688,Z2842,Z2842⟩⟩,⟨⟨Z270,(R Z4408 u117 117),(R Z7830 u99 99),Z270⟩,⟨Z1129,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1129,Z1129⟩,⟨Z2159,Z6016,Z2159,Z2159⟩,⟨Z3115,(R Z6867 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z436,(R (R Z4699 u56 56) u120 120),Z436,Z436⟩,⟨(R u76 Z1439 76),(R Z5559 u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),Z6260,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,Z7090,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z693 80),(R Z5017 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u98 Z1741 98),(R Z5709 u109 109),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2630,Z6500,Z2630,Z2630⟩,⟨Z3668,(R Z7494 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R Z7713 u99 99),(R u65 Z31 65)⟩,⟨Z974,(R (R (R Z5205 u56 56) u90 90) u120 120),Z974,Z974⟩,⟨(R u7 Z1987 7),(R Z5858 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6731,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4486,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5365 u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2212 43),(R Z6064 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3195 126),Z6905,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1499,Z5598,Z1499,Z1499⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6364 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3454,Z7167,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),(R Z5061 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1762 98),(R (R Z5735 u56 56) u120 120),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2666,(R (R Z6541 u28 28) u99 99),Z2666,Z2666⟩,⟨Z3733,(R Z7525 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z7749 u28 28) u99 99),(R u65 Z69 65)⟩,⟨Z1049,Z5262,Z1049,Z1049⟩,⟨Z2041,Z5902,Z2041,Z2041⟩,⟨(R u121 Z2957 121),Z6795,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4578 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1222,Z1222⟩,⟨(R u76 Z2283 76),Z6124,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3230,(R Z6964 u99 99),Z3230,Z3230⟩⟩,⟨⟨(R u76 Z596 76),(R Z4941 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1579 u27 27),(R (R Z5649 u117 117) u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2501,Z6406,Z2501,Z2501⟩,⟨Z3545,(R Z7241 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5110 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1838,(R Z5766 u109 109),Z1838,Z1838⟩,⟨(R Z2713 u120 120),Z6584,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3778,(R Z7578 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4292 u90 90),(R Z7765 u28 28),(R Z166 u12 12)⟩,⟨Z1095,(R Z5290 u109 109),Z1095,Z1095⟩,⟨(R Z2079 u120 120),Z5976,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3019 57),Z6826,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4648 u109 109) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1369 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2321,Z6192,Z2321,Z2321⟩,⟨Z3324,Z7003,Z3324,Z3324⟩⟩,⟨⟨(R Z650 u109 109),Z4995,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1641,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1641,Z1641⟩,⟨(R Z2586 u34 34),Z6450,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3614,Z7290,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5149 u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R (R Z5786 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2744,(R Z6652 u99 99),Z2744,Z2744⟩,⟨Z3854,(R Z7616 u99 99),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7674,(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1957 98),(R (R Z5840 u56 56) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6695,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z290,(R Z4418 u127 127),Z7837,Z290⟩,⟨(R u7 Z1139 7),(R Z5338 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2171 98),Z6024,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3120,Z6874,Z3120,Z3120⟩⟩,⟨⟨(R Z462 u12 12),(R Z4706 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1464,(R (R Z5565 u109 109) u127 127),Z1464,Z1464⟩,⟨Z2404,Z6280,Z2404,Z2404⟩,⟨Z3390,Z7115,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z5029 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1749 98),(R (R Z5714 u56 56) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2634,Z6512,Z2634,Z2634⟩,⟨Z3691,Z7501,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4123 u84 84),Z7723,(R u1 Z36 1)⟩,⟨Z982,(R (R Z5232 u56 56) u120 120),Z982,Z982⟩,⟨(R u7 Z1995 7),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6744,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4504 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5371 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2244 43),Z6078,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3200 126),Z6915,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4911 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1541 126),Z5606,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2465,(R Z6376 u99 99),Z2465,Z2465⟩,⟨Z3498,Z7186,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5069 u84 84) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u43 Z1779 43),(R (R Z5740 u56 56) u120 120),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2674,(R Z6548 u28 28),Z2674,Z2674⟩,⟨Z3739,(R Z7529 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4188 u84 84) u127 127),(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R Z5267 u127 127),Z1060,Z1060⟩,⟨(R Z2053 u56 56),Z5930,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2961 121),Z6802,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4587 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5399 u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),(R Z6132 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3234 u64 64),Z6978,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z612,(R (R (R Z4949 u56 56) u90 90) u120 120),Z612,Z612⟩,⟨(R u91 Z1591 91),Z5653,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2518 57),(R Z6422 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z7252 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z811,(R (R Z5114 u84 84) u127 127),Z811,Z811⟩,⟨(R u98 Z1858 98),(R (R Z5771 u56 56) u120 120),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6596,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3789,(R Z7588 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7778 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R Z5295 u56 56) u120 120),Z1104,Z1104⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6835,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4663 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1378 91),Z5519,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2356 62),(R Z6208 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,(R Z7019 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z661,Z5002,Z661,Z661⟩,⟨(R u80 Z1649 80),(R Z5689 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u98 Z2598 98),(R Z6466 u99 99),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3619,(R Z7322 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),(R Z5155 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),(R (R Z5819 u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2781 62),Z6660,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3861,Z7625,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R Z7691 u28 28),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1966,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1966,Z1966⟩,⟨(R (R Z2876 u120 120) u127 127),Z6704,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4452,Z7844,Z296⟩,⟨(R u7 Z1146 7),(R Z5352 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2194 43),Z6040,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6879,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1472 u30 30),(R (R Z5578 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2417,Z6352,Z2417,Z2417⟩,⟨Z3424,(R Z7135 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5039 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1754 98),(R Z5726 u109 109),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2648,Z6520,Z2648,Z2648⟩,⟨Z3708,Z7510,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4140 u84 84),Z7729,(R u1 Z41 1)⟩,⟨(R Z996 u28 28),Z5248,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2012 71),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6758,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4524 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,(R Z5376 u90 90),Z1187,Z1187⟩,⟨(R u43 Z2250 43),Z6092,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3204 126),Z6926,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1555,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1555,Z1555⟩,⟨(R (R Z2479 u16 16) u64 64),Z6384,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3512,Z7211,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5076 u84 84) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1824,(R Z5748 u117 117),Z1824,Z1824⟩,⟨Z2681,(R Z6556 u28 28),Z2681,Z2681⟩,⟨Z3758,(R Z7548 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4240 u117 117),(R Z7757 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5273 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2058,Z5954,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4634 u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5404 u90 90) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2304,Z6152,Z2304,Z2304⟩,⟨(R u126 Z3306 126),(R Z6985 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z621,Z4972,Z621,Z621⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5660 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6430,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z7273 u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1863,(R (R Z5776 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2729,(R Z6634 u99 99),Z2729,Z2729⟩,⟨Z3806,(R Z7593 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4312 u90 90) u127 127),(R Z7821 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z5301,Z1116,Z1116⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5994,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6843 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4676,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1389 91),Z5535,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u62 Z2364 62),Z6228,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3353,Z7031,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z679 80),Z5007,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨Z2613,Z6480,Z2613,Z2613⟩,⟨Z3645,(R Z7357 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z875,(R (R (R Z5168 u84 84) u109 109) u117 117),Z875,Z875⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5824 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z6669,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3866,Z7631,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,Z7641,(R u1 Z7 1)⟩,⟨Z897,(R Z5173 u84 84),Z897,Z897⟩,⟨Z1940,(R (R Z5831 u109 109) u127 127),Z1940,Z1940⟩,⟨Z2837,Z6680,Z2837,Z2837⟩⟩,⟨⟨Z267,(R Z4392 u109 109),(R Z7826 u99 99),Z267⟩,⟨Z1126,(R Z5308 u117 117),Z1126,Z1126⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6864 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4688,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5541 u127 127),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u126 Z2388 126),Z6252,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z7051,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z689 80),(R Z5013 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5704 u117 117) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2625,(R Z6494 u28 28),Z2625,Z2625⟩,⟨Z3663,Z7393,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4091 u109 109),(R Z7696 u28 28),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5197 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5852 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R Z6721 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4474,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R Z5361 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2206 43),Z6058,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u62 Z3182 62),(R Z6891 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4722 u56 56) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1496,Z5591,Z1496,Z1496⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6360,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3443,Z7163,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5054 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1759 98),(R (R Z5731 u109 109) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R Z2663 u99 99),Z6530,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3716,Z7518,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u84 84),(R Z7738 u28 28),(R u65 Z66 65)⟩,⟨Z1044,Z5258,Z1044,Z1044⟩,⟨(R Z2024 u99 99),Z5890,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2954 121),(R Z6769 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4559 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R (R Z5390 u90 90) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2280,Z6114,Z2280,Z2280⟩,⟨(R u126 Z3209 126),Z6955,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4929 u109 109),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1574 u27 27),(R (R Z5644 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u80 Z2495 80),Z6398,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3524,Z7224,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5086 u84 84) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1835,(R Z5763 u109 109),Z1835,Z1835⟩,⟨Z2695,(R Z6574 u99 99),Z2695,Z2695⟩,⟨Z3764,(R Z7568 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4264 u90 90),(R Z7762 u28 28),(R Z162 u12 12)⟩,⟨Z1082,(R Z5287 u109 109),Z1082,Z1082⟩,⟨Z2074,Z5964,Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6817,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4644 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2318,Z6184,Z2318,Z2318⟩,⟨Z3320,(R Z6997 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z646,(R (R Z4988 u56 56) u120 120),Z646,Z646⟩,⟨Z1637,(R Z5671 u127 127),Z1637,Z1637⟩,⟨Z2582,Z6444,Z2582,Z2582⟩,⟨Z3596,Z7285,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1879,Z1879⟩,⟨Z2740,(R Z6646 u99 99),Z2740,Z2740⟩,⟨Z3835,(R Z7613 u99 99),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7650 u28 28),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1954,Z1954⟩,⟨(R Z2848 u56 56),Z6689,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z271,(R (R Z4411 u56 56) u120 120),(R Z7831 u99 99),Z271⟩,⟨(R u7 Z1132 7),(R Z5312 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u34 34),Z6018,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3117,(R Z6868 u99 99),Z3117,Z3117⟩⟩,⟨⟨Z440,(R (R Z4700 u56 56) u120 120),Z440,Z440⟩,⟨Z1458,(R Z5561 u109 109),Z1458,Z1458⟩,⟨(R u126 Z2394 126),(R Z6268 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,(R Z7097 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z703,(R (R Z5018 u56 56) u120 120),Z703,Z703⟩,⟨(R u98 Z1743 98),Z5710,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2631,(R Z6506 u99 99),Z2631,Z2631⟩,⟨Z3675,Z7497,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R Z7714 u99 99),(R u65 Z32 65)⟩,⟨Z976,(R Z5206 u90 90),Z976,Z976⟩,⟨(R u7 Z1990 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),(R Z6738 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4494,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5366 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2214 43),Z6068,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3197 126),(R Z6907 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u126 Z1530 126),(R Z5600 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,Z6366,Z2454,Z2454⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5065 u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1763 98),Z5736,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2668,(R (R Z6542 u28 28) u99 99),Z2668,Z2668⟩,⟨Z3735,(R Z7526 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z7750 u28 28) u99 99),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1050,(R Z5264 u117 117),Z1050,Z1050⟩,⟨Z2045,Z5906,Z2045,Z2045⟩,⟨(R u121 Z2958 121),(R Z6796 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R (R Z4580 u56 56) u120 120),Z334,Z334⟩,⟨(R Z1229 u84 84),(R (R Z5395 u90 90) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2284 76),Z6126,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3231,(R Z6972 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4942 u90 90),Z599,Z599⟩,⟨(R u91 Z1580 91),(R (R Z5650 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2507,Z6408,Z2507,Z2507⟩,⟨Z3546,Z7244,Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5111 u84 84) u117 117),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u98 Z1855 98),(R (R Z5767 u109 109) u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6588,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R Z7581 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4294 u90 90),(R Z7766 u28 28),(R u76 Z185 76)⟩,⟨(R Z1098 u30 30),(R (R Z5291 u109 109) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2080 u120 120),Z5978,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),Z6828,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4650,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1372 91),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2348,(R Z6194 u28 28),Z2348,Z2348⟩,⟨Z3325,(R Z7016 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u109 109),(R Z4998 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u80 Z1642 80),(R (R Z5686 u109 109) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u98 Z2589 98),Z6452,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3615,Z7292,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R Z5150 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1894,Z1894⟩,⟨Z2772,Z6654,Z2772,Z2772⟩,⟨Z3858,(R Z7617 u99 99),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,Z7683,(R u65 Z20 65)⟩,⟨Z917,(R (R Z5186 u84 84) u127 127),Z917,Z917⟩,⟨(R u98 Z1961 98),Z5841,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6696,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z293,(R Z4420 u127 127),Z7838,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2173 98),Z6026,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3121,Z6875,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z467 76),(R Z4707 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1469 u30 30),(R (R Z5569 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2407 43),Z6284,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3413,(R (R Z7130 u28 28) u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5032 u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1750 98),Z5715,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2637,Z6514,Z2637,Z2637⟩,⟨Z3694,(R Z7502 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),Z7724,(R u1 Z37 1)⟩,⟨Z983,Z5233,Z983,Z983⟩,⟨(R u7 Z1996 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6748,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4506,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5372 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u43 Z2245 43),Z6080,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3201 126),Z6920,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4913 u84 84) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1542 126),(R Z5607 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2475 u64 64),Z6378,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3501,Z7204,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1788,(R Z5742 u127 127),Z1788,Z1788⟩,⟨Z2675,(R Z6550 u28 28),Z2675,Z2675⟩,⟨Z3741,(R Z7530 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4208,(R Z7754 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z5269 u109 109),Z1070,Z1070⟩,⟨(R Z2054 u56 56),Z5934,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2962 121),Z6804,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4624 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2288 76),Z6136,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3235 u64 64),Z6979,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z615,(R Z4950 u90 90),Z615,Z615⟩,⟨(R Z1603 u127 127),(R Z5655 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),(R Z6424 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7253 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1859 98),Z5772,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6600,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3795,(R (R Z7590 u28 28) u99 99),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7780 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5297 u127 127),Z1105,Z1105⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5988,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6837,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4666,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1381 91),(R Z5524 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 Z2358 62),Z6212,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,(R Z7020 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5004 u109 109),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1650,(R (R Z5690 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u98 Z2602 98),(R Z6468 u99 99),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3620,(R Z7325 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z859,(R (R Z5156 u84 84) u127 127),Z859,Z859⟩,⟨(R Z1920 u117 117),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2789 62),Z6662,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3862,Z7626,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3967,(R Z7692 u28 28),(R u65 Z24 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u98 Z1968 98),(R Z5848 u117 117),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6708,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z297,(R (R Z4458 u56 56) u120 120),Z7846,Z297⟩,⟨(R u7 Z1148 7),(R (R Z5355 u90 90) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2196 43),Z6046,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6881,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1484,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1484,Z1484⟩,⟨(R u43 Z2420 43),Z6354,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3425,(R Z7153 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5044 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u98 Z1755 98),(R Z5727 u109 109),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2652,Z6522,Z2652,Z2652⟩,⟨Z3710,(R Z7512 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4146 u84 84),Z7732,(R u1 Z43 1)⟩,⟨Z1023,Z5251,Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),Z6759,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4528,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,(R Z5377 u90 90),Z1193,Z1193⟩,⟨Z2253,Z6094,Z2253,Z2253⟩,⟨(R u126 Z3205 126),Z6929,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4919 u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1557,(R (R Z5631 u109 109) u127 127),Z1557,Z1557⟩,⟨(R (R Z2480 u16 16) u64 64),Z6386,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3517,Z7212,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5077 u84 84) u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1825,(R (R Z5749 u117 117) u127 127),Z1825,Z1825⟩,⟨Z2682,(R Z6560 u28 28),Z2682,Z2682⟩,⟨Z3759,(R Z7549 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4243 u56 56) u120 120),(R Z7758 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5274 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2061,Z5956,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6809,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4636 u109 109) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2308,Z6168,Z2308,Z2308⟩,⟨(R (R Z3315 u120 120) u127 127),Z6988,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z623,(R Z4975 u117 117),Z623,Z623⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5662 u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z6432,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7274 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z827 1),(R Z5138 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1864,Z5777,Z1864,Z1864⟩,⟨Z2731,(R Z6636 u99 99),Z2731,Z2731⟩,⟨Z3823,(R Z7594 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4376,(R Z7822 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z5302 u127 127),Z1118,Z1118⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5996,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3071,(R Z6844 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4682 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),Z5537,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u62 Z2365 62),Z6232,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z680 80),(R Z5008 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1672 1),(R (R Z5695 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2616,Z6484,Z2616,Z2616⟩,⟨Z3647,(R Z7359 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z877,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z877,Z877⟩,⟨Z1924,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z6670,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,Z7632,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34585 ok34585)
