import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s30517 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 112160387203124) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 7527172407557188288576) (lf 4899528773) (lf 4899528773)) (node (lf 7047258153) (lf 7305586274501646270484) (lf 7047258153) (lf 7047258153))) (node (node (lf 900803497552822404) (lf 85771235524636) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351139264859291684) (lf 85767544537116) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 121510062301381) (lf 9150612001129799385178) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 7674701301061115166742) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 126450682724363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 112155823800360) (lf 12819308711) (lf 12819308711)) (node (lf 778263) (lf 134704134488144) (lf 778263) (lf 778263)) (node (lf 3293449) (lf 1044931881579905060) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 1008926172627337306) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389105) (lf 9150620983040286703660) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214430625952) (lf 7674755336560062316552) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3359035) (lf 8191291226307494019142) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 900825488791502912) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416009) (lf 8265060189303468556360) (lf 5436416009) (lf 5436416009)) (node (lf 109412288176133265261609034) (lf 7305631310497920057364) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 80999653353768227677749252) (lf 3489988619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 918820093004709916) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1103509461182251016) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 7305649328194964455450) (lf 2039929) (lf 2039929))) (node (node (lf 1252017190627065862) (lf 102261695397899) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1531963) (lf 1026943867054456872) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 5682227753418909384712) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211543) (lf 882802295396925482) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1035953265466703883) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1026930672914726964) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 8559955859918876213260) (lf 57731139018789) (lf 57731139018789)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 85772108652572) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 119856968712276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044945627757707400) (lf 8486529204579442917448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676909) (lf 8560181044298291658772) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 7113867275) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 1008900880973791272) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 1103472078725873686) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 7674737332057157451802) (lf 2007277) (lf 2007277))) (node (node (lf 828746454143238280) (lf 109956800512007) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846779546229620890) (lf 1116987273641361452) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853149) (lf 7231799291609604079624) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 1071961176730878014) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 864776900563173404) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 1035951066443415604) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 6272613637970259607564) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457357))) (node (node (node (lf 188423) (lf 10201653332) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1117019161626607718) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 1117004865827848268) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317522337872) (lf 792727002972241942) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 2214731785) (lf 1116987273641295883) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 981886979388424232) (lf 1466419) (lf 1466419)) (node (lf 114912791199944) (lf 134702523777060) (lf 114912791199944) (lf 114912791199944)) (node (lf 17249018081) (lf 7305766425083811184672) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 1117004866834595916) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 8412634126500250615852) (lf 12953575611) (lf 12953575611)) (node (lf 6510338081) (lf 101166882029576) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 936857586492899398) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954585) (lf 10201235496) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 918836585679126586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 8191120057635816423436) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 125354526933044) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 9150503900445091135552) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 6051225691885624573972) (lf 7047028777) (lf 7047028777))) (node (node (lf 221195) (lf 85767544340491) (lf 221195) (lf 221195)) (node (lf 1351139264859242508) (lf 1116978477548339228) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 130306155323533) (lf 9150612004428334268512) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 8560181045397803286550) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465157) (lf 136348502523956) (lf 29139004465157) (lf 29139004465157)) (node (lf 12013854871) (lf 1117004865827602472) (lf 12013854871) (lf 12013854871)) (node (lf 794709) (lf 127555160989800) (lf 794709) (lf 794709)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1117012563415990362) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171361) (lf 1008908577555300404) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 5903624713299868942348) (lf 7181492323) (lf 7181492323)) (lf 3506491))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1116998270905679936) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147973) (lf 981894675970031688) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 6272640663966070390804) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 112155286634507) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 1116978477548601372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 1103472078054785036) (lf 6375989319) (lf 6375989319)) (node (lf 140754200461496) (lf 7231871359099246788634) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88520954929301) (lf 1116994971498381370) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104751532957909018) (lf 1117018059967332392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350227) (lf 7231754255613330292744) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326231) (lf 1044931881982558250) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1117018060974129252) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 112157300195380) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 7674521151578461880332) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 94568201642028) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 10201415764) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 9150620998433449492552) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 5903651740395191353366) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433739) (lf 136348770959400) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 102258474123304) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 1103503964563554326) (lf 5436465225) (lf 5436465225)) (node (lf 1941693) (lf 7305649331493499338784) (lf 1941693) (lf 1941693))) (node (node (lf 32437673631771) (lf 1035937874518523976) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 9150422824656682041388) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 5903651732698609958920) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1071964475265761348) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 981870490875019292) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1117019159478976564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 792723703766220812) (lf 61029942616103) (lf 61029942616103)) (lf 3211601))) (node (node (node (lf 1237127) (lf 123155503964256) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 900805692213231644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 1117012562409111636) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 101166882144278) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 105557411659787) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 981890277923356712) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 96768164323366) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 6272640672762163413028) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 123151745449991) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 1026915279752036396) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 1044931879700856840) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375405) (lf 1044949475108126800) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454621) (lf 10201415720) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 102261695610938) (lf 1630279) (lf 1630279)) (node (lf 1071984270166769830) (lf 891813890684928012) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3473761)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 900822190256619578) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1116998268757901376) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 7231817312605183361044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 1035913683047514123) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 8412580074508629049372) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 1117018059967381604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 6051252716781923729434) (lf 958565) (lf 958565))) (node (node (lf 86321931657363) (lf 900822189115768890) (lf 86321931657363) (lf 86321931657363)) (node (lf 101167016493206) (lf 126450682986536) (lf 101167016493206) (lf 101167016493206)) (node (lf 991329) (lf 1103492972131467326) (lf 991329) (lf 991329)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638221) (lf 1026943867054456843) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 981890277923356724) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181459491) (lf 792714907673067532) (lf 7181459491) (lf 7181459491)) (lf 3277119))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1026930676404617288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 1117002666804412488) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742765) (lf 792727002838024212) (lf 7315742765) (lf 7315742765))) (node (node (lf 918828891447050372) (lf 123154362794024) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 9150620974244193681436) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 96766419492876) (lf 14027448519) (lf 14027448519)) (node (lf 1007707) (lf 8781397861293667696666) (lf 1007707) (lf 1007707))) (node (node (lf 101715631349911) (lf 1008911876090232843) (lf 101715631349911) (lf 101715631349911)) (node (lf 105016045559963) (lf 864785690750517292) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 5903624711100845686792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 7674755355251759988778) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 125351037141044) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681061) (lf 6272586616372495335436) (lf 130307497681061) (lf 130307497681061)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 10201686068) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 1035947771264024666) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 112157300260940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 7453178242589612261398) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 981879282806915083) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 5637570600) (lf 16040583343) (lf 16040583343)) (node (lf 5436448785) (lf 909811795379175450) (lf 5436448785) (lf 5436448785)) (node (lf 16040845503) (lf 7453232291282698944544) (lf 16040845503) (lf 16040845503))) (node (node (lf 50031738707987) (lf 112155823800331) (lf 50031738707987) (lf 50031738707987)) (node (lf 864795044787617948) (lf 9150449846254446313516) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025195679) (lf 792723703497785352) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 1044943977013116998) (lf 3227943) (lf 3227943))) (node (node (lf 10625612834976808796176) (lf 85772108382236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907571876035) (lf 900822185693216826) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777123) (lf 792724803277864972) (lf 131407277777123) (lf 131407277777123)) (lf 3424597))) (node (node (node (lf 9740061023700435124228) (lf 136349643374599) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 1116978477548240924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 1117015860944044116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007715) (lf 936845489583292438) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 5637570571) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 918844280247222312) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 16443179184) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 8560036937906308562980) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 125351037141003) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 8412697176895033917484) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490593) (lf 7305766411889671651336) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506477) (lf 7674755366246876266558) (lf 3506477) (lf 3506477))) (node (node (lf 1008911880453079196) (lf 94568201224236) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007083520195) (lf 9150566947541339553850) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 7453376395475658784780) (lf 66527500755045) (lf 66527500755045)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 29139809902627) (lf 1026922979823222842) (lf 29139809902627) (lf 29139809902627)) (node (lf 7047028805) (lf 9150620994035402981440) (lf 7047028805) (lf 7047028805)) (node (lf 136355080093896) (lf 6272613642368306118676) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42333143965709) (lf 1116978477548142603) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 8412616103305648078876) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 134701986676744) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7231844337501482516506) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 1008908580441292858) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711688377) (lf 1026940568519524392) (lf 16711688377) (lf 16711688377)) (node (lf 8120868937) (lf 1103503967784779846) (lf 8120868937) (lf 8120868937)) (node (lf 3326223) (lf 909828290939273254) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939724) (lf 1117015860944044039) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595480224) (lf 918844280247222324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 112160387268684) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 9150566955237920948296) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693645) (lf 1044936278552674324) (lf 7315693645) (lf 7315693645))) (node (node (lf 385041) (lf 126452897726504) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 900814488306286632) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 720657312494387220) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 891809493577941018) (lf 2105589) (lf 2105589))) (node (node (lf 101715094446217) (lf 105560230330379) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 981879282806980652) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 7305577260705321746440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 127555698294888) (lf 3440925) (lf 3440925))) (node (node (lf 12819112095) (lf 136348770959466) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1035947767908483124) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 7453178237092054122508) (lf 130307497435301) (lf 130307497435301)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 105563317338123) (lf 13221798021) (lf 13221798021)) (node (lf 1333122667058085924) (lf 1035951069798908000) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 120410416439491) (lf 1026932872340865100) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449944145) (lf 7305631311597431685142) (lf 7449944145) (lf 7449944145))) (node (node (lf 927837191354269830) (lf 1035922481624170540) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11879694508) (lf 126450682724392) (lf 11879694508) (lf 11879694508)) (node (lf 123709085573325) (lf 1103490771094913056) (lf 123709085573325) (lf 123709085573325)) (node (lf 15973728446) (lf 1044931881311469600) (lf 15973728446) (lf 15973728446))) (node (node (lf 102815008792731) (lf 1035940073810214988) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 8412616112101741101100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 1044949474571255888) (lf 3408169) (lf 3408169))) (node (node (lf 88521357631641) (lf 102264782405672) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907571875973) (lf 8486403096093294919738) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608413863) (lf 7453232280287582666764) (lf 128108608413863) (lf 128108608413863)) (lf 3424599))) (node (node (node (lf 9740205152083120300038) (lf 774704900767711243) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 837765199679471754) (lf 8412490002516081475612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301387) (lf 1117019159478976596) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 891813891356016662) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 123154631229492) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461588500) (lf 1026930672914726952) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 119860928987282) (lf 107763951689796) (lf 119860928987282) (lf 119860928987282)) (node (lf 3178761) (lf 882802294994272292) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 136347495596039) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 8412724198492798189612) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 7674737322161552801800) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 7674755369545411149892) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 1116987275789402156) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 1026922976736215098) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274537) (lf 8781559983183671934988) (lf 7047274537) (lf 7047274537)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 10201235508) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 900825484228100160) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738601) (lf 7453160227091591118868) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 109961364447366) (lf 837755296490422283) (lf 109961364447366) (lf 109961364447366)) (node (lf 11068532857727317475340) (lf 981870486713958428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323589) (lf 9150621008329054142554) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 7305793441184017317910) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 7113965579) (lf 1220629) (lf 1220629)) (node (lf 12819308695) (lf 1008918473160097832) (lf 12819308695) (lf 12819308695)) (node (lf 581655) (lf 114361021456464) (lf 581655) (lf 581655)) (node (lf 3326217) (lf 1044936279626416164) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 1026940568519524363) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 1116987273641803820) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 8560226073697495678984) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 8560226107782356140102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 105563317502016) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874249) (lf 8412634141893413404744) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261609002) (lf 7453205263087864905748) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000833945388945089052676) (lf 105562176487464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1103463281961631756) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 6272640667264605274138) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268893331) (lf 102263910383674) (lf 10268893331) (lf 10268893331)) (node (lf 34638576050203) (lf 123152416636968) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002650) (lf 5903588682303826657288) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 891809494651682858) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 125353386131556) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1117002666804314164) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 8781316788803793485836) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 10201653288) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 123155503644756) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1044949476249747592) (lf 1026930673317609544) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906480301) (lf 8781541973183208931348) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 9329000488) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 1026915279751708712) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 134701986791446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007261) (lf 8560181047596826542106) (lf 2007261) (lf 2007261))) (node (node (lf 828750302635278472) (lf 109956800512011) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855786745484361882) (lf 8043618180232095678508) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 7305586267904576503816) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 891820490170613828) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 900805697582202908) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 123152416636980) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 828750301761896460) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490125))) (node (node (node (lf 319495) (lf 10201235467) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 136349643374698) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 1008926169741606996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317388120144) (lf 7305676347593705472022) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 5435957257) (lf 1116987274916986924) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1008908577555300392) (lf 3959857203) (lf 3959857203)) (node (lf 123159329751244) (lf 1103490771363348516) (lf 123159329751244) (lf 123159329751244)) (node (lf 17249018049) (lf 7305793446681575456800) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073901723) (lf 1117004865827602443) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 918828889097732140) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 882802293115224072) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 999907981276201030) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454623) (lf 119856968712232) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026930679425286276) (lf 9150503897146556252218) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071984270166999238) (lf 101166882062348) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 126454038577204) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 981890277923520576) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 6125012668180596998164) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 352267) (lf 981870486713761803) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 837755299711893532) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 9150621011627589025888) (lf 121509793800333) (lf 121509793800333)) (node (lf 134155586912434) (lf 7674755344256643710998) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 46732801187861) (lf 136347495333899) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819161239) (lf 119852807913512) (lf 12819161239) (lf 12819161239)) (node (lf 696393) (lf 134706147754094) (lf 696393) (lf 696393)) (node (lf 3293453) (lf 8560181053094384680996) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 1117012562409111563) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557105825) (lf 102261695397940) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024067) (lf 6051198665889813790732) (lf 6913024067) (lf 6913024067)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 109961364013128) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 1008916274136907848) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 792724803814735892) (lf 893035) (lf 893035))) (node (node (lf 112711552966797) (lf 9060384808) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 9150566931048665137180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 747674511809495052) (lf 7449731143) (lf 7449731143)) (node (lf 136905574121656) (lf 7305658335394219212826) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 84122774184073) (lf 900825487650652224) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957843482) (lf 1117019159478976552) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350219) (lf 7305541231908302716936) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162395) (lf 1044936280029069354) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 1117018059967332363) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1117004865827602484) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 8559964867118130970636) (lf 128108474425541) (lf 128108474425541)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 94568200896523) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 136349643374676) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 1117002666804592712) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 792718206879088662) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695883) (lf 94561490010123) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 105557411659816) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 1103509462121775126) (lf 53331750395977) (lf 53331750395977)) (node (lf 1810621) (lf 6272640670563140157472) (lf 1810621) (lf 1810621))) (node (node (lf 32437539397651) (lf 109960223342664) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 6510338139) (lf 7305604282303086018568) (lf 6510338139) (lf 6510338139)) (node (lf 3309861) (lf 909835988191756358) (lf 3309861) (lf 3309861))) (node (node (lf 35736342749213) (lf 1008892088639291420) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 136347495776308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 7231862344203410636812) (lf 57731273252903) (lf 57731273252903)) (lf 3244369))) (node (node (node (lf 1368199) (lf 123155503997024) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 918820090991149084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1026943867054456916) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 855780696290476054) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 109960223064116) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 1026926274868150312) (lf 1466531) (lf 1466531)) (node (lf 696403) (lf 134701986955306) (lf 696403) (lf 696403)) (node (lf 3227907) (lf 792724804888477732) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539944263818) (lf 123154362794068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 94565114216492) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 882806691161735176) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391789) (lf 1044957171689521246) (lf 3391789) (lf 3391789))) (node (node (lf 123708011454617) (lf 136349643374632) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912811079) (lf 1116994970223018042) (lf 6912811079) (lf 6912811079)) (node (lf 1071983720075411622) (lf 1044936278015803404) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 102264782618682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 9150566950839874437184) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 7305604288900155785236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1400971) (lf 85769020735499) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 9150449837458353291292) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1117019159479009382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 6272613645666841002010) (lf 958549) (lf 958549))) (node (node (lf 86321931657349) (lf 918836583665713163) (lf 86321931657349) (lf 86321931657349)) (node (lf 104465954029718) (lf 7114227752) (lf 104465954029718) (lf 104465954029718)) (node (lf 991305) (lf 1103490773510832196) (lf 991305) (lf 991305)) (node (lf 3244303) (lf 891809494383247398) (lf 3244303) (lf 3244303))) (node (node (lf 6936696433977169445004) (lf 1035951066443415563) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7121298999747529801888) (lf 1008911876090232884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 828743704692031500) (lf 15504023779) (lf 15504023779)) (lf 3309887))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1035937875659374664) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035269) (lf 8265123239698251857992) (lf 128107132035269) (lf 128107132035269)) (node (lf 893029) (lf 891809493175287828) (lf 893029) (lf 893029))) (node (node (lf 918828892453707914) (lf 123151745089547) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3154468903) (lf 1116978477548781596) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1103490769752735756) (lf 14966989007) (lf 14966989007)) (node (lf 1007675) (lf 792727003240677402) (lf 1007675) (lf 1007675))) (node (node (lf 101715094462601) (lf 1026926277217255488) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399583387) (lf 900814488306352172) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 6124985639985762959368) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 107764488994884) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 1117019160754192486) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 7114227764) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 828747003226963980) (lf 125909316706469) (lf 125909316706469)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 102264783036474) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 119856968843354) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 1117004865827668044) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911055) (lf 7674539171474529533974) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 1008900880973791243) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 119852807651368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 1103472079396962336) (lf 6510223433) (lf 6510223433)) (node (lf 17181819102) (lf 7305676353091263610912) (lf 17181819102) (lf 17181819102))) (node (node (lf 85231410240267290920763402) (lf 981896874993221643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 900814489111822380) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 7305649318299359805448) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 1071965574777389126) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884652048) (lf 1116978479696379932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 8043681238323460374586) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643271) (lf 828753600296828940) (lf 128108608643271) (lf 128108608643271)) (lf 3473749))) (node (node (node (lf 9740205138888510980100) (lf 136349643497592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 774704901304713244) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124496039062568972) (lf 125351439925332) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007699) (lf 999895884366594070) (lf 1007699) (lf 1007699))) (node (node (lf 12013707411) (lf 9328820276) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 109956800512040) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107586579) (lf 12349472891) (lf 6107586579) (lf 6107586579)) (node (lf 3350935) (lf 792727003911766052) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 126452897726548) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 8486484153190006341676) (lf 12819325087) (lf 12819325087)) (node (lf 123709890896033) (lf 7305793433487435923464) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 7674737355146901635140) (lf 3522861) (lf 3522861))) (node (node (lf 1008911880453079192) (lf 981879286968041516) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 927851487757353094) (lf 8412724206189379584058) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273498665) (lf 7674737324360576057356) (lf 57731273498665) (lf 57731273498665)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1035930179077980218) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899512329) (lf 1116998268758081600) (lf 4899512329) (lf 4899512329)) (node (lf 136355080077512) (lf 792721505279803412) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 24740957888517) (lf 1116978478823964700) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318390243469) (lf 9150485866255372320796) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1103486371437723656) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7305631313796454940698) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1026922976333217803) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711622809) (lf 1035947767908483112) (lf 16711622809) (lf 16711622809)) (node (lf 8120967241) (lf 1103509465343000646) (lf 8120967241) (lf 8120967241)) (node (lf 3195157) (lf 7674737338654227218470) (lf 3195157) (lf 3195157))) (node (node (lf 8117414155484147122316) (lf 1117015861950873696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933327044768) (lf 109956800512052) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 56628003282983) (lf 981896879154085964) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044949476249747652) (lf 8412724213885960978504) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693613) (lf 7305793440084505690132) (lf 7315693613) (lf 7315693613))) (node (node (lf 647185) (lf 126450682626059) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 918828887084204072) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1103472078591655956) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 7453340374375221149722) (lf 2105581) (lf 2105581))) (node (node (lf 101715631349897) (lf 1116998269764829248) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221098) (lf 1008900880973856812) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 7674512142180183867400) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473693) (lf 891817191635730494) (lf 3473693) (lf 3473693))) (node (node (lf 14966595743) (lf 85772107841564) (lf 14966595743) (lf 14966595743)) (node (lf 42336097181763) (lf 119853881704500) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003074085041039229124) (lf 7674539165976971395084) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 105563317952576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333122667058085896) (lf 1117015863091724384) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657385143260479568) (lf 7674566193072293806102) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1140957193) (lf 94565113888779) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 136347495333928) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573321) (lf 96768030056484) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105593) (lf 1071953479075741728) (lf 2105593) (lf 2105593))) (node (node (lf 120407194837147) (lf 112157300195339) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179870104141854) (lf 9150485875051465343020) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1008928926708908190) (lf 8781397851398063046664) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 1044939579503476798) (lf 3457321) (lf 3457321))) (node (node (lf 106113677910173) (lf 105563317338152) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 900822187169611834) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 792727002301153292) (lf 131407143526599) (lf 131407143526599)) (lf 3359067))) (node (node (node (lf 110511187370117) (lf 774704907143184412) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 9150359765465805717532) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 136347495776340) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 1044936278686892054) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 125353386082356) (lf 14161207443) (lf 14161207443)) (node (lf 12819308723) (lf 1035937872303685672) (lf 12819308723) (lf 12819308723)) (node (lf 5704818709) (lf 134703463399494) (lf 5704818709) (lf 5704818709)) (node (lf 3211529) (lf 891809494249029668) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 136348502523988) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 21475369022) (lf 9150593961442522431532) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564941984) (lf 8191246156226359771144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473717) (lf 8560226106682844512324) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 102264782405684) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 9150611983537613340730) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 5682272796012252938260) (lf 66527500754985) (lf 66527500754985)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 119856968712244) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 7674521155976508391444) (lf 8121032777) (lf 8121032777))) (node (node (lf 1138699) (lf 837755301926486044) (lf 1138699) (lf 1138699)) (node (lf 1351139264859291660) (lf 1026906483658752028) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 114912724033677) (lf 1117012562409242714) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7674737329858134196246) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465171) (lf 9329000500) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416508055) (lf 1026932871938015272) (lf 12416508055) (lf 12416508055)) (node (lf 6375923735) (lf 134705074012254) (lf 6375923735) (lf 6375923735)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638235) (lf 1035947767908483083) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691323553) (lf 900822184887795764) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 8560289158177139441734) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 981890282084319296) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028745) (lf 918844282260521032) (lf 7047028745) (lf 7047028745)) (node (lf 109412288176133265261412394) (lf 792723704303091732) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 81000834017446539126980612) (lf 109960223064104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 981870486714220572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 666609718919331852) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185273) (lf 792724804217389082) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671546515) (lf 1116994971229945914) (lf 10671546515) (lf 10671546515)) (node (lf 32439015923739) (lf 1117015860944044072) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844702937114) (lf 6124949611188743929864) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277079) (lf 909823893161197610) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 125351439925259) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 112155823800372) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 6272568601973985820684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 10200875019) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 125354526933076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249731208) (lf 9150611991234194735176) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307430383788) (lf 7674755343157132083220) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81605370723245044590002182) (lf 136348502523944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 94565113888808) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 1103489670912180246) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7674755346455666966554) (lf 2007229) (lf 2007229))) (node (node (lf 828750302635262088) (lf 1026930675263766600) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559227) (lf 8412553061706957799468) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 7674521149379438624776) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 936856486444400708) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 918820096091717660) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150469) (lf 1117015860944044084) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892455) (lf 7231844329804901122060) (lf 1892455) (lf 1892455)) (lf 3539277))) (node (node (node (lf 581639) (lf 10201686100) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 774704900767809564) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 1026940568519524436) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 7453250300183650320406) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 102258474123275) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 102261695397928) (lf 3557187619) (lf 3557187619)) (node (lf 123159329751240) (lf 1103509463061299236) (lf 123159329751240) (lf 123159329751240)) (node (lf 17248821441) (lf 7674737335355692335136) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073868947) (lf 1117004867103031372) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581247) (lf 9150503889449974857772) (lf 1581247) (lf 1581247)) (node (lf 6510223393) (lf 891809492369981448) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 1044943977549987910) (lf 3260715) (lf 3260715))) (node (node (lf 106113677893785) (lf 123155503644712) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026932878448541828) (lf 1008908577555513402) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071984270166999206) (lf 891809492638416908) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 10201415732) (lf 15235080355) (lf 15235080355)) (node (lf 7047028807) (lf 1008911876090396736) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 6272586620770541846548) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 614411) (lf 1008892084880637963) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 9150422815860589019164) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1117015860944126048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 8560199059796312801302) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122309) (lf 136348770959412) (lf 46732801122309) (lf 46732801122309)) (node (lf 104465954128038) (lf 123151745450024) (lf 104465954128038) (lf 104465954128038)) (node (lf 991317) (lf 134705745166440) (lf 991317) (lf 991317)) (node (lf 3326221) (lf 8781695104366632828964) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 1117012563684425818) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 1116994970222805044) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 6124985642184786214924) (lf 6913024035) (lf 6913024035)) (lf 3162431))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 981894680130830408) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 1026930672914825288) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742821) (lf 7305658332095684329492) (lf 7315742821) (lf 7315742821))) (node (node (lf 774704907278172292) (lf 9328820264) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 9150593952646429409308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 96766419443724) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410180968632) (lf 7453232287984164061210) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101715094462613) (lf 105562176651328) (lf 101715094462613) (lf 101715094462613)) (node (lf 11585104749883086422042) (lf 136347495776296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350171) (lf 5534689829625983565832) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 7674737340853250474026) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 1117018061242564708) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 119852807913524) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 6051225687487578062860) (lf 128108474425509) (lf 128108474425509)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 94568201674796) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1008926173499752538) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1008918473160163404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960495) (lf 7010456384819777716246) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302663) (lf 900814492534374444) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 109955995041832) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 765696607303057434) (lf 5436448841) (lf 5436448841)) (node (lf 1153055660864929980) (lf 792724804620042272) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 50031738724379) (lf 1117002667811340360) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 8043645201829859950636) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 792721504474497032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 936857585956028486) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732817) (lf 1026906487148806172) (lf 35736342732817) (lf 35736342732817)) (node (lf 97926681115943860034904068) (lf 8043645209526441345082) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 7453223273088327909388) (lf 61029808136231) (lf 61029808136231)) (lf 3260753))) (node (node (node (lf 1630343) (lf 125354527219812) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 1026906483658653724) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1035951066443415636) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 882802294054748182) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 112155286732811) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 105560230330408) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 909820591069544490) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 7305658340891777351716) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 123154631229524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 1116987273641623596) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490641) (lf 891813890416492552) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 1071984267011932264) (lf 3440941) (lf 3440941))) (node (node (lf 864779649745649816) (lf 94568200962092) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 98531217785703672605851654) (lf 8412697184591615311930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 8560145011103226118156) (lf 1908841) (lf 1908841)) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 981886983549435962) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 9150593972437638709312) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093924) (lf 6051252713483388846100) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1663115) (lf 1116978477548142599) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 8043681221830785957916) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 134701181263908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 828750302701420570) (lf 958517) (lf 958517))) (node (node (lf 702645114753925252) (lf 102260219002891) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 104465551376534) (lf 136347495596072) (lf 104465551376534) (lf 104465551376534)) (node (lf 6510256201) (lf 1103509465208782916) (lf 6510256201) (lf 6510256201)) (node (lf 3260687) (lf 1044931881714122790) (lf 3260687) (lf 3260687))) (node (node (lf 8117288054694580748428) (lf 1035951068926492768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545776) (lf 1026926274868150324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 109961364193352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 8412697192288196706376) (lf 114912455598217) (lf 114912455598217)) (node (lf 893005) (lf 936845489449074708) (lf 893005) (lf 893005))) (node (node (lf 7527046286980775231620) (lf 125353386082344) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 837764092583575592) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 1044912087619141644) (lf 16040730831) (lf 16040730831)) (node (lf 1007725) (lf 7305676349792728727578) (lf 1007725) (lf 1007725))) (node (node (lf 88520954912905) (lf 1035933476472012864) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 918828887084269612) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 792714907404632072) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326235) (lf 108864000622662) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 136348502524010) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 136347495596084) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132901) (lf 7231817308207136849932) (lf 130307766132901) (lf 130307766132901)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 102264782405643) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 1117012564556841050) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 9150566957436944203852) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 792721505414021142) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 1026915279751708683) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 123151745187880) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 134701986873376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181819070) (lf 891809493980594208) (lf 17181819070) (lf 17181819070))) (node (node (lf 85232590957989897410068490) (lf 1026932871938015243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 8043681230626878980140) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321375) (lf 6272640657369000624136) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 936859784979284042) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225552) (lf 94568200896552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840344261) (lf 8265042167208377647162) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 7010510422517748121612) (lf 131407277777095) (lf 131407277777095)) (lf 3490133))) (node (node (node (lf 79791760605864921497911300) (lf 136349643530360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837765199746654346) (lf 7527046286976412385308) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124497688531337228) (lf 1117018059967332436) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007667) (lf 1044931880640380950) (lf 1007667) (lf 1007667))) (node (node (lf 14161191059) (lf 119852807651339) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 981894675969933352) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569923) (lf 134702926528574) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 101166882258980) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 126450682986507) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 981879283881033772) (lf 1564847) (lf 1564847)) (node (lf 141302345375905) (lf 7674728314962298044424) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375413) (lf 8191246189211708604484) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880453062808) (lf 1008900884732313644) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8486430125394151096454) (lf 8486511182484352008250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032807) (lf 8191246158425383026700) (lf 8121032807) (lf 8121032807)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 102264782798906) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 918844280784126024) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 828750302298767380) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 42333143932933) (lf 94560953106443) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577765) (lf 918820091528314908) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 1103489669972656136) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 6125057707475405668378) (lf 991351) (lf 991351))) (node (node (lf 85772108734596) (lf 1035930175722176523) (lf 85772108734596) (lf 85772108734596)) (node (lf 136902151184537) (lf 119853881704488) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794139) (lf 1103509466953613406) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 101166882308138) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615890572) (lf 1117015860944044043) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602263833815416992) (lf 981894675969933364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1035953273856082082) (lf 7674512144379207122956) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 85772108619804) (lf 4630585349) (lf 4630585349)) (node (lf 10846892702916925472774) (lf 1026932875427872844) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 936859236700815496) (lf 1008916274808094792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 7674737328758622568468) (lf 7315497005) (lf 7315497005))) (node (node (lf 385035) (lf 126453166161960) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 94563637493800) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 134701986775060) (lf 14966972615) (lf 14966972615)) (node (lf 2105565) (lf 7305793443383040573466) (lf 2105565) (lf 2105565))) (node (node (lf 720660063086346376) (lf 1116998268757737483) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855787295844221082) (lf 1026915279751774252) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 792716006916276232) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 936853187909517374) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 774704908015599644) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 1117012562409111604) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229092) (lf 8559982881516640485388) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342667))) (node (node (node (lf 1105927) (lf 109961364430920) (lf 1105927) (lf 1105927)) (node (lf 1333122667058069512) (lf 125354526982244) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 927853687049044106) (lf 1035940071595622476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317522370664) (lf 792723704437309462) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 2214731789) (lf 1116987273641295879) (lf 2214731789) (lf 2214731789)) (node (lf 12886352046) (lf 900822184887795752) (lf 12886352046) (lf 12886352046)) (node (lf 123709085556937) (lf 134701986906148) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105569) (lf 891813892027105312) (lf 2105569) (lf 2105569))) (node (node (lf 102814874558611) (lf 112159515033676) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179320012783646) (lf 918828887621337132) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1843297) (lf 792727002032717832) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 891820490707484740) (lf 3522857) (lf 3522857))) (node (node (lf 123705863954589) (lf 109961363914792) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878649893058) (lf 9150485882748046737466) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143526567) (lf 828755799320117260) (lf 131407143526567) (lf 131407143526567)) (lf 3440987))) (node (node (node (lf 83572078723204) (lf 85770967089180) (lf 83572078723204) (lf 83572078723204)) (node (lf 24741897609229) (lf 900805692213329948) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9150593986731289870426) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 7305766419586253045782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 125351036878859) (lf 12013756563) (lf 12013756563)) (node (lf 12416606375) (lf 109958276907048) (lf 12416606375) (lf 12416606375)) (node (lf 12544308434414017740820) (lf 108863463317574) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 909823892758544420) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635340) (lf 136347495596043) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 1026915280154820652) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005126304) (lf 8560181037701221892104) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506485) (lf 7674755370644922777670) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 105563317338164) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 9150620990736868098106) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 5903633724897170210836) (lf 8121032805) (lf 8121032805)) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 123155503644724) (lf 15235063971) (lf 15235063971)) (node (lf 5436416071) (lf 9150485886046581620800) (lf 5436416071) (lf 5436416071)) (node (lf 8121032745) (lf 5903651739295679725588) (lf 8121032745) (lf 8121032745))) (node (node (lf 106507) (lf 864776894657298443) (lf 106507) (lf 106507)) (node (lf 11068532857727317475340) (lf 1035913683047710748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301325) (lf 1026943867457142880) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 8191246163922941165590) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122323) (lf 136347495333895) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819259559) (lf 112157300195368) (lf 12819259559) (lf 12819259559)) (node (lf 12618104422855913029654) (lf 134705745100904) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 119853881704459) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171377) (lf 981886979388424244) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806307) (lf 5682263784414951669772) (lf 6778806307) (lf 6778806307)) (lf 3473723))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1026926278358106176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 9150503904843137646664) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288167125515646877738) (lf 8560027921910960783380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293049477) (lf 112159246352424) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 1008892084881096732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 693631316683603980) (lf 7449731147) (lf 7449731147)) (node (lf 140754200461544) (lf 828753601236353050) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 711652314142883974) (lf 1116994970222805003) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 1035953265466703912) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696388194831515674) (lf 792710509358055432) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293463) (lf 936845490925469738) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 1117018059967332359) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 981896874993221684) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 7305586270103599759372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 10201686056) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 126454038577236) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 1035937872572366920) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8781695095570539806740) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 136347495235595) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1116987273641295912) (lf 11745452199) (lf 11745452199)) (node (lf 5436465229) (lf 1103490770423824406) (lf 5436465229) (lf 5436465229)) (node (lf 1941725) (lf 792723705108398112) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 1026930675532202056) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 837764095804915756) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 8191029983444245594120) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 1044942877501489220) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 85772108202012) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 1117018059967332404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 7305631306099873546252) (lf 61029942616135) (lf 61029942616135)) (lf 3178833))) (node (node (node (lf 1122439) (lf 119856969080922) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 85765396955164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 119853881704532) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 7674611229068567592982) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 105562176487476) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 1116994970222805032) (lf 3557187603) (lf 3557187603)) (node (lf 123159329734856) (lf 134701986922534) (lf 123159329734856) (lf 123159329734856)) (node (lf 3187075) (lf 8560181050895361425440) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 119852807913483) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 1008900880974118956) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457250336) (lf 936845488643768328) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 1044946176573243466) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938201) (lf 125354526933032) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026932878649892996) (lf 1026922976333430842) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1044962122311188646) (lf 1044931879969292300) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 136349643374644) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 1026926274868314176) (lf 4899528713) (lf 4899528713)) (node (lf 128108608659657) (lf 828747003763834900) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155211) (lf 1026906486007955484) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 8043645193033766928412) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 9150621013826612281444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 8560226081394077073430) (lf 991349) (lf 991349))) (node (node (lf 10182981046450943836164) (lf 864793392096739386) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104465954128022) (lf 125351037141032) (lf 104465954128022) (lf 104465954128022)) (node (lf 794697) (lf 909831586185822270) (lf 794697) (lf 794697)) (node (lf 3162383) (lf 792727004045983782) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638229) (lf 1026943869403299936) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197695665) (lf 900825483422728244) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181459523) (lf 6272559594774731063308) (lf 7181459523) (lf 7181459523)) (lf 3244351))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 1008916277895102536) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614601) (lf 109958277005384) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742797) (lf 7453232284685629177876) (lf 7315742797) (lf 7315742797))) (node (node (lf 918820095354028164) (lf 119856096297000) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8707709976289488437388) (lf 9150611967044938924060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 134701986709516) (lf 14027448523) (lf 14027448523)) (node (lf 1007723) (lf 7674593216869081333786) (lf 1007723) (lf 1007723))) (node (node (lf 88520954929289) (lf 105558753935371) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559979) (lf 837764092583641132) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 5682263782215928414216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 8560181056392919564330) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 126450951569419) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 123151745450036) (lf 14161600707) (lf 14161600707)) (node (lf 130307497681093) (lf 6125012663782550487052) (lf 130307497681093) (lf 130307497681093)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 10201653300) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1026940572009267290) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1026932871938080844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 7305604289999667413014) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433735) (lf 918828887084204043) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 112155286732840) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 909811794976522266) (lf 6510223437) (lf 6510223437)) (node (lf 17248805055) (lf 7305658338692754096160) (lf 17248805055) (lf 17248805055))) (node (node (lf 50031738740763) (lf 1117002668079775816) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 8412580083304722071596) (lf 12684992669) (lf 12684992669)) (node (lf 15101321435) (lf 6125057697579801018376) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 999907980739330118) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 1035913686403563548) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342723) (lf 9150449853951027707962) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798918) (lf 6272640659568023879692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375445))) (node (node (node (lf 1122313) (lf 126454038847590) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 85769020833820) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386436) (lf 123152416637012) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974899) (lf 891809493309505558) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 9060384820) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1116998268757737512) (lf 12550824099) (lf 12550824099)) (node (lf 745555) (lf 1103492970789290026) (lf 745555) (lf 745555)) (node (lf 3260675) (lf 7453232293481722200100) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 125353386082388) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 8265123224305089069100) (lf 1564859) (lf 1564859)) (node (lf 123710025113761) (lf 936849886690279432) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 8560181067388035842110) (lf 3457325) (lf 3457325))) (node (node (lf 1008894837821505688) (lf 864785696656195628) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 113812943986883) (lf 981886980462428218) (lf 113812943986883) (lf 113812943986883)) (node (lf 7047274597) (lf 7305793435686459179020) (lf 7047274597) (lf 7047274597)) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 24741763391523) (lf 1008908581313708090) (lf 24741763391523) (lf 24741763391523)) (node (lf 44535120437257) (lf 9150611986836148224064) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 6125039689778361270292) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 1116978478555529244) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8265042150715703230492) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 1103463281693196296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 7010483408616565243930) (lf 2040053) (lf 2040053))) (node (node (lf 85772108734610) (lf 981886979388424203) (lf 85772108734610) (lf 85772108734610)) (node (lf 12953526425) (lf 1008926169741606952) (lf 12953526425) (lf 12953526425)) (node (lf 8120967253) (lf 1103496271203270726) (lf 8120967253) (lf 8120967253)) (node (lf 3293455) (lf 891813892429758502) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615939732) (lf 123152416636939) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 1116998268757737524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 1117002668952191048) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595131529) (lf 981894677043822664) (lf 128106595131529) (lf 128106595131529)) (node (lf 892973) (lf 1044931880506163220) (lf 892973) (lf 892973))) (node (node (lf 253969) (lf 125351036780555) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 864785690750451752) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 693635714730115092) (lf 13893198023) (lf 13893198023)) (node (lf 208915397509228) (lf 7453250302382673575962) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 101715631349909) (lf 1035933474257109003) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911211163) (lf 94563637559340) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 7231790284410349322248) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 114361558761552) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 136347495776267) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 1026940568519524404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 7305604284502109274124) (lf 128108474179749) (lf 128108474179749)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 102264783069242) (lf 13221666949) (lf 13221666949)) (node (lf 1333088032240467976) (lf 1026943870544150624) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 7010483406417541988374) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 1035922479140667403) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 125351036878888) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858317001) (lf 101165808181280) (lf 114912858317001) (lf 114912858317001)) (node (lf 17181687998) (lf 936845490254381088) (lf 17181687998) (lf 17181687998))) (node (node (lf 87421711769747) (lf 1035940071326973963) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244511) (lf 8265042159511796252716) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070927) (lf 792724803009429512) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 1044946176036372554) (lf 3326247) (lf 3326247))) (node (node (lf 10625756967207516209168) (lf 10200973352) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 112713432342661) (lf 8412616119798322495546) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777063) (lf 7305658327697637818380) (lf 131407277777063) (lf 131407277777063)) (lf 3539285))) (node (node (node (lf 9740205152082650513412) (lf 85764591550475) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 837764100167843978) (lf 774704903452196892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 126450951569492) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 1071953478404653078) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 119856096297012) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 1008916274136809512) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569875) (lf 134703329181764) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 855780697230000164) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 7114227723) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564831) (lf 9150566939844758159404) (lf 1564831) (lf 1564831)) (node (lf 1153045214564942032) (lf 8560172030501967134728) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 8560181070686570725444) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 1026915283241828396) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 9150593969139103825978) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274569) (lf 8560181039900245147660) (lf 7047274569) (lf 7047274569)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 29139809902597) (lf 1116994972370796602) (lf 29139809902597) (lf 29139809902597)) (node (lf 7047094345) (lf 8043699260418551283784) (lf 7047094345) (lf 7047094345)) (node (lf 61030076604459) (lf 7231844334202947633172) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 94567328481320) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 8412634117704157593628) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1103490769484300296) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 792723704705744922) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 102263641948218) (lf 1237015) (lf 1237015)) (node (lf 136352328261784) (lf 1117012562409111592) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 855780697632653354) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1117015862219309152) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1008916274136809524) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 8191020978444014092300) (lf 1876069) (lf 1876069)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 85772107743243) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1117004867975446604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 9150593976835685220424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 8191246162823429537812) (lf 15906676941) (lf 15906676941))) (node (node (lf 385031) (lf 9060565032) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 981879282806915112) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 96766956363796) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 7453376403172240179226) (lf 2105533) (lf 2105533))) (node (node (lf 828750302635278484) (lf 1116998270033264704) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 855787295844155546) (lf 94565113954348) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 828744803935240200) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 1044939578966605886) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 85772107939868) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 1026943867054456884) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 6051252709085342334988) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440973))) (node (node (node (lf 73735) (lf 112160387686476) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 1117018062114979940) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 9150621000632472748108) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317522370640) (lf 792724803948953622) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 5435957261) (lf 1116987274648551468) (lf 5435957261) (lf 5435957261)) (node (lf 12886352044) (lf 102260219002920) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229322191048) (lf 96768030105636) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105537) (lf 1044936279357980704) (lf 2105537) (lf 2105537))) (node (node (lf 120407060603027) (lf 1117004865827602439) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575611) (lf 8043699245025388494892) (lf 12953575611) (lf 12953575611)) (node (lf 6510338129) (lf 7305676339897124077576) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 1044942878038360132) (lf 3162411) (lf 3162411))) (node (node (lf 106113677910169) (lf 112160387203112) (lf 106113677910169) (lf 106113677910169)) (node (lf 918844288368394372) (lf 8412634134196832010298) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 127008828350631) (lf 7453250294686092181516) (lf 127008828350631) (lf 127008828350631)) (lf 3473755))) (node (node (node (lf 109960357789828) (lf 85765396856843) (lf 109960357789828) (lf 109960357789828)) (node (lf 1351104630041640972) (lf 918820090991247388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 1026940568922259546) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 7453340372176197894166) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 126452897726516) (lf 14161240211) (lf 14161240211)) (node (lf 12416606359) (lf 1117002666804314152) (lf 12416606359) (lf 12416606359)) (node (lf 778311) (lf 134703731834954) (lf 778311) (lf 778311)) (node (lf 3260681) (lf 936845490522816548) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 136348770959444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 21475368992) (lf 9150611975841031946284) (lf 21475368992) (lf 21475368992)) (node (lf 1153045214564843680) (lf 8781541966586139164680) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522869) (lf 8560199086184591867974) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 109961363914804) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 1116994970223198266) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 792716007721582612) (lf 7047258185) (lf 7047258185)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p30517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfee03683fa8f271f943c94751857206ac191902f06ba0e6e3a8881d0f1d0e4e1cd86bf07251ef63ca87bca1ff012c80250e180924382395c8290e550486074812080fb01ac03e90fd858243ee18b82dca1f300bc1f250f78122070487250f585820b627d3c20104651e4609181008463080411847618ec209aa38ac0931f4d01fe033804b00fd0316062871510121e441ad50f3808e3f5a878c715018943be099807ca1db012c7eb50ab80c642aa875c43100fd43a625880d8a1cf13bc7d750e589660362871c12f00d2049c00d9076a1c304ac03e50df858a0b72825c05f018a017c82550dd8f561be286dc05f011a1bc48614819903243663d0879f06fd435e23284e0a11f423c0ea50d587461142869c7ad0f7320ac3dc50d181260afc06c445f812a117a387c05f018a1c3c41486f900ea001485d4463812a118a867c06b05820362866c41709a9432e06b82d8a19300dc052504da09a0312863c6fd0ec5430e24d805f0746430a862c05f2187102c1f64713818a1c4c37e80748e331c6406250c181a60b62228c61f08a11bb602f86eca17f1c3c06250bd86460d7285dd031047d42e61a98314a16f017c127803b00e142d602f803d083a01ca859c19f01a642c61ad903986f20b723aac05f20ae1f943aa823d001e001481c505780be1c043939056a09b413412150af90121e42856c27b05ad42ae07681a901160c8c0a9909b0e461cba81ec015018a40f437447678fca1d9a854c069038a049a3d3c81d0f4d429e10182aa8f6b1e543da50a587020b72399c7930fca1cca851c05105264286101822c8e231c44062503f8646031481f8152a13f0c041cc509d8dfa1c2284dc0ed0241099e1918266a13313bc2a58522a12f034c16e50958116099a3bcc77910461e641bf5093820604f23c1c8310f05424602f80e103460744090908f8e461d121f9c06d09620e941f9508d80aa0462845c2c105b9418e047829b20c542260f58580a10f2834842ca4902162742841c6a321031adc40f8831105d41fe3bd875b902e1d6a410c82310411c5e38b80c4a0fb1a5417182f4a0f707a41cc507985c60bca83bc12f00f941d625a80d8a0cb1a548325073827641c61c181eca0cb0b8c832506f84d21d86062903d0ec11d7e414875ea0db07f42e68244a0d720743a850698e8a1bf640e86fca0cf0184090506585e64074194478190761e02383c82b0e0d3ea633e86b71f52206a831c05101594166045806303fa4164134874f20c320ac3b0504da09a1d42824c06320b11d360d08173018a028c38788290e091bce047804701591bc63da80c50de61c62373c74d0eaa1b9c37886f90f6641223d7c71301891bb6062870f0e261b9c37686f90f5e41268248074a0bf03141f6871320bb20743d7505b8eaa1f943d9505983fa08fa82bc0710006048282ac04b1fa1414e04a9051895e0362827d04b01891c8e40e8722a09b2074389504b8e2a3fcc0905049800e0fb238fc8290e3d411e038902d818a40b437c473190121cc281ad0350e9941160d48120a087183c119504190521d32396c82b0e591eae41487aaa07f1cb481ec82b0e2140ee3a081d282d702440b547258e4a20243a95039824201c481bc71f206b20a437c471b90561c6a11bc093046d3f9e04a8fe6a0671bc43aa47ff90621ffa818c755018a1bc438b4237859209d2117c22f003a08da817c1fd047940b6414870e8103019c04048158cba1bde37b8814a05701b41d283f6a053007c018822c9f7b01347de482d905a1ada0b6c09102d9407680e8780a04f082c106868aa04b05340bd5023903e1dde41887768deb208437a879906f5407e35b8567203e20ba354c6970dc60c643545021840a00ca80fc8310fcd407641d8774a0370bd4103c6b7040e1de23e8c8230fa11f6e3ed883b0e6d1f3e3e7901990761f6a80bc33d067e0bbc13950158e72404e4118778a02300b4017859ca01f08441658272a01b0d34366500b858e09ca804c33d0682024c10182c904e5401e1b0833ca00b019c03e5003812a12dc1d684628d5b1b8435650019fee360c2068d789fff0d1c1a0478d90521e327fec06d0d16177c1fd4ffb8dbe3fe61a586cc83df03540f74ff7883e101c6be4ff580da0fca7f9c8090e49174e2e9868a9fe3032c06880329fdf18cc7f6c6910b523fae35b87f1040f208c4194205840a081c3454fe980da12dc1f94fe78972118a7f2c13702293f8e26080d89fc303d427c4fdf8a86124a7eec4b31fb706ec2ad4fd98dc61ab27ebc067027601f27eac543092d3f4e06681f09fa3019c21c807e9f9f190c3664fcd8d2e1ab27e5c6970d513f2616e80d303e13f1e033807e9f8b019c21b807e9f870e3416e45758aea15cc3664fc18ada15a43664fb9812a0e9c7dc4fbf896201b421383a507e93ef6033843500fd3eee03384b1085e0fd27dcc477095e116a7dbc4b1085e0fca7dac6b706f620bc41887969f67151c1a786cc9f63151c3664faf8d6211243178fad8a423eae35b87db1f5320ec4164fa7859609d27d2c6b10c5e11243124fa38d1e1a8c2d2881f0fdf20c43f74fa185023e7e35b876f102e20d27cec6811f37190c7ccc5430d993e5e35884490a4d3e5607a80ff032d3e4e26d80d89f2303fc0b44f8f8c6e198a7c6c6b10a9613bc2904f8b8c6a11ba7c4c63705013e1e26684d318ad) (ReplayFast.packedGroup 6 0x20ca295c52b232e2242295c52b126e022404691870e761cdc39f87c1203246644c286b10a4e199c35b452b81120234334891d06c21b5c2a4919b130a14fc296852b12ae334466790592315466e044808d0d6214943f091951065465e044808d0a82151c4ba898512ae460c8c587c10fbd19a63598089011a022c8cb832b065a0d4c33486d7103620b42a487c1203214944c29199a31614fc4ab51978f161adc8cac69312e9464e48e890123230b8c196518d840609ca402c629100a46348c589570c7e26bc8c289a0a3170234043918aa31b18a4046808b0f8226bc35786270cca206a8c2c08d01164612402c629011a021c40288030f864634314863f135e268435786911035463e4108800a31b255c8c5c4cf08e1461e0448087230d46260448087069222448c3c1cf02f946162c28626a30713b4293417981120234043817908e246063e0873aa2ff018c3d9905d20661ebc005823ea2fb023c06c517b803608b28bcc053015d45de22f8463074e3f528bac055046545ce1d1841121bb0fb486e8074a2e306ec872516f807e018406e916d02421c7c382516d82ee02828b5c699046545a62a2819ca2cf00f420283ed21ba01ca6fcc40f08363d0a6f8cdf90b9a37c28b2c047015d458e16284b50cad458604885530a9e03640108168a2bf06f407b8166a2bb190c24a457f8a623e422bcc57f0d7a15e2898c0a12262074a7e2c04d1f89456e0d79066814b037c020846d014945660b3816b01fe14d28abc04f0231176e28e855a8763176c34543af87620ebc345503f81160ad481f476181160ad41918760a2ab40d411f4725a1361c9411e439187560f7a1c5c39107161b328a9c4b107e945461a782d6a29f06dc09350eb83f243ac85b514d88520fd28a5c56f03e545261c386cca28f00dc20b846d00e6451684e80a2a0771c7c81d51138092444a8a1c13321fd450616282d8a27f0e1489c513d864606ac0a9513b870244e616182dca26f0b0c0e390e49fc7071c7f151358aca1352899c1d3014644c63838742a25f0eac1f1512d897a0fea7f1c2d11fc544ae25e83f8a25312f47fa5127805a0462892c2e3064d448e23680a2a24300c4119511f89623fd288ec56503a5446e2ea83fa85470a8c15086cca2331e9423283c8a22f1edc81d511589f6043a889c139200944461d283faa21f008c116510d8b8a0fea885c6fd00e943ae37c9041047943a61cf83eca1c312c41fd42a9897e0362152c2a90d920a9286dc3a508520f8a86ac0510542064405650cd8b6e0f8a848c3792121432680c8520a18b16dc11750bf8d6e1e7c1be43ab87560ea434550bb80e240dc822506d8db63f2a832c1350092401282dc43100fd41663e1883281df03bc093419589ca0654270504da0b60fb2800c06321753fde031904c8e9b03743a64f8b8946436a373c0650dcd1d46031875084cf022c133483b81c64332228c08d08a120e604690d4906f019483648358bda4002090c1a3024120c603690ea905f01b4874482b893a4312414c0872191208e1599058903b1acc832481780aa08b2406c4211fed01d602f807480e3017c038407780be01da039c05f00e501e602f80788c4b1abc31246278d5e189a311c6af0c45188635786208a4b1ac429245218d6214822d3c6910b4d054e0448152847b018c11e40a5810e0292134c08b04d10556044815487db01941f640a1810e0282227c08d089d09060318240848b018c122423f80c608fa121c06304851136046844c8147021c051480b899e3e2a17bc69505ed0bd634a82f485f31a5417c44fd8d2613f2179c69505e509ae045826a8d471a3c35143278d660c9a293c6b10a4d148e3588522865b1acc196432b8d660caa194c6b3065116a634885a88b471a442d145a58d221692404c06921c11fe641187f88fb3208c3ec47f190461fc23f5c831105d1dae418876a8dd72074375471d903a1c723dbc829217d1e8641487b68f3f1e843cf478b8f421e2a3bfc7a10efd1dce3d087728ebb1e843ae473f8f421cfa3f0c7eb0fc11f563f587d48f871fac3e1473d8fd61cf2401c81710051f0640b87c08fe7205c3f9467d907619f23fec83b0ff91e563ca880c8f531e543d447e58fca202a3fdc7e50ff51d2e3f2874a8e8f20243a346e990561ba23d2c82b0f491d2641587488d6f20e435b4833906e1ada417c82f0d6d206e41a86b68ddf20cc35b467d903619f200ac6ef00291bae37580148dd31ba400a504581da01848224fe580aa3f92884c047200941e634a9078a1331ac484c507780ce41da839c1b920e5403e049900ea017024c80546ad8d2e1ab27ecc6971fb13ede0368fb688b7025422d40b5811e02d2058c08f016116f634c85bc88bb025422e4461812a1182126c06b049909e6049827884e3024c1384273812609ca13ac09304e909de04982768d4f1a5c35343f580da0fd2041c067010502be04780ae815b023c05640b3811e02ca093c069024d16ee34c85ba8b871a642e145bf8d3216fa2e0c6990b811aae34b86aa9f2302447c84169812205a20b3c09102cd0fde03683f687f301b41fc4fe9875a3fa2883c6dd0d99441631f86cca2071dec3b7c8170edd06562448574832706543658192a1df011c03490ee9f371b941a58f9aa203190c246509b8356018c84d4fdd8ade3f72817c5b707c106360c6804f0239)) (q (ReplayFast.packedGroup 6 0x4a7e174929d868e0cf294dc1f925330aec11f529787da030c11f510b89aa442c3e55295808e0202949c7a70f754a467f883f4a51f12fc1fa528d8bb247a2945c2c7051e0b62944c3a708b54a1e298816ca50b02b40588fb186923ec2941c51f02a94a060d982bd06b949fe03081b10e2d49f60c180aca4f70ed434552798566091293bc05707c9061e02a85c0823b061c08e527589760ed422e527383ba495a938c81b10061882937c8030fbd46b61a291aca4db28244e6810b148949ae034806703d604f2934c83d10c2042c427526780d6093401480d8a4cb207c3f785a2a4c71f6c0be5261868a1b3292fc63d08dd3fe63728ff8a1c311048708444a4bb0124040525b8cf20bda92cc5850b45495e2a2857ca4370d9490d507b8d921aec83d52558372470a929c6c90d8e06640cb804f016149162c99244a0b3206c3e084749017416440552518c921624310524f869e190c05582aaa49b0f441ec8032a1f3006c87c524b842a48b634a922ca4931fc44095247936617e44645155a2aa01d2922c60f0b75490e1a986d4a4832434085889aa47f160c3488fa8a47b025404885410a7148ee0f5813ea47313742c05237811e009c00c80910232066a70ec5470925383e70e8e0f02e6364a706c53d1c1948d6047809305560a943209208a4671fcc3bd5229869a023c0489228a463404c83c522f9c2a05cc6c55199a3321ada916c20720f1420634790809c3316142d24e0d812a02442a785389b83024c7068dc102e605d470c4dc19c1a023c0498d8f02e23702840d0812457181c35152298a8a07a40cc52278bda16f2912c4490c41488e30085a4a44311242904dfd9082214408588649bf737ec6c281731bf9487e2778f96a43b1804464521b8dbe1b5a90cc5d10d15485e34a890ca42b206c37b865aa42745ac1565211902a206a749c81b0fe6168a706c08f012602446d88e9302ee3832907c8030c454836155920b81920b728b9c4a322e5482600c80290465481e4028622a40b206c37b865e92bb18ac31a895ca4071acc3f551ed8d6647b2900c635106547fe2728492a3fb0b8c80d51fb806e4276039909d105147e60f283969b7705dc0b88dbaa3ef032416c51f58fde1fac33885a4a3e70b1c104824ca3e342d481b9066a3df0b048f451ed8c6209844168781064d083e10782110d1547ae35f86b905de1a2c1088340a3d3080412651e781620d3c057514d874a45328f2c08d094a1eda754cead08d63aa28f1c2b903661eba8f0c0e31dfd477e0df833702cd47760dc80d8a3b70e3416f51d9837603628ebc4bf07f1475625884e084e30afc145820304e1474e31991a6a3a313b429145a78b0a169a8e7c46908ce365a8c7d18f0c45473632e91cb8dee20928e4c4fb1471471e30f844e82a706a40768152a38b13b47d75115808644528e1c093059203627dccfb91b35470607480ed1b0d46fe07e816ca18f431c84a51bd80b216dc11951bb80b200ca8dcc6dd0da546de2cc868aa36b0ad40fe824507360d6a8d9c4ab0b8e0fb28d8c0d7049a00747e3519d896e46728d7c35304be0cea8d6c35f05d20cea8d5c5470156067256bcad715b618045e34ad78c0e17f456b51a98bf219728d3c5830b491b8e37186cc823b03c40b34117823a006c08b51a58c261a9a8d1c63310594686349881aa33f0c747e5519d875a0fd28ccc73f02fd465e3f8880087cf1a5440d43dd87ba007c1f3519390361bdc33151898faa20ca4d8c7c108e526be3169184934318d48c549938c6220b43fe8624930b206c40186268f0b1e14809907c92af15044ab49758e7a20ca4abc1610a6d235e2cb80328e77133c334c63508e114ae2cb859500650cae19586dd132614244ba432b8656264c29587df0fc61f843b7878b0e76261429e88d7135e1abc33448d7935e14ac3ef88030c520cac4c9873b130a153c046808b0c4a191c369473b8e7614ac3f1878b0fbe200c3b787e1135e18ac8c289a112ae19044d888d692af1ac4334473b8d6214ac3f0832b1326150c4ab89750c6a1a4c41946698cd218dc31988d71342462434c86cc8cd3021c04586690d9a1cec8c4c08901160d1c8c949b18a561f7c3b78937810e022c1424891868e1b320eec1dd01b11cee14288d68a570cac4c9852b0e7626142a78890923b042c0bf4901898a15da45dc2d10dad224636b86d305a2195c25a8576900b200c40d473b811202348cb452b8112023429e88ba86570224046852b0e760cac3c487e112010cae39d852b065622442a3880486571cec2958089011a0cac49b91870e6e4064480c63512ae14fc45dd19713090cae39d852b0112023419586d70a9222ec39b90190a4a261429f880491770224043817f1202042c4ba48058c6a255a39dc52b13621cec48e88bb11222014044808b0d32462446b8ffb120224dc1719187065a46563c08736a31318dc295473b8a5620148c489a10d321b341a3873aa31318cc29548bb8a5622ec4d8c633134122ee29588050d321b341a7873b8c6e235a295c8050a56466449b9195123a26c4043808b23120d1c39d88d712021dbc143821b117546568ca86b30112022c8ce51998112022c8cc891d0d66240434a919aa33b24048cdc82d05c61e041965199900a14ac1a289b18d9a1a5c4ba851713610cae044808b06a60cac1b0891ca32f460c4ba46698d1a) (ReplayFast.packedGroup 6 0xccc69c841b1c750cce20784011a6d08d608e818f07fa0344034806709be151c11a92c7066604f418e8fd2846b063c1fe811d01a24b9c26f411d823a13fc824806d00d210842808e84831f047411a818f070e13fc824438780da103c985418f870e103c08e8235070e325c977854907fa01b47198df9031e0e2a68bc6a320460bd264bc387046a103c9574387846a019c6b092ef023a0e1c11a806d00ce35941fe8549031e019c2008d6307174c148a89106831f1afc0c7857a870f08d40338d34846b0ff406880cf00da019c11a8387071634e464b84011a6e0b748a88d1709c90e2e11a840f0715345e7fc82d88717047403680690a0238021c3c06d070e103c979438780da019c69d8d38846b047411a838b1a2e0e1c95e438b8d8a1afc364854907fa034406784e50af60e2c16e4235823a01b40348067046a34fc0368069081e140473c4d1780da35bc40bc40f08423d8211ac11d046a0e3c95e42358a920ff4068806d046a4b049828137102e15ec272840f1a2e105c68942358a920ff436682350af64af41fe92ab00ce4ab49638407063a4b8c7c052ad87fa4aac03690491c7e4b8c18e92c6a09301b403480670a02350a7c0c40d081e360a11ac6cd01a2033c0668137071a07cc2bb84e10c860b6a08ec235081e0472696c1fd2001210e17c856da46616a208ecd2d25ee08d42b683fd00da008c08e8e3f259e106c2108f731ec24c2495685811e1204dc42143518566412208ed2f71a5a08d47c0856f0ada01a4033811d0286144c7e58872823b08d4212841b25ee34b47c085690ada0ff4036811d06a23dda8a8c0d125f90d460368d1b01a2033c01080171ea20d4427084830d9a0e1c8a8811486a3033c87d411d846a106c97b8d2d1f0215a42b683fd01a2033c03684e1023a344c6fc82dd070e3f3c16c411d87fa0344270846525ee34b411a8f810ade15a42b68023260a4ab4241848502390cce289850b12f5047636680cd00da01ac034833324c20e1c08e8f131cde3b546f28efb1d72038401b824f21750cce036806b257a3c4c76a8de51df6038401b90b70df61c1c41480a304f609f40b781731e460d441998eb89f0315b41fe80d100da3d8c68c841b08423dd47c093030af6063c97f456d819e01b4372840f261a15b4961530d80da4af4985c4211e9908d697b83fd00da019c11a8d6f261635e42098d73261a1b9495e8d64a61b019c0369309019e16047e18d64a61735bc03383fd080e10046ba930b0dca4af46b3530ba612019c06785811f86359a0c7c1370042005c0c78114a613009400b854307bd35be03680671ada101c6b7423580da01a403382351a7f35b42818d3e846b0ff4068823509c1351e2008d64846b4bdc6968d47261208d440bc06d00ce327c2008c9c846b08d42b68569019e01b4033881726163f046b2838705b94c2e033806d019e190c16c8d64902f0ff40678067080210346bb88170d9a190c16c8d62902f019c06786c925ca205c1a7834d05b6358a40bc067019e008400b8115063a0b746b142358042005c0118235102e45ac7e0834f02354c261fe930509064bdc6a3806d00d2019c9858fc1070e4c22985c0cf05ba01b40348067261335942818d3ca60f349c6a8827d1ab94c1601280170d320f8a981c025002e4c0624083dea5ff1b3497ec48309c14bee06782d8a5f3009400b83e30c7e0f7a97bc50f10d2266c28c896aa5eb19bc17a52cf80da01ac9678f1a9c7f10842128f829a5b34b403680671a7238fc979c4211c7938fe033806d1a5a38fc03492ef0ade4bc609e850b10c14bbe1fe92aa9a5b103c6964d3b880e34ea696c06700d2140c69652ed880635d2975c5850c5a1692974c5930b794b9e01080170a8e046a972c61b0c32164c2e052e3819e186c32082d88e9b02243a652e185721d52956c5b722e94336012801721993a6e2db92ac9b6f36dc74d81751b8d36de0bb81711b6d210e1278842a5bf01ac03680671ab20aec15c8d7f0da235c296ec6430156125a96dc3a308994b663bb82f29a93088483c4d2f9a4234c468f8d2382e634ba690cd211a4605d46a44d2182ee05c469050dd8026001486e52bf86924afa96bc6411ff53f6618c8fd8a59b08cc4b7c6410d9921a696686a910d213140368067002e008c4c792c7109e110c4b785ed0c2608cc96b498f863641b24b7c4c500da019c2218613131e14244b752d78442033c16e84c500da019c21e83b919be3fba96ac79706fd459e1cf9166a5a7239c1108932a5a301b40358f12a59f01b40358067080e10846ac52cd916214244554869a0da0c6c43452cba3a633a691982f290d31aa436d86a70bda033c4218869258e184c30882dd10da21bc34886330cc620443f791d3049e01ac67487ea90d31b6c353884310d2033c03380170046218428a884f10ba184c16e823310da08846a852c98db61a9a963c8690a1e2172962c8690a122182961c2dd1e9d351e036806900ce351c2818d7aa583008400b8118846b005c011863f0c8608d28d5c34f23554afe2a08161032d4af606782dca577213c83c8852a573150436652b780d601a41b782e906294ad632085c2a56701b403592b18b26179a957c06d1e694ab600b802304654aae06884e4a55301ac03483650625484e3629212a54f001c03952a58dce08fa951c6850d12084a950c27904e6))) (q (q (ReplayFast.packedGroup 6 0x461430087ff102219726f7c5f3043a18ec8d34de9805a006c1194dc7867a0d0c1a3900e9b4f43741204d7b8d120c426b8c4bb1adf0b2c32b4d6da1ba4a926b5c1fd24f1358636e86d69ab3015408d4d4b9ece3db430f8f2a9a8b0f0c2d34d438c5618d43198c5894ef17fc53b4d418bfe17dc3028c8e9a7f102c1c34d378b26178a659c5f50c0e2bea41accb3106933661a0828b20112036659880d1b0532ce2078e3e982b29dc622860715f129de3048605165129d663c83c318bd29b62f785ff0bfa31224c4cc450bea31024b5d2490cb922c607f9286905329d453c83c314ed11361d084670899205e2ea928e8ec70824805433186623c4a3a4c2df057e0ab23a1c1a920764112385c045082a16841e446e98dd21c2c539822114f11c2e10d821d15091ba65328a6d044a299a2b8c571181a143460a45718a12144460844df83ca0d34265c6df072d122e160824c89131d243a744878c72168a23ec69b0b06499435143598a1a14444b5411d8b9a4a6202ec05d06b2103c034806707fa101c2008d451a82047469e43bb807e35aa1c7c22d0b810d66281805c832b1a2418a411da2a24c1406880cf05ba138427282d909023fe2087c47709c10176087806900da047473c805d07fa205c955856f0a023d8a08ec05d021e04741fe80d100da01a41ac838f1cde10842128f4d1ea2065426f856f052b14047a7419580da06546f280db00d63c4c23282950df642dc74d8efa852b036c036806b1e2600e438380a31d3605bc0ba847d1df63ae414a90ea832b4c140688017032a12148f3438f821e01741ac806d1bf10e1e1c38417083a3e0a1c3cf7308463dda1acc38d257906160d792e081431074689405d821e0474036806b030a3b747678ed500ba4bec14f80a105363b241278017015e01b466c83fd01a20e3c453854509be22c42658ee481434bec14f806d19b20e3c243848b070d017603680691cb203a40358ecf00720ff402e8025002e371c04380db06b2122438480a1014609ec23285711d9242dc0fc86fb0dd20eec1ef8ee2891301b40348e5901d21c8c8ad913b1dc10e1e77184171dc90d660368dc701b601a472c80e900d63b3c01c80cf019a00840b78db702ce0c842448ee1035e0ae48ad87550e4e093c3c98ec906b20de416b827b05160e1c7694489804203340b38321019e01b41c091df1da642b41c3c06b00da3b3c0fe82b301b6021c1fe805d004a005c84a87630ece1bf4375870b00e242dc41482531d9211941dd8ee7205e3b8a146c6330d6d06160368069030a0a341c38489034639ba244c06d1e9a043c08e80e100720ff420b842309a6074c3a286fd00e211f40368f43219a3d421c3c10f08420a340c2810f023a01b40348e8501d2424495e428d830a043c08e80e1019a01b40358021002e05bc0bb8171070e3c6c6f98ec1015a059c13d83210912418c1468f091e5a42dc0fc82b3218d12260368f4c870f1084087429580da008415c82b31e76477c791418587fa03440368069030a068c0d081a71c9e3a1c14a83870a9e139214ac185034601a403681a71d0e331c08e806702060ff49778fc10ad20a5409e8d3f033a20f20c2c3fd01a20614272447d80da4b44198c24f1df50616087811d08fa0cc40c2806702060ff40688069027a20f427080cf00da46ac24282d91bf10cc608e810300d2019c1989169052a04f441e4331821e047407080390e861c1c1fe80d10662122486b80a28ae3005c88744898d961b14364806d019e37a469b8de48663033c066806d004205bc0bb8db702ce0d14198447d8aba043c08e80e1019e0334036802103a607540b7817706f206146db8167052a0cc61a382d71bc90a56036811d021e06140bb83fd052a454420d8dee852b01a40368da719663f042808df4830b05bc0368069002e02bc242847d0912061420d8d131d063f042808f74830b05bc00b80ad02e2038401c80cd00da01ac034805d00420a54150834702ce3afc7508eb51d7a3aac72783a1216e03a437d8153811607f4374410f823a019c03680691a8603a46b68c9f02060ff406680250042005c97b8d611af2203428085130a16104c6bd8d73261215c42c08d6f0d92054c6b8915b0e421c6c0c2810f1a960e1c0b38533068e4a147ef83de821f019c03680691a8603a40358d5922b61c8438d818520c20ae400b810f1a56435405682951aa609ec6af81f904cd043e01f8175021d0616033806d00d2350c074816f0322043c01f8d2a82a70cc41c4806700da01a46a180e900ba06146a5808902a6153c96f86d11afe26242508191209e037c6954989819a07b418d8989112e053449241538d92019c03680691a8603a464f801706420d1c9428d2b007e05d40a9810f0e3a1cba0c2c0cd00420612198c06700da01a46a180cd004206bc0d48d711a9606160c2833102cd35be984806d00ce327c6b7457180d2019c3528571027a21ca6b7d2f90d9935ae0bb91329ac30474033806925ee358408192f09ac3019c03680691a8615bc2808d7a9a7f034424484e09a7710249764d3787160b7264bc79f06f50e3e95e838b871e45221c3c0cd004205b411ac34902d1063e3bf82f8823b0ff40128017031e047411a930100da019c199c3331ada106c7ae4333881e10046b54235831e0ff40128017046a150c2a283df0042005c08d806d00ce) (ReplayFast.packedGroup 6 0x1dfc3ea82f70cf613f2932c4af08b919ce3be877f0faa1adc33984fca4af18e423e525386de1b5a771cee309f946de17491b6a4a30eb425b845ca4931abc3178fb4a48710ec0268442a4471abc2c2862d24273fac2d251fd8d5e16143169270a3cf073c52b51e388c612bc24b51df805e118a8e9c5fd0bfe312a8dac34b0dc546a63478691178d466e36d86d6929b01744a6492b80ba24aa4a5c05d1295466697285c2a3171a3c34a8908a3130afc13c5185805a00bc13c80d708c5435e06980d521ad46060a39190a2db00bc00f8118a2c31a5c37086cc901f1ff4407515183b203628a4c3b508c5451e1b786d8a24b1b7c369501da03a4492899c6b322631a548fe512389fa1f543fa510f89760b2c86b47e98fd219943338627221749bc29347e9905a261480c87e88423084410185bca1d7191c92150d784f200c423150cd87aa4912863c30f217b06f407b8168a1231fac377881f20264bd435150638b0617bc3198e92a093462427e47ff8ffe204432d503f8b0a240a41ad01305f1203641a880ca077042c4e0502f803e08ca805c023019e09e2371c6970dc53f4e8c8901d20f1173e1f585ce9f17033c0194f8189ba15da7bbc3d50b813dd6347869317693d8e1ed8496930b1abc4c248eb80ba23aa7aec5150a2e31127a7c2bf05b93b4e3488ed29e5b073c0bd4f1b84120b1c13c4ed38d5e18b47694ee38cf60bd2770c6b323353b4e2c289849d931a4c08591989d8318cc6484ebf8c5618cc4d14b8b8d661abc5c54ebd8bde4b2a75ac0e322153a8606e91308ec306ac81f474383561d822f8c0e10e8511f62f8847c877703741dd4e9b8d82484a743c06323c53a0e0d791b49c7f0ad485e4e3b83824582392c2b90e49371e0718f8a920718cc4814d458d0e371a69fc62d1a8934ee2628d3e82a7018c0a94ccd882234ea653c1ad2505264606f912292ab0b0c8ee403f807e45b249cc0df228d099e15a82669073128c41c4837856e20da3e2c5410f89113624d844c926f151c96e4921858a3f0a2d3c62d0b4d2406315925091b717bc8e9412180c20482460c6df1c7522c60e088b09143011c7e3489d838215fa449c6db0da920062e68d6c8fd319dc29347c582c214e23dfc1610a6e1a241a044718112022c8c8417d89820b2c06c4179850605e445087c10f8a1cfc44e8089011a15240be84710a4a261c460889312021fa42a4889d1002119434a8629099e159c40d81c911b61efc92948c1913a0224043817f021625da450c89d011202342a4817d08e214944c388010c5224e2238c89d10021b1c35d86290112023404387df0fc61f0439f918b08e2265c2628581039207a44c847bf913a200431481610a9e38fc8c5899682fb1efc460889d100218a4449817d0d62261c2a78e8682fb227440086950d8e1aec3148089011a021c35b881b0e7e1f040be918708e2072445089968f7f227440086950c52023404387bf12aa236c40d87c108e60f0c4bb48db8112021c04586b10d66261c4908161199a0a5c65347bf913a200431488db126e1dc43b787c30f7e24e68c589018a9e265a460c89d127105e614181791d06230444e88010d8e1aec314808d010e38fc8c584711202265a71fc7c11c7d3a0e44e88010c52224c49c8e831d0f265c8c59181230d3a0e40086c70d7618a4044808d010e15dc2bd84c5039211c48c0817c9183200423286c70d7623040b085370a7213d422e84bb0da5230644e86950c52022404689870d6220cc3f0918312ed1efe34a89870d62206a0bcc283113a20043148179132e462c3df87c50f821fc43b988c09cf31a54359881a9c7f1a54314881b0d662482460c89d0d2a18a440d8671118238fa72cc6470cbd38fe314808701160a1446d48c1913a18a44aa8903118105e6141889d10021b1c35d85770af613140e481e903d605e24c8c17d112505e61418629112642140bc49558c822692468c8210d45233e0f49256913b18a4400889d0d2a1aec046808b119e461431286270c8e19dc36988d10a921abc40d8faf0f82260c8c5854f1321234635d86d30a921abc314864110363ebc3e088d12316153c46948d58c1a3f3418085e4919f18a435788058d2a201244ec6af0d2a021c04588a890031a54314808701162004320863f12b6227446748a99f3e0a12400c8010d2a18a4043808b12aa190c46a89a5113b0a143578f9e900318a471f889d0c86256c8c2858510021fc448188a89c7f18a40458087044a0a1c6fac76d20261dcc34a82f30cea1ada44ec62911b646142c288010fe2240c44e499385d20c32481c221244522862628580900f1abc4c94283920639e4403877311420a0c19548a19cf21ffc40888a10c5219248d442839cf220043f888a10c520a0c46586410c8623f447685850c0239642d142839c7e242c4508629010e022c6fa82830d56087430688fc9cf338fc4858629011a49448c2832b11fa183432086ab1bea232a72cc3c311e138fe45089031c7e2004410869d245538fe314808d010e022c8c2862711fa19b4320922b1c7e232a6fac8a10c520234043808b1bea242c142876d0ed220843fe922b0cda189a71fc81f0ed60a1271dc3650da937d618c86bb0c52021c04588e9050a37d43b7879b24860dea6fac8a10c520234043808b0c8e37d446582850ed21ff431289029beb18a432088fd1206)) (q (ReplayFast.packedGroup 6 0x149297bc6af26494b0e97f85a4a55b0c5c1cb52718c022c7a633c6b70ee64e4c8d64b6b8c7618b45c1418796d6061c9388c670a1a31aa938cc67030e2dac28b8b6918e61a3c1a492c30fc2318c9388c6498cf2dac97b818718ea061c97b8b7f192218c43578c890d260d2441987e118c649c46404b6b98ce4bdc5b5850d25594b0696086eea55b1a4497b8c8d16f62f14592860125592dae6378c7116ce2ebc5b5939498cf14246334b6b8c7618b45b54c67a5ee14446335395844a16142fe869d1f45319e348834916da31ec31d86af2622051c0b08c6718d14e4e12f8280a5e34d643ba4c2187860f0461050c9a1921fb270cc2e925e2264a4b5c62d0c0225ac70c53918fee1fbc3cf881106f64e3e9ad865ca71b1b6c36b93770ab53f2e36d819b033204dc7e5538b8fe2236a9c4c61125914bb611092eca70f051c0cb538586363f32311c5850c452df63158b7ca7070c6c7e552c78d5e4b1a9c0c21d13ad33a66748e1890332064331479b9f1e1e6c1bd537f9f6a4df63f5835310224c344494c7f8d621abc63f537b8bfe180455c53798596224a907c81b0b0a483a9bbc6db11264dd626086d6a6e704b40988196a24f007489353718972156a26bc4d701b14dbe9378620855301b4154536d889211ba9b5c4cf2325316634892ac96c32d8462c5369875e0fea911c691244526c64d887dea6cf065c8ab8198a6cb143c5154a2f8a1628ba961c6af25851e6e37b879a91ab164c46a53638bda4b229b0c61325914d7e323854926054d76260855aa6b7191c1a98892a6b340642914187a5ee061a9abc05303354d5692685baa6a7133c32f535186361aaa9a7c76306020cea9a6c02d006213e29a5c3d90b7d4bde1b792f6a693072485f532180624c829a3cbb50a122f1298ec4b908b9061e0c38c6382c20d249884b3f820e40f21c7c6af0fd5061e1c78187177a14345d64187871e2cfc5da818717562f147ba84ed1796152c7d74b3f830e0e3c7ba8b5d1776318c28b8b3f174a112441987e11f19318e28b8bb296bb14345d7438f830e2d741c78c62a627086c58f4c6398fa1424634438fa6524c7434a834910661f8493893290d2a4c7441987e106924c4c1c74b5d96ba14442868c6296bb061c2868b5ca66b164c2df53198a921b5a633c8330fc242625aecc6716ba1ac434a88330fc20d24938d311028e4262633c34926224c3c0a3825f18cd3eae99a85208fa71f043e94b5d96ba18f43178b6a96bb31443188b5c97533eac8e84b3fa4e22ea459f438f98ae0e3c63e8f9719194956058819aa31f13b47cb4f8b803a00c41ef4c6787b631346318c6f18ce11243f44f638d32164c3454c67989a18bc63747c58cea0bca367d18f0d450f6e35886af18cd02a62a3863f01523d8a1c7cc7d09da31c20c3d3190a8e18fc1a4838f02c21f14367833d067e1a2434382f1012614ec7c580a907b6061c0cd47c58c7e49543e251ff811e025406591fe871f0e3c1ea92ee90bb017442e52efa5de4d0e284851126854c8601684f926414d16177833aa6634bbc284851114954bbe977850d26614bbe638851318554026048802925dd0e3e31f838f256e4022998c50b187d40262a3863f23c6402404780a926424cc29a1c50f186140261a486850d1213e42e0815d20110e3e018801f0b2a0e3a9a0c45f267f12e425d9302a67b1624324862297771ac43578bbaa677144450353398372065a5d4c63d17514cde19e833f01260bba99ac549264d4cce0488093067d4cc61a482ef0066057497742ef85de0bc4019532f8122023c0cd501b8d2a406a996c361072d4cae2698f8ea6531ac43578c84a3c7478c24a51eb8d623ed280bc2cb0da93e2e0b083492632115c36791eb1f16405a807c33b201e1a2a993c6df06c21b5a992c82d20323e5a991c3a708b94c8634c82ef0b2e1a2a98fc62b0c6e2dd2984c62b26114c7698e862f0c622d9298ecb830c7a31825b1c62b16c54b7e1af82e925bd4c6e10d82f2a19b18fc86653198d3218fc7d85317840a08b297bc2e906924bda98ac09705094c4e0a3931185d20dbc19e530f85d20dbc19d52d58fd64b52986c6470cb94c2e379843ea61318dc5c152f7867a0cec0ac815d0ec64bda982c3a708c12d8e31a863716c54c0e36d86d2a60317f43028c4296fb18dc3198b7ca5b33e8c40f867925b14bfe3378ce8a5fb18e441952fb86a64b4239cc6950e721cfc80986b70cea0bd297cc4ef0a414bde18a89930636049a97ac22504422b02979c22504422b1a978c76306754bbe1a0833d059209ca976c225157d2c8610d8b20a5cf0ba41b5833aa5c71a5c174868aa5bf264c18a8317024d4b7634a87eaa5a31bd435152cf85d20d0a55bc22504422ada965c6930fd54b1e7f59258a55f1dfc95752c38c6220ca960d013255f19bc17952ad844a488a955c67f0bc54a966cc92998a0a367a2d3c21b161d0bde08582f70b4d4a3e12f91aca50f0dcc36b48d78b8616f41ed88d6a50b14446355283a4660be292ac3490a7e11540b087bf0a6e1a143449009067a1704164847f04e606640119254a4f707241bf40b580a202d23dfc54106921efa93cc3b324f5063e0c786b696c318b45b052718c6218bc59a5007868a0ba48034c878ac6321a62ccc590c7618e45b14c5996fa18f462c4b618c6218bc5b047f5839e42fa17bc7f50fee) (ReplayFast.packedGroup 6 0x4b1e31692c6a94f2ab40858c70a94b283c1128a5ea947145c52c524182061b0c3628697265e49044bf4d198a06140468c510ba5fe11247d2867722154bfe317844925fd0cb6171826106591b3e2c486490bea1b3aa50c1bb264d50761b093772336224c1a286df2839527e19c889d201d5076a0e942aa93b1acc7da549b843a4baaa4cc3b30a5e118aa4bc0f3006552561078272a92743ac1bd5491844a4b0aa47ca43145e14349c48a5aa91b191c330548b84424b0aa44c6410b79235636d88d51125521e2668662a837191c46053f98982506a2fbc1c127f1173e2fb85cea90b35a478a824f1e010b9617282f4a90712742508f52a9031b1c3648198a8ff08048ba547d8a7a15140b452938d8e1b2c1554b458742113c94983c8808f011c0584b2f968a2cbc1108ab4a19313b42c283c3090e1124864547989de488274ac6930d2a280a6d9d4791d2a36caa3dc63f0b8551e60bb8db2a8ef0ae41214801895620029bad3750cad51d61658278a8e712c41fc54718dbe0da436b4e998bfa4b1a723c5cb0b9a391a6dacdb502ea05c46e24db59b6a05dc74c4e0b9c16366270bc01f1f8d384e70881731c3d382e71081731c25370e70581731c2d36ce6e181711b6551ae200839f03fa12aca144e9582ea3a52593cb2728d62ca42f78b2aa8df2ca456d8225158d51b610d821d178d472e8e58662964f181c2fe85f5164d4c5e0259316a8d718042fc8c8ea8d318dc8c95027a04e0932a33c34d033141a683480709c9b069472654658746128c1f65463806e01caa30c6370c662d62a2fc0d509c14c8e2579322a8bb027c4fc545b811602246d85459894212ac6f9508f8346423c83354579f7a16023d4c1f9047d1c363d4870ca8ab012c119822d0c8216ea3a4c6a70d761afc3a482dca8a710e427288a109ce12bc24a54518dc2160288ec0e522394fd607b93f4a89f012408c517f896e0eb41fd400da2fe0fb40068013200144d62039134a89b12b432852d98a7a153c29b52c3a5b219b496152d9a5b21a8aa25c4b908b551264fa851713e14ebe9d789f8a88f077c1b183928447088c83c47ff8ffe1882a22c6e10d4d483e348920ea0a306d40489050a887190c16f471380be1c4a44fc093011e0a9444f46ad8d5a1392385c4670e15510617e9368a5530c5c954543f899e407a98cc353263150f61108ebc901718d4405543b821625eaa1cc4ab03f250a248fc6b30d5e247aa1bc14d213150d61718328a86710147bd4feb9fd6121a8e5d1cb0d4519f635982e30cf950c6036806b00d2179c3438314933721a41ac899aa85f0d644bd8509133550b62f093cc9f03150c7c04e3f835638faa15c6df26594eee05593baa727150c9c9539f8c5a4e7a311c62d0c45233e37288cea4b318b492c51d5885a475201fc0dd007d501636d88baa76b15049da53838c8250128d4c695235142ce37093829ffb0ebc7fe504f857a42ca248c061209d123e24886c7091d50a62e6904d0239509e20b803d00e547d634891f4a84b0b5406c54198dba14f4a0c48bb91761b4aa11c6550da95086277814d0a45507e31a87eaa04b042c83e5015a04a405483e40fd8daa0b2c80b833f01fa05a2a0ec39528370b148ec436986d20d9c06c507b8dba0d9c36a82c520f550662a7857ca65b0d1499654178c5618d46305415855e0ab416a8278a82701340405411811e025424a540f82460c42a06c687061d502e39686faa2d30d340f49168a81313b427e54078a9215eaa02c597045216f2108c21104f1500e0da816ca80306740cc80f121194ffe0af811103354cde019815d266d42e685c92d08f23057408887909dc3098477053fd84c20a02601c50d1805087e10f9078868302440498340a7f71afc0ce53f1812a4fc29fcc1c706794fde06782d6a76b057c9da53f5837a049a4c8c04113214fce0df816ca2f700b48bd53f1874e00ca9f7c0090f6d4fb61648278a7b74f6c5a042698c3e09a27bac6951ee94fae166824c8e6703ac89e87331c7d4ee619189d8a63b150427b815f27724c7429d53b98a824ee429b845d02be3fc20adc15b0a6d4fa69ea868aa7cf00e403953e58c7a0a229f1c2e323d94f8610d8258a7bf086c83c53dd81f61a2a9edcb8d04c22f2a9eccb570a2e2d4a9eac2eb27a94f5e5ad8b7b0a2a2db29eac2ed00654f4e78985051cbd4f466b285051a794f3e02e88a4a79b0b3c12653cb8a12143c5cd53c9815638729e3c6951dc14f160f38578a6cb14249b253c380ae04629e0c54522c103ce07980f50d154efe06a81f2a77b0bb418653bb8a8e45729dcc5410a694ede18d830ca76713349d953b589ee14da9d9c63523254ec62868a40a74f13d422e53a58a1a29229ced3a7149145de9d28a4a88a7114c7ef500986920ba480481870dba4c3c1b786d506e60b2c9ce4453a2ee114c7f353af8a1a27c29d6c50d0a262d4a9d5c50d0a2630ba601c51318054ea61e092c6a74f142c51a53a58a1628da2b6c56d05e54e8e22192432009189e12f84470c4d4e769ce86dd0a8a13649d0c5770b02154c0ee539f8b0a18829cec02304e54e6e34e92d08b9f19242e75399843a25aa9acd35910594e5e37093958c221a9a9c9c6e12471467e370919e86e70d241b981590679307e1e183c1183d405e1b890170675136626c80d8a4df49bc7cb53258772110297fc62124de)))) (q (q (q (ReplayFast.packedGroup 6 0x24a444d838711c626e44608e0d24360d944ac88c90c8e17844c6854912ca253c0a6947909de3adc75d8ead25fe1f74741866d0fb2141a1c3c2db006e48a444d8093235a24a40658095005602444608e0d2436191c4c685491fea26e40a684ef04c23adc291910b298a1f7c4b2863f1006188c4d642db85b60d4c49f94d112521bc41c3497f8d2247f24acc037012a023c2a1864322ba3f7c21388c885b700dc46c89b9127e171406580c9011e0214015809301224b3c49486dd1c1a358436a898d1fea15242f084ef12b20d5c1aa897f129e112422588e305b6259413084dd219a3c9c6ed8f0f135a037c3008ff692ff1bc40648095012625fc47182db04c23c924bfc6af012a02446768ccf175225fa676c09501260c8c0a68cef19da226c7d7834f0a8a3f3c4b249599c1a263427786dd012a02444ac894f1d76343c688814d1f5e226c4b28d318c863eca4acc0c90126238c16d94d6929f5314224864312c923264a786091191236601b80cb10f700ac1fd48658d0e178a378c62b13710e1e486869529390b5e31b8fb484af17b42088386806f095c064803710f6219416b82dd24690b5e4ac887b01920b5c12a805f012a023c0428019012600a4048822d11b23bd477e8e9f1df63724779824d060a0c0425183a30822036c2e28e5d1dee0fb40d482b50de121962f686bf1f9a0c6c4324d25a45e3822655cdbf1d2205d470a48658bda5114435850910c925662f686ab0636211a46cc0c9003200a416b822d109921ee2f68fd8909b094c12a8eea806f00dc426834d10f60d04494487b919226e4357825704aa18ac916890c909b24fc01b88c91372095c129805f019202540478085012600a4048884d259e24a443d82d711c609847878f251e46376c78f824d0822128c1d180db06ae0d542e2905e90f7032416e834f10f5213601b88c91372095c129808f012600a4a688929109a0d3c9059293054a0aac997864122e921ee04780930556190490e484d8192024c16b88e304c23c3c1808f1c806f095c464825504a6032400c80930052024401b8929109a4b3c69082d7045a3bac1808ef4909b02448034037913623244dc825704aa094c03780c9005217b401b824d243a164c69b884d11b22564471863127fa1db4809887a92b31a6401580190c820d2c7fc85bb0a86486c1ef8fc10885236649f890d20f21dd43bb90190f021e5c46c8959286a0d4c36e8e0d0dae26344cfc54909de148a4acc32306f523667e9814d1c1a2632426c8c9109a267a43dd079121921364dc92170c56191c3598609129e206c86686f726a625920a5c6b30293073c96a40379136095c4268149029600dc0478027012602447518dcf1dd205cc0ba8ecb1fca38a20a5c095011e009c0488eef1bb23ab40b981751da23f947174149811e009c0488dd71d563bb40b981751d9e3f9471640378c3a095c426808f012217b420880371ba236bc65583231baa0e04a4e893e806f0e8c251861f04ca0984131805f010a024406d803702923ac47528e9d213a0254048846508d23aa475794c10b66179c8b141498292052c81e484d80be025404780850126024478c8dd31d4e3c5c78880db006e05240a584a30746098c132903c84af095c42694c70bda491ca2285ed29a63f6406580c90cae00a412680c7011e009c00c809312b22654949854703e208b408d930710f623624cac63f1a65256601480c9049a032c2718d25132a25642678d669a4b34c46928d5a9a6747fc1ea941086830ba41a04d318b92171c7894d258b9635fa426c25710993486049809105d23ffa426c0c90bda0b747ec924684af531c06480910bda164c2f38239109a0b6416e86411fb2401c97488c9121a24a410a825720fe41e2426cd21012617b4a688d25109a26e449488e304c23572426c019005217b4355831b045a4c1c4264d25a9a2023c0498641054a0aac10a86bf0d4e26e4494890d0d5e18ac9164d21811e006404985ed1f8e534c86689b912ca1abc3178d2129a224a469288e3054a492c4864d25812a023c04982611bb63c9423584691e423ef47934d218bda534c00c8fc7219a259480289b90c5e1abc06482d905ba0d2c90d831706ca1b7c4868549072e1a540e481eb287e267a43dc08f012602446928d210b96357c6a9887b1a7134860478093012235546a78d3310f709f4690887a9a47348c6984d2b9b6e382a692cd2b0b963492983c08f01264c1aa6bc2611e3d53566c585a11b2d534e00c935120095346049809106de4b3aa67c99f0a1225fa0e9c17303a5533682e83eca993024c04894c8a997024c0488347067d53261a2833ea98f4d8c90ed21d1359531604a808f1c1a2634224896509ba3f7aa61c2dd05495306015801907c9235e31f88d6a97f18fc2dd548b8d5e18bc3f550698c06522a22ac4550a9a14d2173c3390d150416173810505e9075e83481d6a1b71a6467b90db19f552f60718d00a977433c2f241ff83f207fc179424183f2093c12052f598ea088458a512195aa2efc10e8b3a96f3016489083e296434bd45908b78a97319e417954b78e8a4472a5ac6990d2e186a59bc21d166d523e34c8c6b161a08845d74a59a91e2962a48c63b292152ce0f4857a8f471e8c1e554b18f561e8a23fc47f07c952be2429178a95b1a6434b8bc702162abaa55c6330b063a4aa54c0e3284d) (ReplayFast.packedGroup 6 0x36127d9d42d1e4313fc6cc420b84163c7e6ca81c3038e3c4e78b8d848417347c1008f1f0412363c10583531e2636240da8d8706864ee2789c2091b1e0ad41a98d1f04023c7c0458d8b0076017c0cf80e1208e3c847898d9f1b4207141388d849e4312a465c8d989e3f362c12a8f131b413c761388da11a3e03846ca80d51946364c7898da31dfa36642ec94409e27035406985d70cad3bf60cf82bd095614146cf81c11b0e4704044849084e3347c070819f019a031c65182711b46364477e82551b16364c10091ef1e260bf42e285dd1b321a2c20885051b3e07046c391c1208a47c43948ff31b2e1ed437f8dcf00e613dc003882b07da36742518fb89dfb347c0708efd1b1600ec85d8f199b0e070478bc5011b3d3bf61388da31a3e03847898d990822141403c8d9f0df2070438f85dfa08a361a138cd911a3e038477e8d870382367c2568271033e0334063805f19463c5c12a8d8b1b26080428291ef05fa36642ef868b01fe373c6cb90b523e24fbc37c4f179b2a03840cf90570f26413a789c0d30bc247a2788cd911b1e3c3e14582d89dfb09c468f8f0f1b3212ac77e4f0f81da09c468f8efd0942129c6ce8d9b075a067c06a8d1f23e2365c2138ff49dfb03b4044819f209509c668f80b9056e0af46c78d951b22070c0df8d851b0e09c46c5803b04aa42ea138c36d04e13bb601b8eed1acf359c6ca4eef841236bc03e4eed857a36446d184b5219d369e20882530b96369a6e4c4b91b3d01f63a482c1049a3724802807d027d37266c282c1009a364c77690fb010636746d0843b0bc23722776d0fb010610bc774c5031b313b468f78e071b153b3e184868b075603ec27c4ecb89360e842274ebb87460fb26e0c00920cd1d266e08d93027643b46c8838d0e920c7a758c42f1c2e3eea6e9c6591b3937066e08dd31b3137062188dc09d5f0ff420e83f5074a365a756cd9312423642387c70f09c11ea612787a89d53068c7544ea79d4e3612755c0f927b93aa66c281a51d4f0c2c6ca4ea58cb23682751d03500e93a766cd917f1b313a461818d929d0710c42ec91b107e9391600c8095006e366c6d08fc70872367421887cd1b3138be03380d89c5b05bc0b34e2981160ad43d74e238262364a70ac2b31b2243446c74e0f858a3642705c3ad1f6d381e1278d93060a36326e7c3ab237536de6db8d928f9b101c6c880e50746126c0338fc5239e13fc6cf87cd034a068c0d08d951b0a361c0488fe3226a368c3e5905d07da17341858d8c8f9b3f148e780e500ca126c0468565226a1f1c3e687b70e8e0ac481c81d49b7f0fb42e58da083ef082410082a51b3a1274032827b1b42373c6c480e51c0e0d2c15686bb0d8e06740fb8cb78702364a0fbc2091b1e022c10581f7005a365419d83971b7e0ad40b38711196e361a704c4a11b45381e104820121160a926fec03104920fea6edc4390105375e16e8dd5871a364a6e9c5031b0a06dc8714dd181c601d26e7cd931242372632c8da29b83020c09d8d929b7f06bc6dbc3051b0936be1828d929aff12e4a4c4d678602364a6afc3a3074236646cb842b10b534b60458d2c9003102c4004d5d88ee4c8a387c4771b2d002e2e4870f0002002c8aa4d5b9fd2366a3aac7551b09355e8f98d8e9aab103c68f4d539aa636841288d8b2286364a6a9cd4f07fa3f146cb843108723664a2c85cd073e413441b4d4f810634e60998d929a6700dc32c8d9d1b220b0c4174d278f0a50d25f7c6af17dd34466d98e0e9a1f3044549810b172d33bea2489f893e327c44de810b13d9056e2a0815a99db13bc1924bef8d621acc5f74ce399c639142358d9c99c711b42338d9a998333042818ce299930e7c8d94cb9897e32e2663c6991f4d32e6a1685e100620fea1c3c08b070d32de8308266994b01641f24aeb81b647ea23fc0530d3211fa565c7c90f72113a4e1c057023511fe1d3847e8e1f0aec129870e929f275c4f0810b137523ce34b894f11e625662848511176923ce4a7869711e6523a4a7c6990d2e253ca47850d19120884592494f8d321a5c284851125e924a6587850d1651246628184ff1991241668c8cc691f312fc1fd48f38a1a2f12471d1f323de0ab20f0c1e10af523666f38d2704a63742464c1c10a5a05aa440c9e513b6073c4dd484da90a22044268d50915b270c28589c6910b2b2c55b8aea9103521412a82511aad21ae20583ff1aed216e0268fc690af18bc97b48418d1e3ed23ecc6b30d5e248a378c50d0a2225b201bc0370c0e1434456461d8216406a291c545220d141e2a4921a864b1124317936f0a4100de1928037299d0e1e15a8490864b17b47ec85ed26a20e1c01b80c703e6023c0488019004e04640c98dfd012a216c192861d0de20b8c42089190a46248a192c85b018e07cc00c80270232023c04881931bfa1f64283885705c623e444081cf1b820c9470347d9811e02440c986b3196e329465c81731109187604780910032009c08c81931bfa1bc417a877d0eee1cf43cb884110d602540e78dc11e5a388c1be861d0646248a378c08f0122064c04a88f911022414291c1cf1b8218747114507818e07cc04780910032009c08c81931bfa406c47c850911e50e1e2f683410d7e1a9a16dc27d1c4900de01b80cb00560b6c7fa939707f50b6e46c85c5006e0fa404a809301220b6c1bc91ad2452)) (q (ReplayFast.packedGroup 6 0x58c38c85c522cd1c6624e806502c635c43688d8f1b2a022c0d282b50e1f1ebc385c6fd284d194625f800b058a38bc00c8037106236820dac4391f8e007c0da911f1b3106d60da8d9f1a9e11e2305c3171b25177e16290748a6f038403944a98e92347c0058ca31b1a12a41278d931b16476c1c684d5853a0a642ba81f302623eda254cd8d0b8a364c7e191db057e09ec6c7882328d6187c6cb8d5d1b3512963ab90410f6a1be41f6800700ed0d6e1ad81b31b2a103665b913886b7102c0b184ab00ca0adc04587b70df20d6c20685cd1b1a47bc6c5803b00ea3b4423cc5051b09103604582b709560d6c03281630e2e40cc20586ed0a0a361476888371b190d6e03281630e321ed43db86f908161714953882a84d30b0416c82dd093a12e41058d9b21861ecc3f282691b1e0adc30f865084d312e46cd90c30f6a1c0c205834b02c60a2c104828f1b16505401d835f00ea365470382bd1b0a06bc6e3423b856e09a2105c5c50416363416082dd05b20d2c47186410c2a0c646c9420b8b8a17346d184c103870b1432b41b7857201a46c281af257a0de41ad878f215e1c8c6e090f0836b067c6cc81b51b4210346c880670966002c6d0803701b2366486782c51b1a391c2f4800f15f506d6259819f1b321d246c48067001641546c58d9121a23f146c78e451b2e0364867839f08020b146c68da32872354c7db419f9c2e44a2092c00b056238ba007c25100fe362a005c1251a3e003c1fe800b1b3a216c2098d96824b003c00584211b3901f6a138d96801f002c6ce800f093e367c0e28d85037636240e091c102c615940e1908e801f3c7c0058d9d02c604940db81b51b1201f46c68063033e0ae48788747001e36140e28d9f0ac607540e1c0d306f20b746c8400f80fa3634031800b1b3a058c0db819f05721ebc8358245001e12420dbc0891b0e06f40e08f12836b002c6ce816300fa36340cf81b7036a06e46c28d872382365404482b90921058e07180e51bf904962e284a51b32002c6ce81631a3e1d246c481c3086210ac6d08d970aca04942528d9922fe002c6ce807d1b1a018c0cf80d31b36338c1d084d50f961f1c3d387b70e160acc7888d8a838712946cc80d507f1058e0b1807d1b1a0ae411d8d950386082a0b1c5c5094a366403e8d8d01aa12a46cb914d1b42094c0b1800108f112a60058d9d00fa3634031819f284e1be438f87b7011200246c39067037a3612092c08d1d0501c627f8d9e801701f46c6800b1a3e01c46d0812504a2362c254807e824b0494254c00b1a3e10bc6cc84a589fe3ee2092c00b1a3e3f1c00f801b00fe01c46d08fbd29aa365c06680c728be235c20c8af880e3002c68f8ca31b2210e406a80d305b20b742728f9b28bd002e0058d951b2644ec6c8400b8016368403e8d8d033e034c15c80711b0a06f40e281b71b0e367c6c4808901c2364481c84a50e820492252c07d1b1a018c0cf91e50f6e366c25684a91b46366421683ad102d04962b081d480e301f46c6807121363c62038c07d1b1a0ae40cf80d30e4e1e4c8588d90801b0de41ad400b80fa3634129800b01c236240db81b5037236146c38d95024a1c943938ff3000a40cc37f80710b8a51da005c4a500fa3634129819f001636642e58411001a0ae42ef8d94838740dc03c400b8016366c04684a502c701f46c682531e3a367c21280790dfa3a1c6ca81c30a023612005c07d1b1a094c78e84a5033e3fa41fe84271b2e01e401e86f90df61c0439587a50ff6002c6d184790566363c6c8816322c511e603e8d8d00c6067c82380891b0e06f43aa400b84a60aec00541638b8a109c6cb83fd24a2400c232847902c6080ca6a860b0a1a0f320b1c51d033e034c13c82730642058c6c3853702aa1a24076929d03863612252c07d1b1a094c06a80bb1e3a367c2528d9b1dfa0ff420e870e9dfb02ec78e8d9f0952366477e86f900f13c7603e8d8d033e07140e38d8525c2365277ed041018601f46c68efd0b8a090a77ec0bb00fa36340cf8f1d1b2a3bf46cf81c525c2361278ec1c71b3e3bf62528e83a2fe366a389c4230e2537f66c487491a3d177e0e181c725323612038c07100ee038c20e84111b3a365c7df8d98824b06dc0da81248417070c0df81258bbe361203ecdaf024a082c03e801d1d05082e1058da31b0a3bf406a80d31bfa3ab62ec824c824b04946c2420b9f6600741058e839d064012105cead039204f41054ead9d5a3622389c49f0e253ba639e879d06fd049668f812501a614042818d9f1b3207040dd8fbb1b0e36246d080e1251a42ec01d8d8a9d071d2406a8ca3027e0bf41388dfd075e3a0c03e42719dd23612092cdb7024a09c478e85d70bb2368c77ecd990e9236240698efd1b3a10e40418d9321f6364277ec0e51dfa36540e392989e3b092408f807d80fa3642138c0d3049a00748028d9321fa3642092c0d31a3e04948f48d8b1c0e36446c28fdf05b904961388da11a3e17142eb85d91b4636642558f1d1b0a06dc6c480e122ce04946cb4fcf85b23642092c0cd018e328c1248e07061204946e78d8a9e3b09c46d085d91f9e367c0e381bb1e393f7e6c98d91071a0e0478ecf1d1b113f3e2828d989f830af46b3427181a6364c6c88305060236141388fc31b113eee0e281c7037636141388d889f6750b46cc8fb31f73367c0e28fb78a06) (ReplayFast.packedGroup 6 0x499a004c00b219d00066c98d9105823aa4070806b00160c140008d851b3a00241c391c1012243dc41792a480130b0400584990012433c05c8da284e3364c000c30506020bf46c280011b2909ae6c781a51c51054e0a98d90847b0b3c2eb926682a7368425a8ca3058a458c0a984e101f205566c982dd0716190c16c41538bae36340da8d1f0b8a0ff42198d97007a364c490913b1b123654070853705721be40a990410f52362a07cc4e10a861392006c30b05ba00346ca40b781c202dc6c440c1806e058c6ce800b00de000c4178270817737546c440039a3e364405d82c505820afc6d18d8d1b1e172412983510006366420884a48007347c0708d89000602de71180050016049a001cd851b220b046c68253058a368c2e482bf1b1e0d4482086f90ea63fcc0b18d9d016e419c001807707fa10741f98d96817b10448d940b9800a00a400c802b012a00dc6cd8da1094636642ea842d252101f68188d6a80e3430c6cd4005800a36640388fb680eb12c46ce400580e2361400284bd1e2d00160178ff5000a36346c8802d001602f416080f8800b01d468f80c11fe61bfc3939033000a364405d80bc80eb10bc6ce8d91017a1944704400587fa02e400282531b4210b4214807d1b39001603a8005047903060aa80c1017a36420aac0711b0a039c83340bd80e2361403080b901ce00bc0aa82c505820b0c15f8da31b1a36546c781af011602f43d781631b3a3fd42168da10b9235ac819872722b5055601080270016036207cc0091b46178412640bda0d644346b5407180e202f47078da2817b0bbc03880f71b0e022407d80f90172328c6c882bf0582363c6c680bd0e9e05542e283511aa6347c1298da104d6174c6cc426b9b1a018c255871102c603846ce84a91b11055605e874f00e236441608d8d00c603dc6c382c31b2a0afc6c7832303fa03e41a182ef011202e4226871102aa36642e6811d1aa6364c68f80e11b1204c450d415580e2035c01783fa817b03dc6c380711b220b0c6ca82bf1b1e0c8c1608d8d03fa0bbc06b80b901ce00bc830872d04d6055430f80bc85df01c406b80f71b0e008401381a1035636246ca89551b2101c60388e911b2902f628e84631b3501c607b8d8701f201c48578353005a02f471f8d8e80e301c407b8d870356022405c8daf1b1a018c17790f1004e0084005849901b10bbe01080270016058c06c84b51b3901c6010802700160bbc0b180d91b3a12c425980711b31113625584a71d390bbe6d180f71b0e06ac1a98daf1b1a018c04480f90172039c017802d017a363c0fe832305de09ac30f8d9b089a43c439881550a3a3f9c36c444d805e0084013800b09321284255845d1b3a366426b911e85df022405c80e70eca4184398871102aa12ac253851d1b32400c6cd40bd84f24a7413940b9817202f47e08da2817b02e4158802d017a09e46c782b51acd02f601382b1004202e4017801b005a328c17780bd049a0ec62ee868a817b0ac401680ff01790cbe94e8763068502f61b792a1259d02e605c82b101ce00bc00d8021004e002c6c682bb05720acc6d18d951b22363c2af8d9d017a25547178d891a3e113419082ef066e0cbc6c38cd91b161b4432b803b049e367c2b183b109ee118c6cd90b72816329a1d8c5c5018602e4651868b076248646cc8da1081645cc75a8d9b08ca49d2226cd8d05620acc6c780bf805a09e205ecd8d0566363c158802d04f20aec6d184bb1b3612fc6cc83a30982367c010855f1b3a0acc6c78d910572365406180bf017a039c017801b004e0c841778337065e361c28f8ca70e5e1cd482e87bd089a365c66c8d8b03f21bac01d8d1f1f8a101c6df455f8576368c00584b51c29127e0d983031b2906b60d881ad034e36146c38d8901ee002c711812687ef127c02f81630e1d082601883fb22fe23e41fb8499097a366c6d18d9f011a1d546c682091b1e187c38984310852347c6cb91cf0abe0e84565883a8e2708246c782b70402362c1068d9f02c636843af8d1f04aa00ec389878f836206cc753475f9b42367c2628749085636242bc85bf29aa321a3aac4bd1b3e126475283fd086210a468f8d97239e157c1d0803d10763ad43e4824f0f72362c22782030c3e363a37ec615164e3682004c4a10956129c6ce8d991b3602544174007858a036416e84c1243500060d7806102c6000400386f90dfa1eac38f9067001200443a08da31972366424e882b1c5217146ab400782c6328ca138d97075601cc1fe840b084636646d085d907ed00060d7806102c6000400380030076419c6c587290e4647bc3da85c5105636642f08da30e83128415e87ae84cf018c6c7808b0df21edc6c981d19b2a06bc6c281ab1b0e03dc0d28d89001604c409341538df21eac37d83fd227610b42198d951b32365c15c839f0e56363c0fe815301ce07441628da3095617341f641d18e56363c89d8d950dfe1d1c37c875f00160b7416c8fc306f209ec6c4909504ce06941908d871c5a0742395c2bf1e1d1c666cb8d99073e1274032809507fa058c00584b90e32368c3958d890e82019c71790cf21a20b0c6c68d8f1b2a17340d294cd1c511d0604a84b90e32368c6cc8d970016347c3a085cd219e36323a0c49d02c6459a395c4c50e9210f238ccd991b2e0b1438c87259bae362238cc00b09720b147178d1f093a))) (q (q (ReplayFast.packedGroup 6 0x328c0608d9d018a450486f84bb1b36430c3da8703017600ec6c5829d033d031624c8d99001e347c00480c11b3a058c20586e721ba035c6518da3023a36340628d9b0972367c1ad8d8f25160b740cfc38b1b25031624c8d990012003c68f80c11b3a102c0b190dd0dce368c08e8d8d00063684223826909850306001800901ae03440658da1001e347c005815305ba43942578da305b2367c6cd834b018200f401d8d971b1610cc2db829d0dc6186a060c27b05ba09446c680c11b161cac6c7861f1045030694d8489074609ec94d81f928721d3c11383fd20c2167c30d823b236a0a3c6c740bb88163742006c19f1b2900260048d8d0b8a000c6d0800d21be368c2e68d99017646740608d9d23aa3efc25882df01f24572060c00d1e9e000c6d0800d21be368c0048d8d0b9a36642e280bb233a366c0078d1f1b1e03048158d968183187c26284a7007a105c6718b450b3e185a05dc0091b1a000c6d0800d21be368c15d842d085236746cb80bb001601b48688d8f0b8a45fc6ce84a102c6003c68f8d9b19c60e8430f844f0e161eea05dc4bd096e367c6cd808d035900360048d8d0b8a000c6d0800f1a3e00348a082d91b46035c15882c3057e17346cc914d1b2e00f405d88930c3102ee0018da1001e347c1fe842d1b3a058c250826700eb14dc05d400d801236342e280031b42002c16a80751b3a00340608d9900da03146c7808b056606b46cf84bd10f603620d6c4291b2e003c68f81ad07ed03160018da1085201b4007800500160a2c868805b07de08247f840c1801a000c0048d8d05aa01d42e28da10416031406086fc818b36741f483fd04f6000c6d0800f1a3e167c05e8d8b0b6e10f2006c00305aa17146d08619001a366410580c1996e466a05ec24f03f200ec6e882270e961c02006c0030b8a00246c680751b3a002c8ce800d097a02f425f8da2817b367c6cd849b011a058c1bc800f1a3e017c15d8cb71b2a06cc062400d80da003406c40758b8a368400581531b4617346cc84b1105e10b4006c02b07e900262e282c123de47cc16e82d906960ab432086a90df9000e01b80030b8a00346c6800900ea36642e38da309820fea03ac2c1017201d2006c003006e002c2e485cb1b46366416282a88007003c68f800300d63634129800d117102de120803b1d4500366c98003001a033c852400d8bda50c2001c037001e347c002800b19460754001825304aa36346c58d93219e0804182830109320bf40608dcf1b2e00348b38d98801b12f436c400383aa368c01b800f1a3e002c0068d8d016e434406c8d8f00060d4482086f900f2003c2128d1e801b07dc0ea8da3006e17b400590cf093207ec6cc8865089a367425784b31dda366c6cf800f1a3e0e8c05e87b1215e023420882c10f1e1bb400680c0889b003c68f8411006e00146518163089a362c1008dcf1b2e0bbc01e87b50e0637420fdc2c1006e002c0fd41f7806e002c0fb8d8d00120b048f78d8b08a211346cc882f01723672228c00f1a3e36bc060444d801e347c01d91731b3612e41fdcd9f04a314146db41f783aa368c01b800f1a3e002c15d80b721a203646c7800306a2410437c82511b3212ac0fb4251801e347c757800f00f2347a05bc2bb006e003c68f800b01ae126405b81f71b3207ee4178dd283ef10446b640b7801e347c05b80c083ab00dc00582c501b2002c01b85df1b3a003c68f84bb1b3612fc6cc90c30f6a1c0c3d990330982367c24c842302c607546c68073001e347c0028ca3007a00ec6cb8d8b0402373c184847883ab003c6d38d1e833f0e146c4400f833e1714007419f83f636640cf8da103ee36342e5800f9b2207ec6cc800f1b46067c6d080370e923624033800b0bbe0b141fd82dd1b3a03646cd837902c6127420484c10746367c1f681a70ac61ec43a381d48487013480241f783f636640078da3033e368401b806700160b3c9e680d9096a07dc7e741fb801e368c3288d9080c7012c850400f833e368400785c50b8e36647588dd2801f018c6ce800f1b3212ac0cf8da11f7a365c201839f07da1ecc81981fb1b1a0aec0cf8da1048635ac1288d8f083b36443958d8a83f710748f98d9123de07ea20ec00f033e3684323803700ce00142f4841d0096080401985990bc51076323819f001e17a40fd8eef1b2107ee0cf8da100c636747de8d8b001e36642558d9708060e7c1f687ad20c200dc0058d8f1b2207ec86782c1095e366c1f9c2d904f608ea092cdc91b35003e00784b11b3a018e0cf8ea4801f36441f9819f1b4200dc09287491b12019c00590d11c5e433c6c782c31b1a022c0fe8d9500c6003c0d2842f1b3a09140b1906b0e810fce0cf8da1006e002c1f98d8d219e36421f9cd9107e6367c3a48d89034e12b40cf8da1006e0494033800b21a2363c1a88d2d0eae058c3ca8d9d289a187c7058d9a87e7067c6d087491b12002c1f981a51a6636521f9cd91033e368401b812500ce002c8688e2f1b1e0b0c6ca83510ea642bc3a787b9000a002c3a8835d1b0e0c840b6851d0a66366c2538d5f08a1067e0cf8d90836b10c42ec91b107f1067e0cf8fc5036a36743a48d890862366479087cd1b3e1c646cd419f87e6361428185011b32067c6cf43fb89760b1471743f3800a002c69c812685df12741ff90e8817302e425f8da31d4a082475640b98016) (ReplayFast.packedGroup 6 0x171e8e686a28b47040c9c3456d8a8a52ca2b1c6431121157e31b86ee8aa31a644b74505896a003a26ac50d1765130e1ba86d482f7042c0bd44578a7e18fc22b83d3092912a609d8082894f027c7cf8288894b1a443498c2c893f166c13c44898a2614345154487a6ca28bc5214483811641ba240d283234d11ee94188da88f31124937862087470e8c36b44518d1e420a226c3530db110760e78818881b0884319869310361bbc7f787f3202613ec92d890287f708841fa43c780820f1c38680a287eb1a5440d86b70fe61dfc1fa43f78c7608943f7877707eb52e42d243f380fa17921f7c2e30ad90fa631693a887c7154c32986d2876b0f54a3d43a38dbe0e5c1ca93f90da907f625c81fc800b129c002438b80ae45b41f14381875e3fd21adc9cf148e042c50542b7862e47e2031c28b00c5013e0cc804f032d0ace37786710b450aa62dd859523c5000e6a08002851f15440ad427f9d8e35341278ecc84fb012c04042718a5616fa135c4cf0cb509a61da846084cf18b490742518d2a3ed2120cbb715a62ce46f78bb8847b401c8d6835f01ee47cc18a423b8786121a11ac6711f45089e2c9860f2695082e1a78196841318cc83441fd874e118a0fdc4c50af107de3b1831483ab08d419d41d196f6133c5b241b7a946291a0d9c09509724762005c00b1bcd06c635d86c9072906b626e8fd4833f054c0b1ca5b0a12292a0aac1c126e1054e288850d14850496344830e823b1a54770410f84fe440c17940c58c564cf2060c6410b8102ee3588693175102e632193c880fb1a1c1864075a7ea4b3a007c2d123b900361a6839880173ca413e8f0080131af49fd40058742471a001ca6d131100066c880031b4200040028d9d0012363416085d9017100260028d9d1b220004036800b00ea0024250849b1b46366c162809501b1002605d800d1b1e0acc045800f1a3e00146ce81631b22002402f807c8177364c6c8913b03a101d60068d8f03fa0acc0078d1f1b2600146ce81631b22000402f80d7093212f425b84bf1b3e366c6d18075093e06c46c2407581161c5c3b383f2801b003c68f800d049e1072006c0051b3a058c6c8800100da00240058d9300ea43440068499097a12dc25f8d8b1b3e366c6d181f9011a4a6c15d90330182400203acd93000a36740b18d91000201b400480031b42003c68f805f0016363c04582b306a241ac81980bb00ea036424c84bd0e2e367c060c49f24fe361203acd8f012a22f403a8d9a8177363c0458163001e347c02f82c50586368c6ca81d10e8101d62ea8da30c3e230a006c72b1b2100166c8800b0006368400084b1001a3634002806d21a2363c0fe842d02a6368c00482df04f635ac3a790610476356a006c2c10bb2499a002c0031b420004258842d02a6368c005806d21a2363c07c91d508ca0024060847b0906366c6cb84a70c3e0e8422780bb0f75000600480031b42328c6cc8001000a054c6d1800d00ea138407c80c502aa1194255800f1a3e0afc6c780c108f6120c6cd8d970c3e101422790d307d903161d1839f1b36043c6cb40758866365c1cf800f1a3e10cc6cb803d07fa12ac1f687b50e0601d2038c4e101f213943218ff8801b04740018da1000a00046cc800f1a3e00346cd810f1b2e10146cc80031b420004002800d1b36043c6cb839f02a6368c2558009001e347c02f83ed00e2417420680c505ba36546c482bf01c209aa087c433021d03166cc8005001e347c0058ca3049e0b7c6c584d51b2500366cc8003000a054c6d184ab00120e8c00683ed0f5a418416e82df057e09ec6c781fd047501c62559429287207f46c5872b1b1d00360078d54800b00046cc8009001636740028d9b00e2363c04990d1219e363406280691b0a003c68f800d1b8e0ae4092400d834606bc00640719b3200240078d1f1b3a00146cd90c30f6640cc0388d6b1b1901c6038825f1b3200240078d1f1b3a00146cd90c30f5a1ee400080031b42002c11e90cf235a368c04882b70c3e20e46c38dc7029e248a038c0051b3636646ce8071023b422c6c640718012003c68f90c30f5a41840fe82b31b8e437c6c98da303a208ec16190ac800b36646ce849d001e347c0b1800100be002c04a90cf1b1a01c40628d8f05ba437c6c982c31b4636540e88004818b002c95e90d080e300040058095219e36346cc849d02c600240078d1f00be01c46d182c501b2008c0628d8f04f20d840db8d94818b12740078d1f02c6017c6c983811b2a074471480bba0d635aa038c49d001e347c0b1805f057603141278d8b1b260e341c08d891b2a06943958d8f000b38a483588368003366406b800105ba432c24c80090006003c68f80bb1b1a37546c480e1000a367408e8da3098212ec0388d9f1b3641740468e87024b32dc6ca411d801e347c15d80c5049e362c6c9828b0702363c0e8835b1b8e0492002c0d701a2032c002800b21ca367c2828d850c16049a062c00f1a3e058c4004071801e347c0a984bb00e2367205dd0cb0d961b1c00180090932035c6d088e301763674392800f1a3e038436586c7000a002c12491671b2e10cc24084e728fa401c1ee85b7282902ee00782711a3d000606b80bb05b2035c0078d1f018a0b74147829d1b1e362c1278d8d1b263f0c1c08d8900023652062c0d705ba0306651819e817700246cc800f1a3e)) (q (ReplayFast.packedGroup 6 0x128c0ba8ebb0f5a1cb4383913d007e3a0472d81b9000d08c60758067009608042158027006e3ef411890f5053a08cc3d8830f21da140c772423188563ef476b90ed0a063d82075c42b1f7a0c2c075823121ea09ec8b785031be503ae7de81ab1b7610ac02580671ce2394c7428da91d02018c075806501ba321c733876109463a2a185cfbd024a39c409282319f7a10ac2818f4c8357012c663820100ce08cc2d98ba88353331c10082330b6616e43d8924d01fe1a2a013cfbd0352009c7478fbd060a3da2092c29b21e9009e0258201046608c41678201279a177409281a90096331c03383d10b72009c04987b115263b3c73a402787a208c4092838507fa10ac0d48387099639d4025802704024f342e28cc720ee0c2c1828309076213e428e8f2b1db23d5c79f80e5056a023c0428091093a019475d87ad20ba1ee43d7875f08d237b40d58dbc89970f441188201279a177409281a90096331c033924d1cea03ec9f44231824a06a4025820100ce08c412680c9200a08cc92681231ce90e161c283a70402012c118824d01ae08cc1ea845c870b0e9c025806704024fc404a8cc727aa29b41ea8bb2824b0804025806723de0b0487a823304620a741e883d51946012c0d48809040243fc11983d507a243d48f782310bba4d4414d82c1198e019c16e849b071a07ac1c29077024a36ac74693e908d21bc44b2449ba1fe43d414c82c105ba0c5c09f830b09950e1e74483051ec906a62158fbd179610ac10081a909162f0a0d4c50304621774125849b101210ac0258cc70402019c7738e4121da08cc1e885b907aa16645d48ec3194606a407480670a020e1a651c0950976116c3d88a92870f3e1426086d1037645f41c380df1bed2ea61e88091249a03fc9f44599823e024c3d8830f1fc614047c2449b901210ac0d18ca30936166409087230e8a140c88e816f02ee37dc14986f28b33140c720449b8392047c4048ca7093643fc87d813e893710ac65180e50346072408f88090096019c802813f060238dc0748c87070f140c7978f6f1efe126c1c342318856012c69b8ba90bc608c4321859907c9329e21582c11785328e7de842b1795321e10093f105da331c11985b307aa1a2c27b93049797140c7c14809a226202421585031ec92f0e2818f50901320248898e7a97532ea45d9c04b1f4d2ea669b842b24892dae16e80d709c92d5e31a84cf26c6198a5a2c581037615da59fc5890c920c92582c6dd1ac215ec282857695f735644e185c08d9f1a6c367405180a208ca57cc639278d06860d081a9034606bc74b41a195f206840d58e5695f339347244acb8d2a042c0c741d583aa0d0a549c06b0066093427b8f6294db12ec9e6928909ee0ec20bec09302f901c68a084b500e2437a517c315062e42a228cc5190a2e2d5a50dc0670092525a4bac22524590b6e16d8000924325d479648c38156190c8f1464f8c9e316c31e8b7e8c9f18ec31c8b648b1b2dac5bf86311921162e1a78aa9043e142c54d421f869e087c5518347151a1acc544858b0d3e2ac48668aaf0c6628ba2c5c34f155213ac5448347151a0b8c35986950b162abc31989211f51162e1a78aa909d62a241a38a8d05c61acc34a858b11863ea22c5c34f043e2a8c8668ab10b122aca10fc34f155213ac5448347151a0b8c3598695112a22641a58a9314362ac434f86350d6e206c7d4879f0efe1bdc2c5858d14e20dfc2fc821f0cba0944331901b01ca193c2508357167d286e1a78aa9068e2a343598a890c6a142c54d8a1b155e28be4718a7094370d1c1a78a8d0d662a24364924b10610fbe110860107dd283631a882c9313153c6b0496f8a923eba4aac3752845248e1c085ea917b1a7c45e4921869e161455948e38c020fea461c62b156522f6319923e90f71ac43598b8690d71a449634865899e198a41dc68f212120e67de9452906f1a6c2fd86a29063183c974482f8b260302411c24b0629206604782a4902f18ac26a47e9802e008403387e8900318cc1fd47fb829a4bc483e42cd824a0b346bd47e9823605023f2ca41021628123e6c10b0e7205ea3e5ca4b13a6042c50747c98bfa4b0a3e3ced70cb23b6a39ac2e304421cd23dec10b22611ece3158c508f631a1c17693548f5318cc58247958c6618ac52e47938c6628f2183c6870bca0c1c36a41d38342074a3c7c6370cb908f6176823c8813102443547678c624ff23b2c1bb22951cc601687308ebf128c96d475788ce3b2a386c4230e1915b6372856c88ab14f422a475581b6518a3a9c317288d1d463708f8087c71b741f1474f810e516a07ec37101f91d2e35887e88e930d2499b47358c5a33a2399c637240919ce34986728e63006c98e472f83561cca244c48922ed1c962a192388e33142451747178ab24a1a389c68f0d2a2ef20aac53302a91c4602a902083a703740e94491849a0ac4248470f82724972386c03b04aa3742385c5331fcd1c062018cc88dff1bfc2078407080235d237fc6ff0836104c6bc46ff9ee610846b946fd8a8618fc26e83d50919193e327865c8ddb061c3218fb089ab2ecc26a850917851b9e2cf861487471b7c1d142bb85760912371c4452222110a15bc34d056d09ae31a826a8ca30924109460b8bda51122f4d0b3024d135626a8bcb216628322e9c543220d172e98882e906de431a2e4c14d26b1) (q (ReplayFast.packedGroup 6 0x19ce34e86a28b3301ac03482e10cde42e2299c62b0c92171a27bc34f0156190c15744cb869e19049e044a38c6608842c193910b490d6631c85831fd5050e26588610286128c1ac44cb8a1a050a251c06900ce128a0a1d06d00d2019c43981430fd2079ca1744a38286079c3f4449d9a8e358a24dc92b093624ec451849d26c224ca24ec49d126a160c2cf88e725a6240c3fb877f20f24adc487449d9256126c9c4893a89371434496405780ae4d5a248c69120c5122e8af80f7037a4b7a1e6c3cd1b0650cc7c14409988647b45ac43cd9a7610246be4385a3e6264a185c67305ea19d433d904881ff03fc92a42cd8b2e08042de42b18a2214345b34299a4b2465c9cf423180923f1a0dacb21224106a60d48d2483574c048e98c90835332ac0bb81711b59068629e84f8824b37ac0bb8ede81db1dcc3b340eb81d617f460a40eb94ee30543008afe81cf027c0004005809600147e3404188da01041ff839f05de52c41e44007810e02346dc4005800a001c0d481b501ce012c10080eb279a0492072c1d502d9001e0d4804b0402410c8f740058352012c100904300960804073811f21fe06a49f5800502725034832848b036a093416680d701a603243238439000e331c36c8a1b053a0edc2998f3727d6047c0d084a103560224076849101ca140c76a41ab8a063ae20d4c00521fe04e4073811f000e08040d593eb056103a664480438a1231d2002c38501ce080402580070352122c9f593cd0daa00147a091f30d7608b435f82ab0466167c1fe80430a06390a021c1af01d2419c39087a50e363d2427d8043222a08c41e64005835208049f5848b0616001479d905b085e3cfc32c8f3c800b039c0d7830b040206a424593eb023e001c00282b1036a3cd2002c30b035208049f593cd0db2012c12682330192122c073811f198e019c87682fd0936001476a905b085e1f1c76c4005861608040d4848b23e64fac9e686d50d76012c126822d0d7e0aac00386bd0dba224c06b82990e46001224dcd7f0d161654295870b02010a6610081a90916039c09083851c6500163dd8299085e138c7918f431e96119400242998f761d14246916502de44747a28f4d1eaa38d4793905b0c3e13ec14c8c770bea31ea1c3c0e50e810e160d4804b0402093406b93eb01ce047c0038cc720b65104158430b8a06039a184c34706750a667948f591eae3d1c30f8756852b18d4a4e4065873e01920d4c2010096410c0d5412b8a060a52073c007040243fc09580e7035208040258067049a048c11980c90a565152073c12b21fe001c100829927d6039c09c82b081cf04ac14c8201091639d46ff800702560a64100848b009608cc9f582b128aa1a149e682fd049a167c06b8cc707fa39b427d80431ffa39bc073839f0f5a1e941e542b1a81a515214cc12b035508c6232816f22c9019603284ab20bd04ae1008299049a035c06980c9279a4fac0258cc700ce08cc2d6812b061208c436c829d827e156a095c2990096080409582330b3e093415893cd27d647cc24581b50872001c1fe829d1ce201847378e6b1bfe3984736948301ca0694021808b073e13ec3db87a2853b0a64100848b1cd243b472a429b89f6010c1e5412b84020a6424590ff025604e47344299809603aa148c6dd284508c634581d389ee13d401941ab800e08040d4c04b0466164ca2a41758d3a4202075c2012085039e73b8e6f0e0239b2031c6430359001e02580072009009e0d19066800f080421b8027000e3ef49e6848b00c610ac07380ea827f1b7436a40eb9e9a140c73840e7885605d2003c063086e009c01b842b07fa0804025806704960a745d983d10b720f5492693d5194608b40e9829b0526459400381a9022205bc0738067009600dc14e85c501d60c3c87681a1027e3b540d590670e4652da0d5ce7d1cc6393c3978e00827f0684281813f20ba51947288e031cfe1cbc732413f8e8a447472a40078402019c21b8027006e2ecc92683d503a64594088804b00c610ac14e800701d70c0409f40078402019c21b8027006e2ecc926804b07a24f541ea81d322ca044403181ab000e05bc7de842b053a08b414980e7049616e465185c507fa0c3c87681a120ce1c84394872d0f6a08c4a328ee501d638f2118cec51ee244f4798413f846204fa0e9c4371766019c013803700c6012c215829d07a24f540e990ed061e08c6329800e83a7074c025820100ce10dc013803700c610ac14e8bb307a208b412585b90bba331c5d48a1b027e126c18092a1055507c654e850d1545074e21b8bb300ce08047de8027006e018c025842b053a0f4492693d5045a039c2ee8cc70d7e1b2c14c829105420d3c1a58ba9143607c48768301046206840e98e4b1bfe39ac72a8e6102e21cba0e9d0670e461d142818ed51d7237942b281d28463019c0258201198e2ecc21b842b004e00dc14e85dd00c63ef41e893d50d7e1b2c116834f0696286c0f88301000e08c42818e3c800f018c7de80071c0907c6187813f1fc615dc0dc81f0853b080469b823280c301840328e6e82eb196473b81258a063d4a031c437004e00dc100804b00ce08cc091924c800f001c7de8e70800f10dc0d58027006e10ac7de83fd0402012c03390ff23de0b0403190f5053a04942e282331a6e09ec1e883d5249a328c07381231d16394c7428e671b52) (ReplayFast.packedGroup 6 0x8ec625866d24562bf214fcc43188a30d427688571f5e05342a48a9909220a7a24dc0970325124600b89470dba46e41f18d6105a2138493940cd819a2f72001cd430006126c26f83c30922311c74c8c4889bf000c61a8c43188213b422486490b122cfc23c87ff1eba15240a684c5187628c49e28a9889372f6c5eb8bd317b211241e18649053112460678490876b309c2868c1c853f145c61d42098a1a3112067c6af185e0a7c10480cf2336153c2848c3c871b14fc2b1432786924ae214fc6af2756312a13fc0170a9e3834582821f8a9e46e2104c6b10d5e30da067c36f019d050e2a7921a82570d9426f41158a9e1b742bd40cf8d66284435980cf131e2f72067c6b3019b14345e840af802e1efc4ab826f03a501aea01819c80d31ac47d640259d56049a00bc0170d520092033c5890b9d008e37281eb072d005e00b83b4804318bc9124017804a4aa496280250dca1574067806b00d2019c00b8023022a050c18b80af00420b641168849109e20f410d81e9001a39746a8827f06a60d7c2f8881d10a502be2a2883c80430094035806900423fe43418365062900860128143062e045401080170c521904057829f019a04648b440cd912e223c834887c815f0094372812b015e07a41b2800c815f01ac3218025019a008400b80af054a4b7c805412b804a0d2c00b802322d64b3208ac1430256009418b821f022a21b44398209109d045600b802102de0454012834b019a01ac03386990c823fe4934947d0a8602bc1578001071a0c9a10fc0170286009418b802102560334011821522d608cc3208ff928fa150c8038853109e218442f86b30c6a2b2a095c16f0042005c08d821f24d204aa1c7c6b108a10c9e6918dc3049e06a210fd26b004904ae06782d900d6019c0108017004608b408a806d9c5634d41278e2480bb093c72f4025871e21a4a2280250286217410f838f00da0d4c436805d0bda1a94308886f0c66160c36a86470cba20443f78903109d01b601292c5004a217410f838f10da0174036806b00d2019c9cb886f02564af49e993d1049e4adc95d923311b504ae0368069257a0c9c0958e72864f009424d821f10da18cc348854f23d6219a10fc025028621749b0831e81a317d4299405d864e017406888b9043e231430888a4871f009418f814281a30344193d2c9043e2312068d3cf01a222d42f688bf0c661a4403680670d5e19241c788110cb6131421e83b92955034610f805d01a2229430988c481a3087c46293cf00da019c22083d508860344a2284e2843f050c350831f004b050c03680670636180c30c8025043e231445a88b90c661854992847c843f008c00b8143004a08cc30c831b019e01ac03382dd0c2a2132012c1430636126c0348067004a17b42ba821f0ef61ddc37b879706fe0dec0e48353027a25ec01080170a12046c4cd85450dba160436a84c52919087e2ba821f02860c6c48482e30e35087e24d860302860c6c2ba890909d2033c16e918b00d601a403382f305ea4c6c10a810311be04f432081c906fe1e5c3c18599062a0d4c95b8925064e097c153943b043d166634382e90b8224941ea86b3283e25822bac0250bda186424d806900ce1bd447f85990ce6207c413879f06fe07243bb85748a671a6c29946f58e02126c2748837104e1e7c40f8777004a17b4034806706fe16640e48575a1260bd2274c14306360ed6462850d1155009601281430636231430c88b90d36180c03680670882110c1ea84c5114e17d431a91ca804b01ac03486f50e160c541a983b5042a00921dac49b02860c6c301918b076a258492489b4804b180c30c8067004a005c011822d09d216cc87044e98c821bd438581430636180c34c868b0b760ee427489090aea1f5c3bf90790e374adc492457592f601b403480670ae91c2e0a1831b1212180c4bd869900da01a4033801700460b84343871b042a08b427582f30c821df42dd87d5077215d627e942f0206042c221813d0b1615d237ac06b00d21bd41a9831505c21a1c380871b042a0bcc3bf8827106e1c2a38dc06b00ce2134a4493f68e17186428689728e03143447746f58936186438088ff0dea20da380c49b06f61e5c3bb849b019e01ac033860705ba35a478a8599049e0bca30cc6030c32183c95946198286186418d849b0e0226a445a860727351c0638081430c320c6c24d870b121208841bd87970fde1ddca5c89028e1701ac03380cf05ba008c00b82330e0221342f6849b0c324e6a380c1430636231495b891f0de31a7431985fd08a118663018143063601b4035806906a60c54a1886870bda183c2f586470c32231437888b48c3301ac036806906a60c5434385eb0c8e180ca18860f0bda050c18d8619121223ec378c6330e011866035806d00d20d4c18a86870bd6191c0a186032862183c2f6831b1d7e18644da90691345186632e88110fde40fc38089a88c07050c18d805d00da01ac4a688a511d6180c11089450de217b430c85930bd6191c4a5862b0e031a742e3461982860c6c4a6805d114a23ac30186190de301741108945043623343208215093601ac034948925d21a1c4a483150bf61a6c97d4603828623ac18d894d00ba22943788603129220dc40f877720f24adc488460380ba4acc4a2894b0c06488a378c5ed0936050c475831b129a1664179877f104e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c295492b8a222f92492c5110a1a3032491c50d154d247e8bf848e859b1a1c1664311806e17b42e183d30de90b36188830f059a4faa282c5050279244680880f2921f0ddc2aa86d69213143452348ff94ae145c52248fb8a7a1b32477c01b016121ce359887291d7013c473c0b128cd237e9768ad283ef401c8d690bd03ed236e0a6885691af144458648cf86ea03621b5c36b06da0362466c2a700a20aaa462c50d140522fe9fa8d448a9b17f42a648b987c61efc90d88b58aaa0362456c3e30f7e2292455d21b09822302095c3170255129e31e84a6914f1b74174836f24a60c542aa93f5024e0d0c01692a0914b1b740f080d887e70b0c16283f291470bb4a0747a38dba1e8a2a6c6070a1a2c3a299c5550779116636e85450a6607841de44558a9a14d422a88cf08b2499244bd3f50629223e26080d890fb195432980d890a70d9442948738d5e2fe2183c3070d1512462a3849090df150c2c0486d869e21a6055854703310cbe37281e90019071617481c503820cbc18a4867a17a0c52430c361068a486c460949f235907862aa81e090bf498c293485d86ca230418b85df0725214e18b83a2909f4dd436a46238fda1ff431147a38f461b4a424c4cf242920f635f86d4901f03540f64809a7e605b42aa8d6080d701ac0cd47c78f8e2b32400c16d28cd1ffe2a5901e8fd3040c3dd47d78c8e1b52062c2610c920314407878e8f8f089455c47bf86ea0a423dec7a326051eee93d91aa8f731c5411b86d886530d3c19447b1859e1b623d7c2dd054d1d7e34286891245050e0df933880071ec40a1800306c2532418c875e847b1ebc803921b047a15540b447b18f624bba3dbc3610dbe4c9c9ae86d48f63000c0a1848903d60c5ca1547af8a9e4c9a299c5450a6505f634e8450802f005c0be41d3802e074a3d1c01716091c4600b87108ec3005c3d8475f802e5072282c0170a090e8e00b83a284e3005c13841b3802e06ca3abc01720a5177e00b85de801f005c0074753802e4fa2295c0170a551d2600b94708e8b005c9a2472f802e50921b4c01706d11cb600b90508e43005c3a4471b802e4542385c01727e1136600b84d88e03005c9ea44d7802e135a37ac01711ad1a9600b924c8cf7005c8e14673802e45f20eec01703b9196e00b91708c07005c7f14575802e44da252c01721ed036600b80d8877b005c7c94033802e00ca1dac1471241082631d857482870ef40a183b5028608248598a20828708240a1898f019e18cc3014143894a050a30cc1470be30d1c9884599839e0dfa252c209094a166431980cf0fd6204496485ed271e17c2301c9ff11c627722f8c0cf1f69173e456810b13fd16668598a308acb4d242be42098aca08222bac2251595159631980cf0a1a2e8c4718afe8a67005c36e93a088df158c80440cd8a9e4b649d3853880070ef406686a900050ed62848c0480070ed425280cf08de14cc31986b70efe000c2848b9f204a2a5a299c46f0285000e06686db0d2e000c698846f076a51840a185330d2e34c45a580cf12ea2e3a299c46f019a12941da80030db61a5c69894610286033c2998601159a25d49bd4533819e4df4a4e42998c022002001c00305320334836831d090d050e2848c3a80070a640a1800289d3456429c4299853218cc0668003094a033c274854f0fd6204429980cd000613a42a7898f0e3113a614c8633019a000c25280cf04fe1fac40884e90a6730745ab8c2a89d30a6431984a50006033413f80cf2606191c3f5879723360d4c96485ed242a13a4267856506fa3002274cc21258e30f214cc0cd000612940678c230c6a1fac408827f0531137e3218ffa8923005c05591ab126e4eec828819a88df000c13fc53d04fd113600b83e328e110360f39450881309e4a3a82c90da90f1606982d90ea5000e00186a90199000e00183bd985a2e6c31980cf11c62bca001c0cd26c6033400184a5076a0ef41e294610812033c5a58b8f044a0fd2204d461019e4dfa1e2d461019e2e8490882e30c8e224c1a98408877b1a5c36d80cf1a620ef461a8b9d152a18cc3de43bd8db60ef425283c50c6613b4067881b0b921bdc2a4930d26050f1631986971a62033c53e88e314d10ef64c78a3081db03b497543b5819e2f5c3198b8511c62b7214fc35305ad03360668c2d186218cc5cd906915e5033607584a5019a082428686331896033c963829f174613ec80d43298c8602ac156429f85c62e8a076c0ed0fed06ae323897e8007000c6128c2315e2180491182211731000e25281ab000630a460f8c37258e180457a40038356000c252829f0892033c506897f2032191c0a89302829f4d8c0a7429f8356033c6178afd0c02103426a41ab9a86000c0d584a5185a310c61a844909da033c506881b10ae3ebc3fe86f7029a15244808a991882124414ccb57187506ae5ed8bd717a22f4c0a7860115b9053e1e1844921924d7c14c4003876a350c25280cf000630a45e88943185e2504616814f186105462a492f8829f17f42248a0d1d323b4c4bf90190f020ef41e2826504c6191c32581ab029e215c292867b0a921134194414f829e054481e41ab89a2464a001c4a50006033414f83c31a8606ac61c8e99186d06ae2528003019a0a7c1e18d43019e283440d86ef0ffa1fcc3e0882109be06ac224939f0cb211ba26fc3c324b2) (ReplayFast.packedGroup 6 0x1ad25ebc60116592f4658a860118e9083e107840886cf1b7c1b394228f5318d43d44bcb95ce18045fd4aa589d613bc5524bc396da14245bd4bb38d1e48425d4c6370c662b0a23cc589029a11e25d0c50918ad0d661e18358973f14346374b99991a2e3e2848c7a970b14444f246cfa75e242449986cf27492d6646b8b250a122c525abc6b10d662d0a5a5caad0a122aa2461c54711852d1e31b9210942b1ac43598a14966318ac7604b218c56192435a4b1189da01a2587d38b0ddd2c16a028656960711243a54afd98f22bd62848c8a861f0c3c85486d695e32db4629809f155100066da8e1300012b7635986af17fd2b6638a82370da915660b581bf03821b5a0adc55902b52a2e545833c953319b454c492b8a1a24aa52cc4510d36146c52c423b8786448c11d48a9813e22a2147c28f01b12b3616b8a289573142c5544ab78c6e18cc4fb40b1816201aa1dbc689076d2a4e7c38a92954718d43198c5a8f2718d43c94a998d22484a212c6b10d662fb220fc09f27c9106654c84250832107c6ba4a9d883634ba0b9cd2b1a5e10146da8001153a05cc7084a9d9c3e10147104a999532106c2098d82953335dc2108f7a89a73d6426984cd16052a5e25f91249527309c2678c3e95174fd418946cf84c21b3a1f0c05907c129f67b48f5f08da37aa536c3dd0dfd0f3606b829c84af095c1e64a69896615ea1dbc687076d154689591d726050fa634883e88a9f1d6412e453d8a821542274cb4503d912ee2868c0e82cf143462740cd921e14f4518854f043e13a425d845d019a00bc0b34a3186de2622517c15f0065288631b845094371a8c40f88210fde0aca508c093011e48324dac53d220d045629e811493532284157407b803e118a02dc07b00b5268e2888c4c8de718fc86683d50dfa13740d6917f0de610f24cdc50d0a222eba4bdc62b0fd525ce31f92e528f5259627b8f4f0651252e1569189055d251681d8a228e1724dc38580b88deb2adc442821d16610fce4e691e7144d0db634a948a85830b041f941c586da07120f0c6dd03c119f634a867c815f48f4057446f8a8e11ba11ac66b04691b3e31586ce85430a8437a440d8a8a10324a1c6af09a91cc60178730921f1b7448742a18b2a0a82003c089000d250619b949e8b931acc2e446b58d5e481a159c6910565075e07081d681fb034c07e44798c5e11e2154c63f0551099e3578266846b1ad411a40b7849e02da484c90914c124ee359922c8a3314649eb4745a6661d12033c69f00cd189e1948627277514669ec85190a362d9a491c511124524ce2868a1283bb07740cb492d904e1e7c41286f729261e3a47cc581033d170e35986af0b8632d4545809f17c122961b0884e8fa707a42a2916901e2519a07fc6c70d1603cc07f47bf86920672148c2911f2a506427c421384de084a3d9c6550bc91d863729088889b1b940f58724828b07ac0a2429189b60da4226855505220ef238dc50d25091816276922088e745fc98544158fa611ca12bc257199a35cc20a8d788beb1a6431f85d2823b18c408e45c38d661abc5a345bf901e15e22a6c34f0aa10c1e47c912d0da50a861e994be845b47cc4a041018b7e25142e1893b0c0a0dbc08082150a9a08b415085f504fe2fbc38d42a18c821a641ea85d30542018a116c93b060e04042a6869904fe08b238dd22d0c0e143456f4307820217b400f805900960c1c8708604860f15342f6810100b2170c34c85930b761aec363893b006e007c00d85ed04fe1e8c36884f9060d170e080854d0d321a8401b85ed0b7e18142e1893b0dba243c6b085530a9e1b54116864127061d8449993cd061a0c54091831f06963fec397856b073108b68bd9029045a13e410245fb861a28bc90d45c38c0a17b400f8059009643822dfc037127609c636e83e30f7e09c22dec6350f6516be38d819c84e3243c06c41018a9a25cc3028271125a04044a485fb121104061bb803706ea0ef41b785ed08b209fc0b585af020216f436382cd914a154c3d14101806e0f641e887010bda1a14166852b0606040409b81390af244b422145af806e17b42df85c308761654363912d0f4509c64b986050bda153434c803704e2250c1ec83d10e02252c35d85af109e25340698024929709c44b9854d0d4217b42de859712960c7c496807d0dba25924a5c54d12e618142f6827112860f6436f88c1109e0b3c1629005109a252a4a1c5bf0b861a1c2ca86bb109e2534069812700364014870427192e618142a68699006e09c41ec83d10e02250c35d85af109e1b544a6868b05960b3c07d92a30d49250e01b854d12e6181413883d907a21c042f685bd0a56048c4a686dd125909c62f685bf0b861a1c35d894d04e2250a4b9c03712e60dd41bb893b12eb0f8c06c4973806e15342f692e90d76508c36b86d50ca603642aa893a928b181c4a2494d909e1b5416783148beb17d44a64965a79a1b52188c63f062125862a286e52019255e3208ff8929b18ac31a8c5c929717d42868b108aeb0e5c2bd85750b01252628689e0801f003c18a40f581ea4f0a4a3c6c70d761602138c0370bda01ec0918270928b17d456c49438b7e16548704941849a0b0415342cd8b5e0b32302c605196524ee30388d78a1a235a49ac6a125dd24ce01b85ed0d4a14ac2dd492d8a1a144463685fb16190b3601b85ed059a)) (q (ReplayFast.packedGroup 6 0x2c06c82cf02ea0a9c15286c7014e060c884884d1fb623041b286df115600340ed80d9059e0cbc27187310bf61a2438084d30a760eb41d380c682eb0d9436f88c1065e191c15b8101036d002e00c800a819b016c066826b0f5209240f78175064907be455921b11820d941a586df1a4246b41749007038a214c136889d0e5e07bc9ba82af0d820ec411e424980b609ac3d4921b11820d944878989036a0922135c26b0c6641a413582b10c662e2c192426b9182191c066834b00b60ab415882f705821a8c22888250d661bdc5f9826b17bd0bde4ae863510a628f2158d21b118246b40e28016855b486c4608365121e26240da8d43084a05f20dac017235905d63598ade819b016c06688c10c8e05d45b082ad036a41a4a488abb156a1bdc73c41b596c21a3c06081b505622b2417b8ace85632d84060868f05620874335884916690ab602d80cd02ea2d8490d88c1068a0d048d6900710a6097c4a082ad061a089411089d4861b045c3238623210a32ea156c33d061a275a0bac365019a016c4c48b6103ee05d4a488b5702f905d602d8b6110f605d434e82ac83ef0d944c481f6867b144459d430d843a0302158c45101821acc10e8b2e855b0e3c56940cd80b6033446082ad05610bde35988488563016c5b0864705620b063358bb28563016c5b0887308a10ab61a2834110a623fa148c63d1275033602d88c1019a191c63f8b61176507de1b282e903ed0a3e2868be684e70f0c17b4235a452151422a828e83cb0c5c99640ff8baa10f2060c23515321142058c10b108501f633788110eee4c6a02dc05b0b2602c4060807d0c8220c4080869901fe09cc1a78935019a2fbc0f2817c84e73e2c4a5805307520f7c15383a505ba437c12585ea845b0d3c29e40ff80b6164c05880c10c8220c403e869905d20d1c1c88053055a0abc13682dc8163016c07f860f00fa1a84058810105be0c7c79c4227a64209ca109c349261d02c602d8b6300fa040434780ff10621aec10982b1124a24b4351866b0161084e02d88310d8e2d8c08088ad29a21f640be40ff96c601f408086a10d1e4bbc9d58c03275a1abc36e80b080b703fc160834f0c820a44113807d0d42084c186822d00b6067a186c6a1044e067c07f82c1069e190403e822d05220f641e88213079a1c04186802d07090c3607f82c1069e190403e822d05220f641e88213079a1c0411381010d321a94295868b07262494495934d0d6615044208bb306a6191c18683150db214c49b9421381fe0b0414882270d42084c19e819e84270b0469080ff00fa0d3c148821302ba4c4202dc0c10b2e1a1c320834f079a016c295838582460c541ba93ed0f5d0cf606086851a420ba402d87910a550b0607f822716c6061c49586b302ea235a148c935044f03fc2a286dd0a9a243c08086990d420a4411386ce852309fc5b1890f0dba0754124cbef02f908f617488970679016e053811300b508b622e822c8427190417483d90d4a14ac22e8212846f29a42c0422785d20dbc36a894d117e00920eac2e906de1b544a6884f02460b2c0ea41e58c6a18ac2898c2482a70d1c1b78385261d03fe080850d0b7a05f435783db019a144463740f58d661abc5f440d589d619f2058c2d721d6484203ec48900fa0d340a98593183a183c113883129121b1c11e8187016208dc32880d50122023c91b81e528cd03561e886990e0203fc35240b18d8e1aec1e88593069a1a6415b92370ea61c0407a80ff01621a9406a8249062908f641886c7183a0f441138593069a1a640f4922905221d4a0a9c36502a506c61de88f882a730d40d8807d065e054a0dbcb63036e1a6c2e341b1825601f61b2823d09121a8403e819f1062183c2c99489062e0b040d8407d847a1224350807d033d0e4e28685bc80fb22ac46086df062e4dd40e180c9059e06c403e830d1146170417586a4847b0d942448101047a164c3078831291202cc314848b0b860c96460864717650b0616082d8847b1b9461686a10726230490d80cd047a191c2a493a52762242451c89330b120c9497f814d1549122635092ef24360d9436f86990d4223bc320834b1ff615ac956848891df2304323810116c64eac3578bb2900323bc40048eb83d215141a688ea95f703cc57d476385d20d141af91ad0ec62a2a61ac6df06ca30b646082c526e90ea67c583df07520e948db8f1b28ea17aa328c2eb0ca1122e174835f235a401c3b1848b0629308e9de90a9062520060f485450fa620021c9c1eb062e0e4a51cc50d14710e8e1b283a28e430f641e887209843144c5794aa18c5618d45504c1f8c6a219260ec60f26693056811883683df1b7c1b0839903de52843394c0f8d960aba52cc1c101b1234633588d088bb47cc12387ae887f219c94e40d5804a4fd485480d508ba14e212bc257018f10fc001400b818e002a065cc81192251e462d400b812603240659267200a00dc047800a913f296422280028f7344246ed848e8e2b191c13343cd8126023c06494c284eb1c5413a82370f72034c1e6400b8016213444f4c0586ee233a169c37505a501360268fd728ad300652a8449147d119e23684671b990cc61988d649583316c640844919212aee55d826b15812fe631b85c68c47188c9754bed8c022dfa5f0cbf70a122faa56fcadf0a2e2b8a5edc5f919152f6613091ed21d6) (ReplayFast.packedGroup 6 0x2ff422c8ab1022a31e40318c8b039e2f2449186190f9916f60e790d880c7045403186410d3231e434987e917fa0d1c2e989b518be320c31a86b1105a324c80c8619231d018e22c8ab118f2045464787f50c662f242de873906160ee41e08a751892018c04b818103921b7439247f5991e2f246498459004630645588c8b039e31e434981150fd22ff4357862d0fea1f341a98147253d04565c08459156231e45e485bd022a324c31889d7159504560118c1908b22ac4358867519060bd43bb8797131207240e7811519152626011837f1831116663c8af50fd22ff41a489b30dba0ba480b8c7914c2142c22c8c48924718ac64942ad8d2a1acc31a8a0d217e1adc3c081c905591fa63f48ab119262f2417186b30c56248a3f4cc93143a2f2417186950046306435989890c561adc80d879f0fd126260118c191926317c3178bc90d6609443598c9318be18bc5e48695105a40641a98a391312286c6b04a399926317c3178bc90d66008c60c86952406204435b879f1916133c534927b147129a61a98e590da928e63178bc905c61acc80d81031cf21f0450e86bd0012082c04b81470e764f1c30f825f143a2f2434a893b24060854408832926a6317a50ecb81179218dc50e498986a62622185c69306150ab63bf82ac8c7b18f4518c6950ddd008e530812b004528764eb893a94371524a3c8c8293bf086c7c449d784362caa011cbc9192618ac0118bfd15621acc17189238c3a31e2011c023062e2982011d1ad23e60d141af892300462bf2407c0e1222d0ebe37085770a8615142bc92c9233641b4a0283af070641cc4eb860d2166203c32b49d794da000a4d1cb091756086c5b2495d941217bc505494b8a12281a328c6910ca125062d18b40926b08bc67285e18bc251ba491c35f068a0ba454545e1924651b49798b408887178422149258c2a1b8a491cb2928da2dfa484c68f2582420247fd195123923be1a686990dbe19b2228c6b7255e114246fd01d20f9235e1a3930e91a31a54901407d8c6e2fe403e865c917f0b5c8d78fa0915b08847c4876d20261fc498d8679120520f610d876722064f7a115d30f06de20f2019c22b045200ca442c92316951e9e5d08c528dcf0b3c81382fd07610f2623683ff0e121e9c82e839f05de0f242e286e687e718041f94199833206721d4c3a9110a2e5410d8b4e83330664078944e914710dca0947c78c1a52222d3cb690b4e2ec22b5c56b0f8d227e04780950925225e3198b0e8c4f18b4348886b2446206c1dc82151006189a447c61f0cbd21ce0598cac90c31824a43485d8c7e3dda40cc6e51031212610a893a908718dc7d08b47042a489a40cc6991031063e34a818e85170a2c11743af8baa475a19ac335237d06ee9a68204837306e40dd919a86630ebc183405d8662140c72e805d1a79210621e8577097a4da241dcdf9066210046b145bf81ae0b721fcd12b07f251cc2df445ba4f2116a40cc63f1f31200616188928fff44ac8eb86d28fb312d498147af86ca308c90d47a9a94a27e23c8c69527c51d865a38ac28ea718347e64711a292170237acb0526051b3e9f593cd11251aee00084011a550a869c1803304560a822cbc6410b2e08a42e041dd897e07720eac6dd121e28c40ea46a58d621ffa350c6970d410bde17b89368d431b6c6984473a19a11ca073c0e713f111ce26e86fd0c7e0f542398fd481cf28fc08b87cb0166039c4e9469b8b121ad2344c61326a119f631b89f08cdb151c88246518d261a545d84639964e18547804629921e0e8c0f586cb10ba1d82311c2df01d6186c78045fb8c0229c22e1cab3021631ea2decc7902162ac22d7c10b1629168e5b6810b14f515ae110821d166514f61108b368a5715242e444d386960e8a244c4d504421222248c8df25da087459c448989aa089456242db85b638c222ec9df0786278222ac3cd13aa08844f6430f805a0bac1874425829a50d2093c0252022049a1f7c8ab0ab6486a1efc6b30d5e28721acc69106b10f661748347202e0dbc42743cd844a4e021dec50d13450eb62868c208753167c37a43958126023c1554391a44613521c7c09310310e162a281e70b010bde055834f0a8e46ac17b8198868314445cf433da3be05b2186c6df069a0d841b99017264e223c36a42f781e24f0a160c2b10e210ade8b693c323c50ac6018902e855b41f42d19434851f23ac400816c801708bc005426b821629ba0b3c02f02d103d6124805b01ea059a124c05b01ea1c6c12481010c6a05f2124c0f500b61acc63f80f500b628c4147423d8d1e1e5c3cc88d10fd503d607a81010d4208f40f8824920d2076c0858b00849318b42868c50847b14345d240f5847a040431c906901ea07bc1e188d7020228c41ed817c847b18e408084d50d5e05f207ac1010c7207bc1e180f502f907be3478a1b0cda19ac74941dda2ca45e421e41db907619ac33a8d16836f0d3c24841838d624d620bac54503b903fe99785ae819b0d942fd40c790c2401a015c63307dd002e0058101019a230416286a10dbe0d9415b819f001b22ac914890f01b1002e36f836500b6040406682b71156486c460834d0d420cbc006839509c6076c00b930f00160d9c06c8d43003200ac3ec8fd707ca227c07f93308017016c08080cd069a0d9436f921b118200340ed801711560cbc15b86a10c2a))) (q (q (ReplayFast.packedGroup 6 0xcf61b592ce864b1784670401388aa004a177c5e11e05078e0f1836712e90afe94a819885771a644ab429b8c1a4b2212dc25b04bb27fc2858a0284b74e5c11cc94b1405086653482d682a718cc315850d18e504462a3834f0156044419441218a86458206dc3411731017e5d780db00be0c6c5214061902a39e202fc23918d6017c5b3825b189a00cc5538b0d0242303406d89690db61aac3a9861318da054c6158be50aa20fac79a8fc916d63b747b084c900c207340e582e30d661a547da86ef1276406c1aa87f9043205c40338483278d096e11c8c6b01b61a5402f8b670db61aac3a985ed0c26054c6158be50d664eca11cc12101b62c3460681ef8c0218cc14c93910ce2240a0d1c62b242104864b680db0632017c2698b6681b731bc3578c71020205f4030c62b18dd017e63786af00c231c431b810100be0c94606406180be1aa4606405f98de017c5f286310d5e290c0308c71018304040be40618c621abc13d831b175e1a5412887eb06a61d644c98e1904721afc9c285ed27c22c3202fcb0d107a2eba020c6330442238c33a8ebc804f10a48154011804e004406d805f0c66030201cc63303dd009e01c805f0d3a004401384548073017c00885130ad5009e06d805f0d460044319882123520b7c01386150081009e31991cb0b8e08bc01c80268083342437740398a1a14f455e949115a1009e351881f0fde3bd478085a91f46161c0138d51086204cc09040278b8a1284071916729523bec37c85d920820aec775401180be036c008869d0d46209c3cf837f0975004611782df00220c7c77a801393ee282410d89e680230afc30d83fd0c2a171402f822f05be0104030825d1aa200e429b86f90df61eac82087a500223974182812d06063bac7128ef705720914009829b1df210cc2148eff10563bea008c3fd0a6e1bec3d286f90e3e009c28180111df6143421483cb1df100e601e80391df23894214812d02433bec2818e5c80c308bc12e8ef480830afc30d83fd0c2a171411782df086e10e421880611dea3ccc79b8f35008a0104177839f1bc61eb488c804680c30afc30d8437045e0b7c09c813300c239746ff8e6d09f6169a030c2df057e186c218813300c204e421c84370c2a1714117833d02421ca43da839104b6068c1d4425b9df23bfc1778efa8347048439181a3057e185402f80db2352096c56188b717521d8416b838723250e4667c8d0305de33f219ec5031c650afe06d805f05be08bc780825d8a1a169a12dc1c90b8a047c090813d0e4e01bc819869d0d4628844128b3d0eb60864968825b0572091206dc10100bf017c06d8bed158d036e16f822f0bc2017c66f858d15ae46a435b8fa112760afc3cf87730efe097c5e582d706fe0a2417c82e906a605dc19d8349013717ec557405f845e1784311858d2352036c04d82df19be097402f83f515b5017e2ae83fd19be0fd45cb89071216017a12ecb4111c62b1a04dc22f0bc20b7c31180db0aba0ff42c691a916fe2ca44d589a7182e017e66f86b71f423ed45a391930f3e1d743b982b5094213141bf825d051247840d2880f0136017a06dc2df045e178431183fd19be16348d486b710360afc19e879f0eba1dcc3bf86f716fe2f1c5948c8906fe097414482f910ca073c06d433d85be08bc2f08cdf0b1a46a435b881b1fda0fd415f879f0eba1dcc37b8adb16822f141bf825d05123e3c0e7893886730fd41c843138cea4c6a160cb25191a2dec5fb883d17890afe5778b970532305a06dc03901b50aa674f82a19dd63bcc77b90ab1cb90a761b28398843b012409c8118836f0b14a5d405f80be40b429b40df93221c2438e80df09f6445400881b6842300f429b40db8eaa036c8a241f393364d1a0eccaf30a122bda0e9d209058106de23683c6836716dc5bc415f8d22468a0adc6970db61bb20a0d19b062a4edc85441358d3219b2094c091011e3f2c91b41158ece48c43b640ed843a180407640b98366196c05c41118336097c8c040f18b2e4e0c3098f8a81a7173c51540a98cf6005c14e406b8b122c82031c4211d6900ce03191ab069e21a40788091022a02ac0358329249e00cc84b845705ba4b9c0b6406b80c646ac1a7886901e20244055869900d600cc1e98457277649e419c90d7237d01ae27b82bf022a0b72031c1150156151c1a7864100c6076403580a9126e387444f83d301a6066c4b28229006605740af833d230a035c16e924e81a7018c320806b126e0f4c2a3889f02221fa2035c06b00c6079c0558547069e034c09481350336151c4ca8115015619044b288391f7a00cc0af82a881a7018c0f38547132a0454055834f0c8204dc0cd89650066034c0af815d11860f542728b6b01ae0844927412980d604a403181e70a8e2654055834f054204440cd80f7028104a608a806303ce151c4ca806b12ca034e0558547069e16dc01993ff118501ae03181d90156151c1a783d308ae4eec3ab84af00d609b4109406b83ce00bc0358129026e3f6c1ba87b10625018e32080630d320d3c2914063822a151c4ca93bf00c6034c23181b7015211649c181d302b607ca22cc937022a16dc4b241b7822a151c4ca8765276a1162069c115005e007c1e981f301a604640db47e9822a11660198964867b0cf422b8a2e822b151c34c84de80c702e49dd83d509c9008e0118c190fd2) (ReplayFast.packedGroup 6 0x40ac20c4153a21243fc15741299bd24232060c1530a1a064437881530a1a06440948c730c5603020d6c3170c5104a62868153032204a41c980c0832309fc1ed412982a614342898129185e1b7413f854309ba1c9437e863f07aa17d42bb8fd5097243543884153868204a631586af0181005e1a3931106de4c3c92981c1002e1b52090c27f033d02b683e804080f7150c26e86dd024201ec36b87510afa44fc17d8b270c2a3ce203dc12109ba150c2a986dd10de054c30a906d05fa0eac3418687004a09fc054807b032204a4247848d220210f4339912d003e49f4056816f20f6510c17d822f00260aa2094c1210a8613742a983ab0dba21bc0a9861520da0f3c1eb81ad0d921c04064812920e2213a0d6c543113e1c020c8d17f03fa10f203dc48300f640120a9c6e32212090c48f93a282431374090815327261d440d686c904fe064422941ad82a641b409093930712150c26e83ab03d9054e2a184dd0dba048436283310d922c9c30a820d035a0ee40a98e39063e0e242c041538f960d6c936815308f906b626e81ad2212095a106c6c50d920d3c4b080108243048410643ab8dba2d12106c54309ba1b742bb8553041a1b04492910904863f52106c4dd0dba0cc430a93a28243150c26e86dd04fe1a5ca22875102420cc45a28553024e173c3459149090610f41d5856b041a16a22e7c1210d2e150c26e86dd168a049c3a89445066209fc9a68d7f0d9e16a635484830c86510c11785a780ba00e22cbc5d522524c0a2cacaed14de073c5914587858a20022bfc9bd13de073c4fa4575899e18d434991a11f6a1bdc534456b8d2e184c2ce868a893b37e424e455f8dc246922a7c54f0abe05f22a7c4f30a9e010401c9361143209fc50a829902bd157e2858a128a9f1424509454da93600e229ec68f099e4dac33591ca8a4b040435144f39266287a278c6af12f512be257815e89cb404c41082f30cde48aa269c21b127505f651a800309a617b4315817d019e183451986490cba204496e815e89a74b240be44af844200e20beca370202033c315817c88bb37e46b241db86ea253201cc9e1007214344f54039807212ec4f3845d03b621ac4f441db8c1612ba01cc4d313d612ec4f3810103b6278427d803883b712ec4f384d313d6057c080863303b5134e27289e50dc21a5c0af84bb13ce134c27889ba89a713944f2827f13c6150c370869702be134c2b189d908aa2782269c4e513ca09fc4f186b109a6276c0af84bb13ce0fd44ea44e58d2e057c25d89e70db61394278c46f0d4227644ea801309e11396269855d1102139427986af13d113ce26989db0976279c34892d489cb12ec31989e689a7211c27289eb09a609944ea44d389ca27ac27989d90d2e09ec26980c689e7057c25d89e7044a13c631d893a89cb12ec4f384d313d218b4080815f129e076a269c15f0976279c4f4862d09a6004c804893b13b1134e25d89e713d2161435786270bda04047ec89ea899315142a644bb897625244f544bb895e1b844f0850b234a0762257c9e50a122782256c01312751286340875e8907228c3dc441b84fe2022108c41b0421118e2c987c6866b06fc19a44598aea0e7222bc62f26d90a1631b828488ab042c276814d0ff64c6469344518c8618fc00841d983b210fe1d690b313b910863478450875b0eb457f43f78c6e18d45ad8033184d0f661a4833a86331a542af821b106900862c4802084cb0c64269417f82fe098e4cd8bc482ff263c50340ed8db60f62062cad501da2f042fc80c481db2d745e286db09aa2cec0768ad527322efc5ae81a3178903b656a84d516ba2f1459d86470c922f0436d88d50daa2efc1a980ed0c020104a4d83610fee325c5c940c589aa2d745e28b3b018a010436d836f1126191c0bf84d50c56250c32e88112596017a0bfc5ed270a057a04ec36f05d2403c2bf931081331124317814d202a349c83e81a50ef61dd43be880320321e0439e8f970a4a46440bf867709e213cc1318265013a026431084ad20790fd61fa863b044a0a2434a820705f205dc96a43f5844a18ec6fa43d3844a04521e6c69925ad0b9e44e82e6878f0d7c1c8404192562fdc1e38a170d122fcc4958bf717120f1c9a8861115c601045fa43c780be142c5ea436584420fdc2a7430f8c922e0a12ecca11a36101468a425b9902088458f4249844227aa11cc4650491065625e8a9682bf065450488c5141e057c12d895c832b23145078239259103ee971836f05d2065407d814084732314507861304b9068e30686a682bf231450781a30472057c4fe8543061e1ac413f8a04861f231450786330d22087e35b91930f3e13141bf81c928a1057e0af825b1415057e348815f13da09fc50283cd0d62225a0afca0102be0f1c507415fa88a17b40af41a38632230412d86db06ca1ebc18793cc82bf1a4426a862b128608e41e989bf02be40640d186472606087c1fa8a04834713544a1869103450fd636d86970a9213bca3c85c9140227ec1f5c5430ac50f4e11c858510a215143508a010796191c3de827f0a9233b450243cb921e4c0c4498553119d0f1e92b83c314050cf636e925306de42cc17494d1129a154c36a937527ea0b2c19e430b82160c2a069c0d307d60d6a1d4cc0114c50e46174843e85e31b2c19d833f05e251f21c3c5950b810dae51f945d13a5)) (q (ReplayFast.packedGroup 6 0x1ac40af80af021e00cc4e98a630c561a5435b86410d320d1c2de85d314b5044601987ca821f02bc3208a630c56048452a86b102be1a5443a8a3f0752283435b87eb0ffa1e7c4088901004600e41bd886106a628dc4189245042a08a41e4818f0e421f2a057ca6302be27e4057854f107a27aa057c9f914c618ac0908a550d62057c1bc8695015e1adc566818f1f421e7c3b9877f06a6097c1bf828905e605dc08740af815e057a087c9d301e30b841ec40c582422954358815f053227aa05fc103022102be10d89ea81171a4c35b408997562a2404f8b40810f0ba4987821306861afc44e86d6810b164c34c80d70caa092c3d985eb0c1e0e02003c0c1061a001c42c830d000e021485989310a1224ba003c0070112021c04580af11a5023639e879d0b31022e04380890282212a043c00701120214043808b050a1dc439e9187018a03c404680be81e30224042821b017d031645990b31089023634a80870116023205fc0c52166057a003c089000e021c045887911121a4c43f88770436023608786750af9022607880bf000e0c34044808d010e05b447a88e910fe05fc47884ed039e217a0b6c16d01e2021405f830d02ca062408581790902245a0c4c96700be24bc23e87db230d05e6044808d010e123a0b6c085017e001c044808d111622248c187e30f1611c444181658db6005a078c089011a059439b90190f0203c404286db017e1a5c00388f508e2245c1a380fd0b9642cc988930f24a6229c44e86e7041d05960038141107e14344314141a1660212078c4ef0a4d02fe05f80850d2e001c13f86db01e201041a39311261e0dbc174925302ca14c4173826d041e05042ee884e81e302fc0788179010a1b6c34b834711220566988852d24a502fe00380bf04fe22342848888817f02fc044808704fe05fc0ac805e817f02fc8c387370f0211c428488f0817f001c1868089010e02fc443415991fe11c20aac691051903c62848914817f23a423887890e7a247449740af839e3ba48c34085936e0214186893d000e2264357862b015e20cc39e918704fe2672057c695121502164c5897d000e226404480870832022404687372032120a003c007011a0224057876920320214241898a810b09fc04240af800e02bc2e788e0815f021413f8007131602bc3ef8803136e001c0b7858b010a26bc4d586990c82148a057c007011202342414085800e26dc003890b133a02bc4c586b10d2a0214470847d0fc220cc316862f135600cc4b140af800e02bc6318926815f0c34003893d12161a5404288e10d6611c424087830f02040c3cb87bb141a258a042c0070112022c4858085124e3f4c10d88c6810b09ec0c34007861a0a0c0428007030d02160428007015e022404582df1d6502be36d8ad8810b1b6c0038ad9010a02bc0aa80870116466c6f08ddd060614046d24085800e1b6c044808d0116021456c8eb6810b001c04280af8db61a5c0c4818b0a25021636d808d010e022c56c8dde800f0234043808b010a02bc0ac80f102da377c003919b280a02fc9f9416da67e03c405780850d2e05b43a786a123360cd422d416d81e20564057910f260503c60ac80af010a0224043808b01e207040e380071b62443c44940f1815e0564042937101e1056e17d889281e31a5c003816d237e22c4016868b0ab6021c046808b1bbe035c26084bd093e03c4195415982b602bc0ac826908c20ecc9714159810a021c057808d0116377c003833702b24e32078cdf1049a3762057c34f0d2e1b6c1ed4085869e1a5c36d83db010a02ac057808901160a4c0788953122e2be447a40f18112023435880f123050a4e044808b12a2245457c88f081e31a443f080f125fa23b2078c7e30f161f84348847125fa244a057c08501120234057891b130623f423887890fc2460c4b840af810a16a405580f10db60224046808b2682102475b40858db616a40558697010a0224046808b015e4d0475b8ccf19a20a4c14b8463065601ac4ad899708a6268214bc0850d2e16a436d80af01560224046808b1a8617cc4c1874b134902be053834f0e2e0c9c05782970aae0cfc1b880d88be702ac3488089011a022c6a1934119a220b4769901912ee460c4c345a98db6062c1a786970a2705e436642838a260a0a2b5c27f2681144e1a78512850715ac14188cb27820d2447285a911e115ae2b585128b9f021c04582848ad742cc1a4856a8b531acc349857d810e022c14286371f3d15ae043808b1096215423887870ede0a12186c6a90619144e0bc93c08a1b0224043891d02bd0c361868899136e25f4485862b0d5e02240438ec8891f460c3ed891c88332474485430d92161064044808d04fe262c186892708e21e243f08483a30625f2186c08505d20c32240c78508e111f60468f8c88a71f0c900441988321aa4284897c88331aa44ce43db82f24ae21ebc59f00210f3e1178e26879324ec50f43b782be41f42a740ad815a05fa0b3c74502ce0cfa1d5d0a7055d083e107836f0da9027604e86d4873b0edc38043938d6e406c3bf82e305f22b9c10d8b48871333bc5c2807d26750d06598941700664c22198d09f073902961e480a480a3080402842a98862020a121c2432251095e34b833084874e548964199822e44248328198841b08842f9848083fb057c1108a3c80032a740004191901a) (q (ReplayFast.packedGroup 6 0x207c323876b03170a0412f822a82c743340b1821b03ad058e866869d0c6e1a8c0eb881f0eee0c4c21040d182962d545a6816316e204040c590cd01a1062e5af86350a7a1a745b792d10b8e1b748754163829604bc1eb4115825e05240b18011022a06d402d90cd263e075c0c580d196ea03445b9418b8436062a0ebcb1d01a22c6a0dacb7717e2069e31b93131275045610a81a716ee2fc408a8c84834f08540d386350c6e2d7c5a190cd20f22afc60a8b72834f08540c5c10117de10820b1cb55029204bc61c8637019e0eb410d890882970524097814b019e30e45aa863702c62f4c171818b152a1874614418b800623bc424805a82c7000c34c80c68297052c34c80c71182191c0c5810102c62b8403e8b4282c7230432381011156058c1f783c50711058e34e8525103e1ddc83c821500b6058c8a486fc83171a645bb8b1f0316031e0888187018d052e0a58b77163e3204456825f235a062e5f8883d1909052e0a5863309221f220a5cb1916e20404a0d807c829304bc5ce8bbd0e262b4c0a48ba70c6a1a74915882117761bba0a4cbbd0a222ef4569814917221a7491588270f3e49ec0a4817f0dba2ef4569814b150613741c2869d24562e4430382f7125a2ce20a5cb91029605fc34e86dd2456209c3cf837f03921c920a5c607039e0dfc3cc823d104218cc41b8bb7219a2ee20a4c8f7177a2eb40af81ad0a2e098a097c149031604bc3548b90825f2b4c9b08bb70c0218cc1bc8bad0d264b243088bb9025e03b443d8b8706b22e9c3508a83029605fc2a1821e831705240c586db259241b49b093950bda0c6c01c8a4f094629420c5c6a90313263c5124149985228b48598509186504be12093911721049612c907903fe0ae41ae839b0489037e31b814881af0b2ca4a404981be3dac02484ff1ec9012606f8f6b1f8e012401a885b00fe020c45080d7024a04bc2808e7a824b3d7c71c84fb1bd63b7c09281a70ac20eec750846514fa08e413d84b10d5a2bc206bcfc7003e035c7fa40df9f8e007c06f91291ec9037e03f885b1f8e012471c8f5f1e0613ec20081d91736086c5a992b50005035e7e380490106228406b819303ce1aac97740d782de035c7e3885b0032007445081891eca037c7b4811909fe3daa06fc85b1ebe3f1c0248e39114237ac1ff80de8313126406b8f5f1bd612dc25f84bd09623d9c7b68f6b1ed229f41d089910e0a1e343d0844f1a9609e419b832125023d6a0bcc4d5044232420b6cc85156650845ff41678b5e2b6a0b1c85d00b50506585813598ca08843008633026a4b0c634413598ca1aa40f78c0a82434c9c3db83450bed04662598a588223243c46081b52435043e13f8c8881cf05ac0b4801b02cd03160b180af821e0464073800704fe29540878a3f0232274c0628a63015e28a40af887114961f2c0908a5f013213cc08890130fa20bd4a0482e107720d7c80391ad105e47cc4334121949604640878a3f13a6298c0af824904e504660878a3f015e28a4372854503d20464090822d0e6227e40af80af14520d34531862f0d5e292c9b3808b028e05843c5832d0a9d048652a8a4b09da043c0578a29147e298c43a856d0a922cfc45c8022823304840818a5f015e28a40f48545021e28fc5318a4b0786046404b9467028e09fc52a94090f9e463a08cc121021e45b493b8a5f147e292c1e18103015e28a40f4816f018a15740af81350e62455ca2781191b8a34a46e580350442075a09aca3f14c618bc52a83a9082a5022090ca6314be02bc51481e90a8a0d340878a3f22d2065c04b8147149609fc52a83a90c5e0f0c4d8918e821f03140578a2914c6057c087814113f204d452f9009024104d60578a29021e0d343728134828307a41a685430dca13dc3218f9d015646ac16a87d3046a0ada087c543018a02bc51486e502be1f2c0a084f3068a206452f816d0ac6045c087416d94c6050427980af14520d1440c8a5f0c5a057c4e986af0f522b2c52541418f9605044fc8a630c6244cc0af41418f96150c3218117015e28a4062815f05763fe452f810f849232ea062c0af145205b40878103018a1f2c0559168818b08540af81790fee1dfc062810f0f9605e43f69019147e043c081816d015e28a4531854503d2082c95f81470281043e531810f14be18b410a86af031e057a0bcc10f14be298c10a8a3f1a7e292a0b6c10f045d04861e9854e821f08540578a29021e04843bd90130ede05b427983450222206451f89f914c61abc31e815e82db1a640578a2902da298c3b389f8824308540af80c502be05e40878699042a02bc5148345103204842da85b90b620bcc170835f235a1d8c9a7872b04060cbca2a803921460dac46c4121815e04845144179821e1a640578a2902db1904090c9610f95043e10a815f106a02bc514810f06961904088854f1032001c0af8699015e28a437288fb14aa298c4388a3f0132148c4e94111815e28a41a586990dca190447d8a550fba20641d48a4b09da3eaa087c7dd0d32085453180af145227e408784f3068a206451f811112c207a409080972902051c0b08141a43e2952090c0af14521db4531862b251e0a1a088ca3f13f21db420f89d2821f27e43b68a63042a1d9a062d0790a9d02be05780c514bd02be531862b02422954358815f0d2a02bc08786ef202604441db812114aa) (ReplayFast.packedGroup 6 0x10b4683400f8142092422080c500521a6434186c50d721a5c9048de90c2a04c408f800f063e346412583310199092e34183831046196a007c11f0d3208bc90480c500521b14360824b027a003c10088cd058e196c2818904801f047c09e867f0d0617ac25a800e84971a646f4822f241200a4361867f0d061ae4a3f91751ab204dc2f58203249e12d4271857b048b180c18a4131818a00a40988245198504c60988211805232f2098c6970d3203146f480290d8a1ae4098831f04220c0c8a7839884231a5c66284fb0182292a098c6970d32031430a85c50052330c01fc02919ee0c140988699045e09ec0148cd519ce084437c86fb20821c1c6b5803f19d6428c657424980523262122c699025a04a2050c003296a028434c84b105623fd2120c699074e11dc1f241d980b200a434c86c50d8208bc158916b07ca12141d540c5805233c2050c25d018a028464f40c58806104464e40938d321a5c0754029818a00640498029011e3a6c8fb41958e3603a2062c0c5032a090436182cd03b2030434b869911e632545ac81f3053203a20ecc0c10d2e17b434c86c5042a0764598930f0d321a5c3468add0d6e0ce43bf8bc720f22fea120c2c50d720b0c36a423d81821f2a0cac697046903160608697032a03120efc101018906de2f38b26832b08f40db81950d321a5c59392ab0ca608f406086c50d720c5c116872f06d2077c1cb41b7862e34320cac0c1047a06540db823c81371a6434b809a836f06dc16a80d906c6077c36286b9255906de34c867f0d2e430486582d9044206dc593423d8b7e425c35c80d905860b1436a4239844a52b211ac0c1018908b634c8697045e0c92110c6990d2e24d2104c697164d076634c828a82fb178465d40038006263c0be416385ae4d6c5a341498192213a078c3a102c5033e3008734800703045d1800302922a6c34c80cf069e190429192ee819f2d6c1048149153608840ec8c070d2a033c35b893b05ae3e843bf8bdd06a6097c07882f28413086c1d64149800608d40a48b5b0c8208248cc83b9061630c204ec6dd06de494c487809c829308240ec8c07019e1a5406f8c3f029208b211ac0cf04120854116cacb186107665d18235153608b45ad8c31021618dc067913307ce2f743b7822d16b62e8c8d6825f13be0762116cc4b174608d454d8695019e18ac35b877f045a2f748128c30845b08d41a580030dbe0f341b0869905d2401c460921b02b208b444e83b1078d08d69778c4b02222f742a28ba300060f340ec883d16b508861fb8002841318ac62541ef948a03044c78c7481af030406b8c8d0a1207ba06bc6a901ad07be06b80c10d5231ea06bc0d7010e13540608c7b03de2c4a06bc20901822f5c06b4209a6c6035e31984d5018208e43cb8209191a306c55985c3039e1354060830b22661ce43e6837d07720f0c5ff8181028e0d4c6308097262217c496786c90d7e1b14365849524a61b546bf80d68413135411e820904421f141fd420989aa08d453785950cea0b8c10487cd15ca1864562423d8db61a5c26a86910ef61dfc80987f30d6e0acc35886710d660f0c05885a504421224572838d160d08e626a86910eee1fac8fa8675044208d613582f4845b0d1c80b884e84570d242914229877a1e9a113c635287d083e11782ee83ff0f8c1b38361264e532445a41d78e5e15543a440d58d3e03520e0c51b0a2a31a20dfc0c10045021e04380c1182106d631b84d2810f263c51140858d32164c174868b06de02148c6808683631a6457d4099860a0cca003c0070131062e003911680cb001c0324165800e1d020b1c0072079005600380148297001c3754149887e086c5d141418aa602a209ac6f7183d04967de84e100fe25ca08ac1bf0382466a068d0b300b6142c52040b18b3e02c40a08bac816302c402d85ff0a2a03441f48a53216607bc58b40d182be016c28a90b302fd02c635480d10b3e049411784910c66016c2ff86db0d2e0ff46058b9105be0f0477c80b107ba11bc08a41258d522ba2068c0d115d222bc13240d181a21aa451240d181a2016c5d68b910a2a467c0bf40d180b6167c09a83c101a2059408ac02b1799034602d8515233e0c741a58981074502c60588a8e80fb18c41718bd880b7030402d812f00fa03445f880178dbe005a068c12f02924ca4642862b0e261adc3bf81150256031203ec12f1872016c0a48c8500fa32040688c13163e49c44b5903f0c921fdc3cf875d0efe0dfc1bd81a50249034609781491872096c03ecc8518261c4c03e802300d6097c06888d717e103463898c1300fa008c642862b26521adc3bf86490c821a644688811022a00cc0688c54822b2aac8128c6881a30d3c291935318f901f63208c850c564ca44c6860f106249149c18c69042a2b2c49d825115562fc41a9872080b7052409787130296045402d8b771872304c03e80d12652058c14f813e81a3191c0688b770c6e1c4c99487eb00462ddc408878f0bf22c7a068cc1316ee1c4c86686552652058c14f822701a1058e9948b7718fa061c06f8aaa81a3321462a8655131a1b746b0855505e20b3406881c906fe0db43cb40d1931a06c203ec12f0021016e0a580d1029218dc08a812f00b60eb4303821b00fa1394323876d0315016e00881010c6e058c02d8215036a19ac21041b580b6085431b86a30b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c21c842f25562c9c68d8503199501460078053001e19fc01d803500a210c434b869900521b0421c86150bd6001401e86c30d8a442424b82af0022002c182822c80a300a434c869700a21b140078063221200ec01486c10d3219fc2f28005060a3384157801280c7003c029c133018900f601a803b001e00a434c8697086e10ac95580508077031400786c10d8a00ec34c822f009645ac01483ab21de018c01a803d08622464482403d807a018c00780c50d821b1401d8699045e012c8b58029075643bc66585011a3900f600780c500761a6401a806321da1ae4361857b000a030433f86970bda00f421785e7025a008a01ec5ed001e031401d8699045e43fc09c802921da001401a80c10cfe1a5c5938bd115ae179c25f842b00a600f48d5809b021632f2029c06300521b0434c803b001e08bc362804b22d60eac361848d00a64592031c00f018a1b04362803b0d3208bc025916b00520eac8779209000a1a0c12240538076003c02580c522d6080c87686c50d3243fc09c86c3032e37a490486830d0214d402980d905a20392029c00f018a1b1401d90ff02721b0c35c81430dad00f6007803b000a19fc92885e6807700ec01a80c1001e1a6434b803d00a610c42158ce51a2a13ec97a8bb480a700ec08180c1018a1a5c02987cb033e003c34b910922d20c7a029c03b018249040818035018a003c01486c30d321b1435c86970d8204ec0998cc10bc223cc15782a70b0213742bd82cb0232459201ec0530bda00ec01a80c1018a003c33f8063086a04c42f38305198200f468985031989018e02985ed006a031421d9243001e1b0c35c86971fae013447c88f302663302029c03b006a0304007842b00a600a401e8cdc80a700a467b403d8d321a5c27d85a118e900ee00786c30d8a00ec0cc86c100521b1401e82af01821a6434b817c807b00ec884800e807703140078029027232f201ac00f00521b14360803b135200d201dc07f001d00d600788a1001e031401a81390076000c06086c30d8a1a5c0ce82110126334c6548177157100d601d80c1018a003c01486c30d321b1434b86c104fa4a5415f82af0f9600d40be403b818a12a40074035801e04e408b401d897e446a007c035001e00a434c869700ca171401d801d193233ac67394bd06a2410437c807907fa29dc30d8d06803b00ec36080290d8a1a6401a80a5045e233400e82ab056237a403285c5001e1a5c6808c9919d6339ca5e81851a0e186c1fe803d19ee436c23f8ca519fe02ac861811b0f6a32f438193e6807b00f41fe85c500e61be48208d6a8077003c0148699007608bc10190a304f645ac02c8d01193232bc67b846d082e2baa01dc0650b8a00d400780290d3219fc36286970d8202946808c9919ba339c01d81f9016e179c03b8d0704f60abc0758a770e1a02f41f886f90bfa16848208bd119ee08fc02980c307ca11942848062816f00a466e803519ce326400794bd0d2e01942e286990c360ff405b40a58052326466e824f19cd024e34c8697006d01de01a8029109a01dc34b8699005233742f085fd012501de060822080cb00a434c869700c900d601486990d2e00d4032c61500a32c9c683403580ee171400780291a0e340464c85d90bae038c67d8d0b081600d46578cf106020c1467a8cc3057a06bc0328dc701ea33da01ac0291a0e340401a8cdd0d321b1434b86c1012e0abc01bc0c10bc100d601486990d2e00dc6638051045e33dc01a8caf04f6029203bc0291932003c6808423000617b432c84431a1500de02c8cc6801f00a464c8077006e003c0148cdd19ee09542d080938d321a5c494405789f644ca01bc0770126109c07f8101006e00a41248057023e038466a865b019a341208cc4b3023205d4271411f801e01dc01486990d2e33ec66e82550076047c8b9412d8bde065202bc02900ae11dc67f40578052015c07ac47f19fd015e34c90f9001e01dc049842701fe040401486c50d2e1b041578057138603d466e8caf197a2bc404482391281015e0148cff0d861a6436283a7048249dc02b872d033904062f6867f059e178c0984093812601da07fc0770bda1a6433f8697036d02860608b7a80ef003c0148cdd0052326407f802919f6040401480770866341a03bc0a101fe0404014844119ee00ec1fe85c500520e7c03b824f19ce175c68584ab07da1ed4381853719aa23cc2b784ff1a0901de01d83fd0b8a00a403b86f90f5641041f6812d0956339c2eb8d0a80ef0ff403b412d83f24a5a080c0ff005232640018029081e33ea07fc03f0d321a5c216861a819b00a427f8cfa814300a468386990d2e185201fc0291a0d003e0ec80a1026e0d4c09680cd001e031434b8699164e17143418101062a2f4401f84fb193902860968103019a003c2f680a100521b0c34c86c50d2e1b04100822f00a22b5c46682c702022f44085809b01fe12c42204137818a00a409b830119e904de09680cd001e031434c8697026e077c59385c5007d077e1818c9a830b00a41298c98826f1a0c18a812d0206033400780370bda19fc0ef85050bc904b600786990d2e2c9c066800f0bda0314014867f04121794108812d026e32646618cd519ce0384129818519ea1b442808d04841300a434c947f1979077e00781318d32082208fc5c5164d0336007869703bd003e0508029001e) (ReplayFast.packedGroup 6 0x4b24487806f003a17b413f800f28fa08740158071154a0e1c374804b00064e5402a804d1052111c075852105c21f7480987f105e6299c5438def150901c600e92c900021aec0d480030c2601c2015d06d28a208742bc86a92592243ca3e854500021b84437804700de00742f6827f289600ac309804d035201c68598012809b0b7c3748055009a3bfa02ac2df1df10136374882908ce2a7c535836514fd00aea2885790dc221bc836890f28fa15242a28001008e0074001870f0d7600ac374804b80963c1c2008f088097101c2098f04805709fc552800f0dc2068c85980a727390076964906d000245ec814822f0b6e0074093811b21da026c0d09450803b0004964822f26c2000c35482df0b6e1b840d1902920aa454c24e40018dc200ac00e8001011e01340314001805641b496480731bd201c49818893038e09fc00e8fdd2412012c180913b0a92154c2b482b10bd23f9c06680d3000214cc16482d2800337a415885ed001e000c0708055027a13e408c816900010386119805b0942185a069c43307c103360389303005641b49648073056204b413f801d1fba15a444983010c864e4c24a8617237a166c2f54073803a01c498185690aa6224c964802b0c8216dc0399411180901ce038802b003a4c0c2b486e1099209fc32080730ab24d8400181a328e64b242db8fdd009641b42f686a9001e1ac418d811702e63a54550821f138101c600e804b00564b2437080cd03464d8432084c90b5a16dc038800328e641b40d8831b01a503360978555259200ac90480e110fa185a000cde9019a04f400040e1805637a4158827f01c23f8406640e1803a00ac904812f0a66137437093950aaa37a42f4856901c6012c13f800f027a046401c80e102be076c07682e10a9e115408f412f81c6007425a86a90dc235842bd86c70d96284460240e3803a12d401586e10ade15cca0287bd2412068c32b401d81c600ac9648127056204b400e9302825b1b8412141278dc2068c9b0855081c7012c08d802b00b24b242db823304fe038a08dc6ff087a000a025c02b04fe012c071823326c242cc13e4119869e5002015c02b0b0e1aa416e402b871e00ac15281190f4609fc2aa81408203224c2e885d7004a0c52070c9d1139a271c0a789c4814f273c59f89c48003045c00089d1139a271c86489c4805700ac36386cb054e15142a1838f009a243c05385532606077408040a781b219ec9bc404d8ad2358498184b5180900ae1c786e12592046c26482710c2e00ac8848439081900ae370838f0f7a154c2aa80d9023609fc0548329009a15ac05384c92592185c015842d21660344093402b8dc2046c264838f0f7a154c2aa827f01520ca402692c90c2e350c2f6906d001e1ac41c2858101c2063417082fd0426194401c806d02be153c08f84fb0d52087c0158a26823f07bca1e8a46809b1b8408d84c9071e4b241388617009a10cc1c28038809b41b4370804d02360e3c3de85550aa6036426492c90c2e009c219838501a20f2c167805c823742cc08d40fd868e03f208dc38f0d521b84884811b295e047c08b827107fa1aa41fc80d387fa11746fc80d31a69049e1ce81da823f1ef42aa85530dc21aa408d80d9259244240018613272a10b426180d1059e169a08dc4e90b0104663638c0e82030ebc98140ff838e09fc0b583711c7502fe83c907d042a02fa04ec27f001d0016002809c81eb001411540c7800a031a079c005122103ae002845a81cb001437340e3800a06ea070c005108103460028126819b00140e940c5800a148a061c00512c100960028024817b00142e940b7800a137a038c00500e102c60028380815f00141d840a5800a486204dc005262d024e0028d3080f300148974077800a03ca039c0051121019e0028ff880cb00149304063800a0a8a02dc0050409014e002868a807f05fc5449437171900ee33a86af09aa306c3bc82f4805314fc007c03b0d52003c0c4803a801f003c01f8bb900522edc14d803a807f003c01f8ad30c5617e4324865d10261fe4033805a807f003c26a4029816200ea007c03b016200ec01f800f216627cc00780530076132c0144053807604bc28581ee80a30ba401e403f807e00ec13d869506f20b7c58c84bb0db64e1418d85ed00a500fe01d805b04f61a541bc860905be00fc028831b00a733cc0b1405180b6182410d86370052293499588110ed61ddc14093df04be084c2a7403f81a200ea01ec21b0d2a22fa01dc0c100520d0499487130076315402d84cd163e18248c9403b80b600ec0e08c7c8077001436e803b17e200a46988b77034e2ef201dc00508de00a201ac4cd000500a602d80c10052142c6344029805242cc0074029805218ac52940299482057c0078035149e0304057803b13e6157c00186e11392042c1859133077e00a201dc9c9001e03040578035149e1f9431b815f0dc2068c899833d0a9d00d6060800f016202ba014c54f001628ea007c00f149a263c0608c7c801f143c02d400b87d60016360800f000a4424361803d0d8a0664029849700521ae434c869711f2067c65e81530022002c0f487ca800b014401a803b001e1b0c34c867f0d721a5c062813b00a6160401f84310c2a17ac4798005198100fe00780c502761b0c35c80530b021a6434b803f16b218040ca405380a200d401d800f0d32)) (q (ReplayFast.packedGroup 6 0x4ee0608940827303044d1413781824f6a099c0c10b4504c60608bda825f03045e5412d81822f82093c0c1152504860608adc82330304551411581820742089c0c11a1d0446060890c821f030448341018182225207fc0c1113503f606088dc81f303044cc40f5818224fa077c0c1179d03b60608c5281d703045b240e981822eaa073c0c11811038e0608c5681c303044af40db818229c206cc0c11559034e0608a7a81a303045cb40cd81822e32065c0c11769030e0608b24817f03045b640b181822d42057c0c117c502a60608b48814f03045f5409b81822a3204cc0c115cd023e0608b08811b03045a0408b81822b1a041c0c1151102060608ada80f70304577407181822c52037c0c1155100ee0608978804f0304a0b40238dde20b48098781017d00160608023000a306c0378bff0916030401d800518360f340378bff068a009c36f82e902b20482037c0c100dd009e060827f000a306c36f802300f6009c0388bfe80f703040028c1b0046009c0fb8bfe80e303f40ff88a4807703045968179007632340608005183601c40888bfe80e3030413f800f000a306c36f8023156613541909079029a1dd440e9019263205b201dc0c1004a008c2ae80d6800b030426a807106de0ba401d929d028e008c5598005191a073c63d808d02f500ee06080231566001464681cf06f2135434a8b8301be170c01d4005818209fc00784d500e213bc0118ab306de04fc3238d610a924ca4174869500f22e0c002930907ea1b240c18025028e0d0c6a2825f108501e61b7813f121e1b7413f82e9253a03f41c88f91015e213a038c0c117fe01be0378027191901be0608b8e804f030413f800f0dba13540118ab308aa31ea011c0db018201bc0138c1b11de008c13f807111d60a3c0ab841a804f009c037c0c100e22ffc26a80231706009411290792026163406084d500e22b745184023818209fc00786dd09aa01c45ff82e315ba26e4264802504e2008c27788bc804f01bc0078071004d01be13f80da804f0304037803318c22ffc56e8027191a135434a83412402133c89987eb0fc2040c408802b213248043e1834f028e066c105809703921cec28f822680df03045ff84d5170606d459640278182135434a827f0dba1324007930917060b5c89987eb004e1adc1a981030f2e40643b9837f00de07240a38323262a064a038c07100e703041a040718182318c994800f06924c440a3836f09aa009c80c806f21323232037c99f1ac1019e2a481fa809b044c385402f8a8e05740b082b6804b297c01280e880571af45348250804b00bc0128aaf0dba09fc007804d17f6316c35891a9141a40649298549019500960f385450dba00bc01280f50c8a501c0154025804a2fea017c0e90dba00bc0f387250006142c63a402f81d209fc00786dd005e2abc0268bfb00160042021c3530a563582017c043005e2aba021c06717f6010c087800f0dbe0132033c0c7135a0d2c4298a5e809b2f1c22a8c74805f06541bc802e804b0094017cc17001b030c83d800c804b31d436e91a902de0de401783531ac21524015802514be079c392804b8a16000a015c55d021e003c36e809316622b04015402f978e1b7460b854502de00bc2c58093055a316a017cc170d660b5c5bf402b98ea46a458840278d2a20b2012cb7f0c9e1acc62d808b0f3e305c1ab835506a646a44d386d50c8e0dfc399857509a2131c0c5401d828e097c3a5401b8216349a00cc6430a86019a000c0192592000401383a50852165a000d06d25920064487831b0096224c00080ef0bd2009417f801b005e16ac2e8807900f60f92000c0010d524b24836804b05be006418d88a3121e007401592c900ba224c9bb85d700990156167884e809741b418092c900320c6c181801d0d52000445182df0b4d00ae836831b0071006683692c90dc2006401580550ffd00ae00c802b00021aa416f906d2166243c00e92c904fe003c3708613272a095c17082eb05fa0bfc17d82e9237e09dc009815f0a9e3a7c08f84550541006601580010d520b7c859890f0032007496486e10236012c0018613272a136c02680d100b901561f185d502b602c2026c6cf048e499a025d06d259220ec04c830105fa04044a64047893a000a015d0b30071007e34a92108033006485982a92591006683692c90d52000413f86e1003206e409d90f3010641946ed81ed0c264e5403d833d0a8a09d4009856b00021aa416f801d00aa007c77f82db08ce472200fc00116c2194435489ef259217b413f800f0d62087a00cd06d259209fc015843901063f4438780031142006400d801f008e012c0c9800104fe1b84037823703c2138403885f50dd20132038c6c923c501be2b487d901f1013600086a90006131400e92c90bda09fc00786b10dc208dc27080d90bea185ca118353009a299453c829914e501363cd8055010e0f04548404b84fe0454a3e841b0f7e05a2023c16f0d7604540b4402b8dc221bca2886cb0a8a15e4015827f005e512c0258001008e013408b8005119201c2026c6e110de514436585450af200ac13f802f2896012c2a98001008e41b4487813900e202a407f80e68097006c000804b0dd24d8485980808097000402386a9259201bc00e85ed0096000c309804c80571aa400089470af2154c2a494510a8a1b84437804720da) (ReplayFast.packedGroup 6 0x86c3b78289100620cc3f080050b26007423484cf0c42010432381510139007609080cd0152026410d801d07720334054809904361a54253881b0d6e0504a34807901361dbc3cf81030bda03bc015828906fe16ec04b81c90d92067203cc0cd0d2a206c37b941b0cbd00760908005019a1a54419881b1f421f0c37b888f24bd000e0138005000602bc09680cd0d2a1abc04e8449141a206c3fe86f7120206fc36e80cd01320a6401280ab0c8220c4264821501362b2c0534003802e000c05e80050d5e009c00e809d00f203040b4888480f30d1c987825f0be2051c00180bd0d2a009c357809d0d6e1dfc41987d502ce406c0ad86791dc626142358ec91109007605e869500060014357802700f2007422480ed02cd007601383470be20074987416b8c9206fa03cc00300f1054636e81510da5058601480b682bb040c0f9802f025a44cc31b86350c66055c0b5822882b701bc043892100bd054e3158004828b30740df40ed81da042c0f8413b8c92001204fc09f05be32c42534111a836027423286470dba1a541908005089246e409f8ad9031a0d4c16f82951e4a0984058406b83e601ac0df811104e101ae1908f75000a04dc0354127818a07ca092c0d1010606842a4817281ef026c08580a681771c04029404d8a8e009c015c1790d623dd435b879f10361bdc35e804d0056021c534837a805705e4358802b1eea20b480c80bb01ed046689980570206126c82c404d8a8a05e43588f75105a406405d802b009a03de3028004809b133c02f402b8a8a05e43588f750d6e1dfc40d86f70d8e01342a386bd01d202bc073893b042a09440158353024e1b54323808f1a92007c01285f9019320c40df40bb8a8a05e42a380bb0a96038a05dc6350d7a152436b83531eea15140bc86b11f6a15c2010c64710fa06fc0108004817303ac04780e9107a02ba055c195006a198a027c04f0a8a07a4473407f80064022039c09d06de35844b78004809b0d24062802f830e000e1a4802f0426097c9888161028e0014001802500e6191c8a385490c5a0132017c21304de09b412f836f0c8602ac017404d81762c0c076402fa996000c0128005005e1c5436c402f812602e4436800902ba1294026802e80e7000c0128267000900ce14c80c280070d2405e8073024a000c01982e90426451c1b9825f00fe21f40df407f8c8e1a5434d8004806719040648395264e0b72001c3490c82000c1dc8549018a02f434a8005006608a43578449238a202c02f4003806606341a48641018a02f4002807301ee04ec2248641097a12cc08c81bf105e491403f81271b023de40018f7c81ef0d2432080c501ed04ee1a48641018a07142ed412582c217c208cc6490d5e201401040f7806608a2059c509018500de3578004803302cc00c8037045e18e486581c3118102ce0128119164e03dc09281bf009208340594125837e160c024808f013a01c4276823a81ef506c0248025037e04645938037234e18540a987ef102208bc092847b0cc218e40d4911301ed049630a8b27006e0f3a07bc6a9037e2c9c07b8125006e43d40ad4125a18247dc86585df0dc503de86091f72196444407b85df088903de3548b27037e001401b86491e1902ce0068f75007d012600686a9009208f2048c2990049012602486e503d61c943548091001a01bc081831703ca48ec0a2915f22ca36ca048c00d0d5208f437281eb03ca003402486a90dca08f40f58725012203dc18b81eb001a040c91d80b322be344207bc00d00921aa40a186e5047a07ac39280910276020c0f8809b04360a42048c6930d52003401f810b0d52003411e80ff0359012600681ab0d52050c0ca8103012203fc18b86a903d61b940a280490c3603dc3658237024a160207bc16d00fe216c36392e4812300340d581eb020606bc91d81451142344404880f722be06f41a2947d02d906be18b81aa809301240a241438286036a0d5c6a9001a08f20d4c03501d1063625c818c834f032c05f821b00e1068601f808d03e6068416b81f306a635820d0c6b1013900fe041819901d2135401f80bd019a13bc46d403f817a03340418817007e03449018797013a16640bf403f807e02740f9403f833203a405e80cd0106053401f80cb09aa0d2c36f81110892463c3ef8803120206fc1f181e303ae0a7201fc0bd019a1acc40b882d203200fa0ccc0bd019a1acc0418817105a40640cc80b70052032c0a6850723a1066605e80cd102e066404192030f2e05fc2cc80d0833302f406686b30106205c08885430dba027400c80d109de17242a48d61121e22ec1a984d90ac9000e2028002832b182400141918a3a13e20c6c51d08bd003e29c800e831714ec00741898a5e003a0c2c529001d05860b0800e82fb13d400741798a82003a0bbc6110b2d05d636d825682db1b9422c40bd868e05b405e81f282db05b40f94173839e089a0b6c0e9000a09fc007844902da00940d5800502da03a413f800f235246e42a490e682db19041a3895902fe031403c416b806600920b4c6950fd61e5c2cc811282cf039c07181f1076a17c20b1c1910005056e7858ef10b9a3c3203ec07d011502f632180bc82b33ed407340c18182529a012c0c1004900fe060803e82af03045e141538182083a044c0c10111053e060830e828703040b3414181820e4a09ec0c10581))) (q (q (ReplayFast.packedGroup 6 0x15dc0e48549030201a404b844708a21252017c15300320014357802300963dd428486b70efe1cfc2788797005603e4174836f159604141728021008a00bc050929f0612051c12f817b0d6a26140e5864b0c9a03c2017c319018500ae001800b0de60042011c023046a03d40018571004f1b742a181d512aa0b32011c15300320344089913301dd00860e6837e803b2d1c06f85ed032a11cc02f4019800601fc0b7802101de114400c834f018a01fc0964019814e3dd40a980a9003a033423287eb05ae1e5c1bf8019034a206c3b7818f1f420a2408682b501ba028c1ae878d0e090086228802100d60d3c09340218042054c49d402182a63dd40118021004e1afc10a82350d663dd4015822505ae00941a986d50c8e2d1c2f6831125d2048c176894c80573dd40a986b30fd61e5c01386bf00460854017808b06f606541a987d700c1009e0a98f750d661fac3cb8023042a0134062802700561464017c01110620f5404581bf0082053c030402ba266040c1bf81c9032e051c08e8004804f3dd40a980230043008405840238d66008a00ec6b1013a04b2005c6dd0015006610d8098801f41e407b82f88013030405640078006150c36e806503fe18fc00c4003803a009c0019133000e157401380030d66003c11484cf1eea1fac3f3802f0a92159c015806f105a1e0440d86f700121b7c0b88a69286900be90d800880571424003400f800e15740cf812b0011003606981b501b50026003855d0452002400384cf0006007417180270aba1acc7ba882d2032406c081802f001a4264a1b86a5028e22140e4802a801b000c3598f75004e001c3779013003a41e410a8009099e003440d88030f82003a017c0030d663dd401380070dde404c00e9079042a0024267800d1036200c3e08087001f001422b844907720f0c48081450049002600380090a12021a004c003004e1acc0038f750d6e1e7c004800f0b3201ba007c009000e007400186b31eea009c2ae86ef202640944424009800e133c00e8003004e1acc2ae8f75105a1e0440d86f70f82003c2a48227039200bc0ae8057023211d40a38097286a0024534402f80063dd400386b30aba003c2a482270392009c267801d105a1e0440d86f70f8205740158147286a4f1c53480090cbe025c002861f0e7500ae013802b00061acc7ba881b0dee082c0cb80bf0d7e0862007c0270056001c2678003003a0b8c3598f750d6e1e7c40d86f70f82406c081802f028e003c223873b012e064c0cd81c90d7e29a41be402f80061acc7ba8027003a20b43c0881b0dee50d41a98e590db100764ac8006801b4d0c003c007001a001400e80252352000c017809d08921acc506897f2032191c0a8402f800603a4067808e803b1b7400180270992007407480ed2265007636e84c9013a000c0028027003a06fc7ba803f0b261904359881b10921f042e08831077200d422b401d813a112400186b3004e192448088031cf2206c041866708f100360018007004e05fc49d8215001a17b400e80250c824ba409880c2803b05fc00186b3006500360bf8027000624ec3598007000a00cc10a8e790dee038c35980250c82030c055801f106205aa003c0030642001c09e8003000a009c006802f01d639e489987c102060274224869509de4ebc099885703ce051c0c98097003900be006809d0dba001400182610d2a1acc0138e7911a24f1c3c886b70ede200c3cb83530efe1f5c7d2862501c2039c2258355050a0dfc111874c801b034404e800501d211240018321026e023436e86b31eea201c87582d6800f0014001800702fe028441e80c2800f000c0028027013a001c130802f01d20034041814d160500be001826100920274190907d11be1dec1a98803027e191c7d280b8800f012404e8003004e023407580fd022241f4224877b0eea001c401901901a618841a6854503d219dc2938147009d00860da807a803b01a403386688007000c00e802101d603a404780510d6219d404e931b005e038c3bb81f10f2e166406380e680a300840758073018e039c1a4808f01d2009c0284073804203a434a80eb011e04e401381f1018e0044073815901223e8406f8353037e097c07182e91ac23d8c44e92ce8043031c01040418bf205140ca402180423dd4017809d09de01ca010c2df06de0104010808d01a2020408780830112085c01b807902fe21cc0924079806e009c04e813f1ac213bc323854900f21994676800480f33ed4454873303063ebc26884c70e850086020836f004e1a54010821b00f6036c01b80df1152030c12f809d1ac24b3c2778549028e060a010c027016200dc069869529a20dbc40d86b710061e7c2cc80a1013a243c010813e80830b7c013807919be336c042818f02660b7c66f8cdb010a206c37b876f06de0ba40088fa1094e0a2412f80db012e0cec02080ab0d920322042c08d094e020a03cc36f00220b7c04280b5037e01e40468083011232b404f40798d2a01e4045809f01b501e601385f9008202c40698079013a04fc3588647003d01e60508115083901062fc8695013e02443588675013a0bcc03c80d8803b000c01380af019a02a404c821b003a06fc2fc8041012317e434a813b168d01063588675013a0bcc0208079826a1dea00ec099019a048404880cd0152026434a81210d6e1dfc98d86791036) (ReplayFast.packedGroup 5 0x161c001405fa6fe000a02bc177000501460d18002809f05d4001404da72a000a005c00b0afd012e07d80028093002c2df40458d42000a021c6f5000501060058b6a807f002c4a2403ba6ee000a01bd33f000500d69b080028067002c16e402f9126000a015c6db0005009e00581f4804b002c513402380162702010c60d0005007e00582de803b184c00140198636000a00bc003001e0c6c0af401580160fcc4404013a592000a006c00d138d00460068a80801f41b4001400d801a263c001400d801a000402f800b0d2a021c2cc879709e22922006c15f0016000c04390b30636017c0e7837f0f3e00340aa8bb10d124f2a006c00b19ae3f2467940018002000a005c6a90005002603b93c2800f057c009818e800b058c2db811a8007000c002800900d6033400381f2800700140048003016e3dd42a38198800b0034002801101ee003c00540058012005c002800f02ad001601b800504f6069c00680a70d2a00240a98c66800b00143578015001e004434a800902a6206c3b780190286086c9478f888033063c10d80b2802b09ec00680110d2a054c07b8140801f00240068003046a001c226804b014d003634a81530d660b8c00686b70efe0bd4008800900920302006c0110d2a054c00a85490012000c00681610aba13bc2e48884801b004400680110d2a054c35986b70efe0b8c190800f0c3a069a00ad21b0011004634a800900061b7c4778093004a00142c28011019e01f2008c009000623bc03f86df012602a40028025025e3162005c153226604b2004c0191eea0024065803f00d60334025802b03e5002600c8f7502a6001435780230d6e1dfc27887970006002433c85850b12163c2c88025037e18fc00580110202406c179810d020e085400a92e90e8e17b48c9837f06f6069488e40118cf21abc0a9861c8017000c00280090b0a009431f8589037e16442c7867900323dd40a986af00461adc3bf84f10f2e00ec0378027020a008417981090296085497485ed003e464c7da837f03960592004c01902a60014357800900de009c005816900bd002e00c800900de3dd40a980050d5e1adc3c5809d09de002c05380430849002e7ba80190dba01bc0118003000a1abc1b7800b0fae01c405f801d0021009e00c806f1eea054c00286af004613c43cb8003031e44cc05381a70b32002c02f400989d60064004810b1eea054c00286af105a009c04d80d5037e042c07f82711109009e08582350032221407f8027000500260a98019001244cc04d88850056012a004cf7502a60014357801910661f5427e83b90d6e1dfc39f80030a12012c0178009013a1b742a184dd0e4a)) (q (ReplayFast.packedGroup 4 0x4628489ca8017003c00c801300160074030400b801e00bc0248013000e006400080210bda005c00580110072153c1ef8795007e010c39a821524da063a008c00f0032442487f82a48017003c00c80110002009c001801f0015002600780070032153c3598793040d001e007802100260064174836f009600ec01783150d0a02946b780748007003c00c8009006a04a4015804d22da449c010859d01e6012c8ab8409000e0a940018032800f003c00c8021001200d4015804d224e45b42ce804b02062df41ef80068013003c00c916d0002004c0048231007a046c0208046807b004c0158057060d008e1bd80228043003c1808013005e175c0158054802b003c02c802b00b6005411980210b660f4402980bb05f60522005c00b13e2386a018c00f0032057c40e854e802b003c18080e5005d00460af827b002200e408b801f197e0c62008c031129e004402f90870d5e18c40af883d0a9e0ba4000881b0fd600f43f987970d7e0dfc028926d002a153202fc35b129e09ec008867d0bf2017c35790868087045c01c815f0a9e01b49368735210d00b60148493005a00dc02140498092070a01fc0d714b900c601f815e80430084958402d806200b40c881850312124a008c6930d2a0042032c00f00320186000848680130e2c2d580088007) (q (ReplayFast.packedGroup 3 0x13c0af80070a9e0c0c1a98001004e000c008801b0216051c6fd85031a550016007800b05f6013c00c815f000e153c171869506a6004c00b821505e61dd43bb87810f2e008c21280150052002400f801d00090056007800b06a600640af80070a9e0b8c00b821505e61dd43c087770f2e008c2128031028e0bec027837506ee00040068021031605f400a8719023600d400f920909ad008604a800b006e301200fc00f0032057c34a80130002002400e84e6802b004c01581b3086601642db90c5002a08cc1f280630c8600b200bc00f00160bec027801900720c0c010805d00160dd4019400b805600bc00582cb109d) (ReplayFast.packedGroup 2 0x802b009a0192000c00f000200640af80070a9e0b8c35986950072000c0158005008a019401a811f001241e425781fd004a15d452b4005801e00640098001000a00742434005801e001c00c854f02be2adc2564003801e0064006800f000a0064884800b05f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30517 : (runProg 6 (evenMask 217) (s30517,get4 s30517 0) p30517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h43 h44 h46 h56 h64 h72 h84 h90 h91 h106 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30517 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4788 u12 12) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1820 44),Z5587,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2679 56),Z7046,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4060 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4942 u90 90) u106 106),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1961,Z5826,Z1961,Z1961⟩,⟨(R u121 Z2952 121),Z7260,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,(R Z4295 u90 90),Z436,Z436⟩,⟨(R u91 Z1372 91),(R (R Z5138 u84 84) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 (R u43 Z2196 43) 44),(R Z6514 u24 24),(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨Z3357,(R Z7520 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4624,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1637,Z5305,Z1637,Z1637⟩,⟨(R Z2506 u108 108),Z6869,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3589,Z7824,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R Z4826 u12 12),Z879,Z879⟩,⟨(R u44 Z1836 44),Z5656,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2740,Z7075,Z2740,Z2740⟩⟩,⟨⟨Z268,(R (R Z4127 u84 84) u90 90),Z268,Z268⟩,⟨Z1119,(R Z5008 u117 117),Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z6022,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z7313,Z3071,Z3071⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4407 u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1447,(R Z5172 u84 84),Z1447,Z1447⟩,⟨(R Z2316 u46 46),Z6715,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3424,(R Z7635 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4675,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5357 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6899,Z2576,Z2576⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3976 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u27 27),(R (R Z4860 u12 12) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1868 u108 108),Z5693,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2816 126),Z7156,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4175 u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5066 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6178,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),Z7378,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4473 u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1498 u125 125),(R Z5206 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2384 126),Z6756,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z7704 u24 24),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4738 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z5398 u90 90),Z1726,Z1726⟩,⟨Z2611,Z6934,Z2611,Z2611⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4010 u12 12) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z4896 u12 12),Z1032,Z1032⟩,⟨(R Z1922 u117 117),(R Z5748 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z7227 u24 24),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4247,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5107 u84 84),Z1235,Z1235⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z6362 u28 28),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u126 Z3302 126),Z7454,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,Z4546,Z635,Z635⟩,⟨(R u127 Z1583 127),Z5262,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u44 Z2461 44),(R (R Z6829 u24 24) u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3519,(R Z7749 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z791,(R (R (R Z4758 u12 12) u84 84) u106 106),Z791,Z791⟩,⟨Z1761,(R Z5538 u117 117),Z1761,Z1761⟩,⟨Z2658,Z6979,Z2658,Z2658⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z4793 u12 12) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z5606,Z1824,Z1824⟩,⟨(R u56 Z2685 56),Z7054,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4083 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4950 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z1966,Z5841,Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z7276,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z457,(R Z4306 u90 90),Z457,Z457⟩,⟨(R u91 Z1381 91),(R Z5146 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R u43 Z2243 43) 44),(R Z6527 u24 24),(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨Z3375,Z7547,Z3375,Z3375⟩⟩,⟨⟨Z686,Z4642,Z686,Z686⟩,⟨Z1644,(R Z5333 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2518 57),Z6886,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z4836 u12 12),Z897,Z897⟩,⟨Z1847,(R Z5664 u106 106),Z1847,Z1847⟩,⟨Z2772,Z7095,Z2772,Z2772⟩⟩,⟨⟨Z291,(R Z4147 u84 84),Z291,Z291⟩,⟨Z1125,(R Z5019 u106 106),Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z6046,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7324,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z573,Z4416,Z573,Z573⟩,⟨(R Z1470 u30 30),(R Z5181 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2322,Z6723,Z2322,Z2322⟩,⟨Z3430,(R Z7641 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4686,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,Z6912,Z2586,Z2586⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4864 u12 12) u106 106) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1879,Z5700,Z1879,Z1879⟩,⟨(R u56 Z2826 56),Z7173,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4184 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2036 56),Z6222,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3208 126),Z7404,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z602,Z4494,Z602,Z602⟩,⟨(R u126 Z1536 126),Z5233,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6764,Z2401,Z2401⟩,⟨Z3489,(R Z7711 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z758,(R Z4743 u12 12),Z758,Z758⟩,⟨Z1735,(R Z5410 u90 90),Z1735,Z1735⟩,⟨Z2620,(R Z6948 u24 24),Z2620,Z2620⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z4909 u84 84),Z1046,Z1046⟩,⟨Z1928,(R Z5766 u106 106),Z1928,Z1928⟩,⟨(R u57 Z2937 57),(R (R Z7238 u24 24) u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4263 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5119 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,(R Z6407 u24 24),Z2083,Z2083⟩,⟨Z3319,Z7489,Z3319,Z3319⟩⟩,⟨⟨Z647,(R Z4561 u106 106),Z647,Z647⟩,⟨(R u127 Z1589 127),(R Z5271 u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2482,(R Z6837 u24 24),Z2482,Z2482⟩,⟨Z3527,(R Z7761 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z800,(R (R (R Z4764 u12 12) u84 84) u117 117),Z800,Z800⟩,⟨Z1765,(R (R Z5547 u106 106) u117 117),Z1765,Z1765⟩,⟨(R Z2664 u123 123),(R Z6994 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4814 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z5615 u106 106),Z1828,Z1828⟩,⟨Z2700,Z7060,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4103,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z4985,Z1107,Z1107⟩,⟨Z1973,(R Z5858 u117 117),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7293,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z467,Z4374,Z467,Z467⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5152 u84 84) u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u44 (R u43 Z2248 43) 44),Z6578,(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z692,Z4651,Z692,Z692⟩,⟨Z1652,(R Z5344 u90 90),Z1652,Z1652⟩,⟨(R u57 Z2525 57),(R Z6890 u24 24),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z4843 u12 12),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1854,(R Z5670 u106 106),Z1854,Z1854⟩,⟨(R u62 Z2781 62),(R Z7107 u24 24),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4162 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1129,Z5049,Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z6059 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7331,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z578,Z4443,Z578,Z578⟩,⟨Z1476,(R Z5195 u90 90),Z1476,Z1476⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,⟨Z3446,Z7673,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2593,Z6920,Z2593,Z2593⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3988 u12 12) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R Z4878 u12 12),Z974,Z974⟩,⟨Z1897,(R (R Z5713 u106 106) u117 117),Z1897,Z1897⟩,⟨(R Z2851 u63 63),Z7182,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4223,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2046 56),Z6271,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u127 Z3257 127),Z7417,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z4515 u106 106),Z618,Z618⟩,⟨(R Z1547 u90 90),Z5245,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2431,(R Z6795 u24 24),Z2431,Z2431⟩,⟨Z3501,(R Z7716 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4747 u12 12) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1741,(R Z5522 u106 106),Z1741,Z1741⟩,⟨Z2640,(R Z6960 u24 24),Z2640,Z2640⟩,Z3710⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4041 u12 12),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1070,(R Z4919 u84 84),Z1070,Z1070⟩,⟨(R Z1948 u46 46),(R Z5772 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2942 57),(R Z7243 u24 24),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4275 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5127 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),(R (R Z6494 u24 24) u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z7499,Z3326,Z3326⟩⟩,⟨⟨Z653,(R Z4567 u106 106),Z653,Z653⟩,⟨(R u127 Z1594 127),Z5286,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2490,Z6849,Z2490,Z2490⟩,⟨Z3533,Z7782,Z3533,Z3533⟩⟩,⟨⟨(R Z808 u72 72),(R (R Z4774 u12 12) u106 106),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1794,Z5564,Z1794,Z1794⟩,⟨Z2668,Z7016,Z2668,Z2668⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z866,(R Z4820 u12 12),Z866,Z866⟩,⟨(R u44 Z1832 44),Z5645,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7070,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z262,Z4115,Z262,Z262⟩,⟨Z1113,Z4996,Z1113,Z1113⟩,⟨Z1977,(R Z5986 u24 24),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7299,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4396,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1427 91),(R Z5166 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2256 44),Z6642,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3390,(R Z7591 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z702,Z4665,Z702,Z702⟩,⟨Z1656,(R Z5352 u90 90),Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z4849 u12 12) u106 106),Z917,Z917⟩,⟨Z1863,Z5685,Z1863,Z1863⟩,⟨(R u62 Z2789 62),(R Z7135 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4170 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5061 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6111,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),(R Z7346 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z586,(R Z4455 u117 117),Z586,Z586⟩,⟨Z1490,(R Z5200 u90 90),Z1490,Z1490⟩,⟨(R Z2345 u125 125),Z6741,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,(R (R Z7695 u24 24) u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z739 71),(R Z4716 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5392 u90 90),Z1712,Z1712⟩,⟨Z2605,Z6926,Z2605,Z2605⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3999 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4884 u12 12),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1908,(R Z5739 u117 117),Z1908,Z1908⟩,⟨(R u56 Z2884 56),Z7195,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4236,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5083 u84 84) u90 90),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2058,Z6322,Z2058,Z2058⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7442 u24 24),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z628,Z4536,Z628,Z628⟩,⟨(R Z1574 u27 27),Z5252,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u127 Z2443 127),Z6811,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3509,(R Z7725 u24 24),Z3509,Z3509⟩⟩,⟨⟨Z785,(R (R Z4754 u12 12) u84 84),Z785,Z785⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨Z2649,Z6965,Z2649,Z2649⟩,Z3719⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4055,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1075 u117 117),Z4931,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1952,(R Z5781 u106 106),Z1952,Z1952⟩,⟨(R u57 Z2946 57),(R Z7250 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4288 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5132 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6503 u24 24),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3351,(R Z7514 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R Z674 u46 46),(R Z4581 u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R Z2502 u108 108),Z6864,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3566,Z7803,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z4782 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R Z5573 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2673 56),Z7026,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4789 u12 12) u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5588 u106 106),Z1821,Z1821⟩,⟨Z2681,Z7047,Z2681,Z2681⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4067,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1099 u24 24),(R Z4944 u90 90),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z1962,Z5830,Z1962,Z1962⟩,⟨(R u121 Z2953 121),Z7265,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R (R Z4299 u90 90) u117 117),Z440,Z440⟩,⟨(R u91 Z1373 91),(R Z5141 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 (R u43 Z2198 43) 44),(R Z6515 u24 24),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3359,(R Z7529 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z680,Z4627,Z680,Z680⟩,⟨Z1638,(R Z5308 u117 117),Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z6876,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7825,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,(R (R Z4828 u12 12) u106 106),Z881,Z881⟩,⟨Z1837,Z5657,Z1837,Z1837⟩,⟨Z2741,Z7076,Z2741,Z2741⟩⟩,⟨⟨Z269,(R Z4138 u84 84),Z269,Z269⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z6030,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7320,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4408 u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1461,(R (R Z5174 u84 84) u117 117),Z1461,Z1461⟩,⟨(R Z2318 u46 46),Z6716,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,(R Z7636 u24 24),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4678 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5361 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z6900,Z2581,Z2581⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3978 u12 12) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u27 27),(R (R Z4861 u12 12) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1869 u108 108),(R Z5694 u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2818 126),Z7157,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4176 u84 84) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5067 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,(R Z6190 u24 24),Z2024,Z2024⟩,⟨(R u126 Z3205 126),Z7381,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4475 u106 106),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1499 u125 125),Z5227,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6757,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z7705 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4739 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R (R Z5399 u90 90) u117 117),Z1729,Z1729⟩,⟨Z2612,(R Z6936 u28 28),Z2612,Z2612⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4011 u12 12) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R (R Z4899 u12 12) u117 117),Z1038,Z1038⟩,⟨(R Z1923 u117 117),(R Z5761 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z7231,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4248,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5108 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6374,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 Z3303 126),Z7461,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z641,Z4547,Z641,Z641⟩,⟨(R u91 Z1585 91),(R Z5264 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2463,(R Z6831 u24 24),Z2463,Z2463⟩,⟨Z3521,(R Z7751 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z794,(R (R Z4760 u12 12) u84 84),Z794,Z794⟩,⟨(R Z1762 u106 106),Z5540,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2660 u123 123),(R (R Z6982 u24 24) u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4794 u12 12) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z5609 u106 106),Z1825,Z1825⟩,⟨Z2690,Z7055,Z2690,Z2690⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z4975 u117 117),Z1103,Z1103⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7278,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z459,(R Z4307 u90 90),Z459,Z459⟩,⟨(R u91 Z1384 91),(R (R Z5149 u84 84) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R u43 Z2244 43) 44),(R Z6530 u24 24),(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨Z3378,Z7550,Z3378,Z3378⟩⟩,⟨⟨Z687,Z4643,Z687,Z687⟩,⟨Z1646,(R (R Z5336 u90 90) u117 117),Z1646,Z1646⟩,⟨(R u57 Z2521 57),Z6887,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R Z4839 u12 12) u106 106),Z909,Z909⟩,⟨Z1848,(R Z5665 u106 106),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7096 u24 24),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z293,(R (R Z4150 u84 84) u106 106),Z293,Z293⟩,⟨Z1126,Z5034,Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z6049,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7325,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z574,Z4422,Z574,Z574⟩,⟨(R Z1471 u30 30),(R Z5185 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2323,Z6724,Z2323,Z2323⟩,⟨Z3441,(R Z7650 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),Z4687,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5371 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,Z6915,Z2589,Z2589⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3983 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z961 91),(R (R Z4866 u12 12) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1885,(R Z5703 u117 117),Z1885,Z1885⟩,⟨(R u56 Z2828 56),(R Z7177 u24 24),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4191 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6226,Z2041,Z2041⟩,⟨(R u126 Z3209 126),Z7411,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z605,(R Z4498 u117 117),Z605,Z605⟩,⟨(R u126 Z1541 126),Z5235,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2402 43),Z6772,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3495,(R Z7712 u24 24),Z3495,Z3495⟩⟩,⟨⟨Z761,(R Z4744 u12 12),Z761,Z761⟩,⟨Z1736,(R (R Z5413 u90 90) u117 117),Z1736,Z1736⟩,⟨Z2623,Z6951,Z2623,Z2623⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4024 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z4910 u84 84),Z1049,Z1049⟩,⟨Z1931,(R Z5768 u106 106),Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R Z7239 u24 24),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4266 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5121 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6450 u24 24),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3321,(R Z7490 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z649,(R Z4562 u106 106),Z649,Z649⟩,⟨(R u91 Z1590 91),(R (R Z5273 u106 106) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2484,(R Z6840 u28 28),Z2484,Z2484⟩,⟨Z3528,(R Z7766 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z803,(R (R Z4766 u12 12) u84 84),Z803,Z803⟩,⟨(R u43 Z1773 43),(R Z5549 u106 106),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2665 u123 123),(R Z6999 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z4816 u12 12) u106 106),Z859,Z859⟩,⟨(R u44 Z1829 44),Z5630,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2706,Z7061,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z4989,Z1108,Z1108⟩,⟨Z1974,(R Z5864 u117 117),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7295,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z477,Z4379,Z477,Z477⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z5153 u84 84) u106 106) u117 117),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u44 (R u43 Z2250 43) 44),Z6602,(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨Z3385,(R Z7581 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z699,Z4655,Z699,Z699⟩,⟨Z1653,(R Z5345 u90 90),Z1653,Z1653⟩,⟨(R u121 Z2535 121),(R Z6891 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4844 u12 12),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1856,Z5680,Z1856,Z1856⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7121 u24 24),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4163 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u7 Z1141 7),(R Z5052 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6074,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7332 u24 24),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z580,Z4446,Z580,Z580⟩,⟨Z1481,(R Z5196 u90 90),Z1481,Z1481⟩,⟨Z2336,Z6735,Z2336,Z2336⟩,⟨Z3447,(R (R Z7689 u24 24) u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z4704,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z6922 u28 28),Z2596,Z2596⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R (R Z4879 u12 12) u117 117),Z980,Z980⟩,⟨Z1898,(R Z5715 u106 106),Z1898,Z1898⟩,⟨(R u127 Z2868 127),Z7183,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4227,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R (R Z5080 u84 84) u90 90),Z1177,Z1177⟩,⟨(R u56 Z2047 56),Z6294,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7427,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z620,Z4523,Z620,Z620⟩,⟨Z1553,(R Z5248 u106 106),Z1553,Z1553⟩,⟨(R u127 Z2435 127),Z6799,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3503,(R Z7717 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R Z780 u12 12),(R Z4749 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,Z5524,Z1744,Z1744⟩,⟨Z2642,(R Z6961 u28 28),Z2642,Z2642⟩,Z3712⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4042 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1072 u117 117),(R Z4921 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1949 u46 46),(R (R Z5775 u106 106) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2943 57),(R Z7245 u24 24),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4276 u90 90) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5128 u84 84) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2102 57),(R (R Z6495 u24 24) u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3328,(R Z7501 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z654,(R Z4570 u106 106),Z654,Z654⟩,⟨(R u127 Z1595 127),Z5287,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2495,Z6856,Z2495,Z2495⟩,⟨Z3534,Z7798,Z3534,Z3534⟩⟩,⟨⟨(R Z809 u72 72),(R Z4776 u12 12),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨(R Z1813 u107 107),Z5566,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2670,Z7017,Z2670,Z2670⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z4821 u12 12),Z875,Z875⟩,⟨(R u44 Z1833 44),(R Z5648 u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7071 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z264,Z4116,Z264,Z264⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5994,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7300,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4399,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1430 91),(R Z5167 u84 84),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2259 44),Z6646,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3413,Z7613,Z3413,Z3413⟩⟩,⟨⟨Z703,Z4666,Z703,Z703⟩,⟨Z1657,(R (R Z5353 u90 90) u106 106),Z1657,Z1657⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,(R Z4851 u12 12),Z924,Z924⟩,⟨(R Z1865 u108 108),Z5687,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2790 62),Z7145,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4171 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5062 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6114,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),Z7364,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z589,Z4462,Z589,Z589⟩,⟨(R Z1495 u125 125),(R Z5201 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),Z6743,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3455,(R Z7698 u24 24),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4733 u12 12) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1713,(R (R Z5393 u90 90) u117 117),Z1713,Z1713⟩,⟨Z2607,Z6927,Z2607,Z2607⟩,Z3665⟩⟩,⟨⟨⟨Z87,(R Z4000 u12 12),Z87,Z87⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4887 u12 12),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨(R (R u56 Z2899 56) u64 64),Z7197,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4239 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R Z5086 u84 84) u90 90),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2061,(R Z6357 u24 24),Z2061,Z2061⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7443 u24 24),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z629,(R Z4539 u117 117),Z629,Z629⟩,⟨(R (R Z1578 u27 27) u63 63),Z5256,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2449 u107 107),Z6817,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3512,(R Z7739 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z787,(R (R Z4755 u12 12) u84 84),Z787,Z787⟩,⟨Z1757,(R Z5528 u117 117),Z1757,Z1757⟩,⟨Z2651,(R Z6971 u24 24),Z2651,Z2651⟩,Z3733⟩⟩,⟨⟨⟨Z182,Z4056,Z182,Z182⟩,⟨Z1076,Z4935,Z1076,Z1076⟩,⟨Z1953,(R (R Z5784 u106 106) u117 117),Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R Z7255 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4290 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1368 91),(R Z5133 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u44 Z2151 44),(R Z6506 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3352,(R Z7515 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4582 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5296,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),Z6866,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3568,Z7810,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4785 u12 12) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),Z5575,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2675,Z7037,Z2675,Z2675⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z4791 u12 12) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨(R u56 Z2683 56),Z7048,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z194,Z4068,Z194,Z194⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4946 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1963,(R Z5833 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7273,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z446,(R (R Z4300 u90 90) u117 117),Z446,Z446⟩,⟨(R u91 Z1375 91),(R Z5142 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u43 Z2207 43),(R Z6522 u24 24),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3372,Z7539,Z3372,Z3372⟩⟩,⟨⟨Z681,Z4631,Z681,Z681⟩,⟨Z1640,(R Z5328 u90 90),Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z7830,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z4830 u12 12),Z882,Z882⟩,⟨(R u44 Z1838 44),(R Z5659 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2743,(R Z7084 u24 24),Z2743,Z2743⟩⟩,⟨⟨Z270,(R Z4142 u84 84),Z270,Z270⟩,⟨Z1123,(R Z5013 u106 106),Z1123,Z1123⟩,⟨(R u7 Z1992 7),Z6031,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3115,(R Z7321 u24 24),Z3115,Z3115⟩⟩,⟨⟨(R u91 Z531 91),Z4414,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1464,(R Z5176 u84 84),Z1464,Z1464⟩,⟨(R Z2319 u46 46),Z6718,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3427,(R Z7637 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R Z4679 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z5363 u90 90) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6905,Z2582,Z2582⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3979 u12 12) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z943 u27 27),(R (R Z4862 u12 12) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1870 u108 108),Z5696,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7158,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4182 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7383,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4490,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1530 126),Z5229,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6759,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R Z7707 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4740 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1731,(R Z5401 u90 90),Z1731,Z1731⟩,⟨Z2613,Z6938,Z2613,Z2613⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4012 u12 12) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z4904 u84 84),Z1041,Z1041⟩,⟨Z1924,(R Z5762 u106 106),Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z7232,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4259 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),(R (R Z5111 u84 84) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6394,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 Z3306 126),Z7469,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z644,Z4548,Z644,Z644⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5266,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u44 Z2472 44),(R Z6832 u24 24),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3522,(R Z7752 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z796,(R (R Z4761 u12 12) u84 84),Z796,Z796⟩,⟨(R Z1763 u106 106),(R Z5544 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2661 u123 123),(R Z6985 u24 24),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4795 u12 12) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1826 44),(R Z5610 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2694,Z7056,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4095,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z4977,Z1105,Z1105⟩,⟨Z1971,(R Z5848 u117 117),Z1971,Z1971⟩,⟨Z2965,Z7281,Z2965,Z2965⟩⟩,⟨⟨Z460,(R Z4308 u90 90),Z460,Z460⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5150 u84 84) u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u44 (R u43 Z2245 43) 44),(R Z6562 u28 28),(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨Z3380,Z7566,Z3380,Z3380⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨Z1649,(R Z5338 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z6888,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4841 u12 12),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,(R Z5666 u106 106),Z1850,Z1850⟩,⟨(R u62 Z2777 62),Z7100,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4152 u84 84) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1127,Z5040,Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R Z6057 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3123 u108 108),Z7326,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z575,(R Z4430 u106 106),Z575,Z575⟩,⟨(R Z1472 u30 30),(R (R Z5188 u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2325,Z6731,Z2325,Z2325⟩,⟨Z3443,Z7668,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),Z4688,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R Z5374 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,Z6918,Z2590,Z2590⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3984 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z4876 u12 12),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R Z5710 u106 106),Z1893,Z1893⟩,⟨(R u56 Z2829 56),Z7179,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4206,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),Z6247,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7412 u24 24),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z609,Z4506,Z609,Z609⟩,⟨(R u126 Z1542 126),Z5239,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,(R Z6782 u24 24),Z2429,Z2429⟩,⟨Z3498,(R Z7713 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z772,(R Z4745 u12 12),Z772,Z772⟩,⟨Z1738,Z5513,Z1738,Z1738⟩,⟨Z2632,Z6953,Z2632,Z2632⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4026 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R Z4915 u84 84),Z1051,Z1051⟩,⟨Z1937,(R Z5769 u106 106),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7240 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4271 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5123 u84 84) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2089 57),Z6469,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z7494,Z3322,Z3322⟩⟩,⟨⟨Z651,(R Z4564 u106 106),Z651,Z651⟩,⟨(R u91 Z1591 91),(R Z5275 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2488,(R Z6841 u28 28),Z2488,Z2488⟩,⟨Z3530,(R Z7768 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z805 u72 72),(R (R Z4768 u12 12) u90 90),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1788,Z5560,Z1788,Z1788⟩,⟨Z2666,Z7007,Z2666,Z2666⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z4818 u12 12),Z864,Z864⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨(R (R Z2714 u84 84) u120 120),Z7068,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4113,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,Z4994,Z1110,Z1110⟩,⟨Z1975,Z5899,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4383 u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5155 u84 84) u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u44 Z2253 44),Z6622,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3386,(R Z7586 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z700,Z4656,Z700,Z700⟩,⟨Z1654,(R Z5346 u90 90),Z1654,Z1654⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R Z915 u90 90),(R (R Z4845 u12 12) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1857,Z5681,Z1857,Z1857⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7123 u24 24),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z298,(R Z4166 u84 84),Z298,Z298⟩,⟨(R u7 Z1143 7),(R Z5059 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6095,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z3181 62),Z7336,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z583,Z4450,Z583,Z583⟩,⟨Z1485,(R Z5197 u90 90),Z1485,Z1485⟩,⟨(R Z2342 u125 125),(R Z6737 u24 24),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3449,(R (R Z7690 u24 24) u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),(R Z4714 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R Z5380 u90 90) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2599,Z6924,Z2599,Z2599⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3995 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R Z4881 u12 12),Z986,Z986⟩,⟨Z1899,Z5730,Z1899,Z1899⟩,⟨(R u127 Z2869 127),(R Z7191 u24 24),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4231,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R (R Z5081 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2052,(R Z6306 u24 24),Z2052,Z2052⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7437 u24 24),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z625,Z4531,Z625,Z625⟩,⟨Z1555,Z5250,Z1555,Z1555⟩,⟨(R u127 Z2437 127),Z6806,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3505,(R Z7718 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4751 u12 12) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1750,Z5525,Z1750,Z1750⟩,⟨Z2645,Z6962,Z2645,Z2645⟩,Z3713⟩⟩,⟨⟨⟨Z164,(R Z4044 u12 12),Z164,Z164⟩,⟨(R Z1073 u117 117),Z4926,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1950 u46 46),(R Z5777 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2944 57),(R Z7246 u24 24),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4283 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5130 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),(R Z6498 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R (R Z7512 u24 24) u28 28),Z3333,Z3333⟩⟩,⟨⟨Z657,(R Z4571 u106 106),Z657,Z657⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5288 u117 117),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2500,Z6858,Z2500,Z2500⟩,⟨Z3563,Z7800,Z3563,Z3563⟩⟩,⟨⟨(R Z810 u72 72),(R Z4777 u12 12),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1814,Z5567,Z1814,Z1814⟩,⟨(R u56 Z2671 56),Z7019,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R (R Z4822 u12 12) u117 117),Z877,Z877⟩,⟨Z1834,(R Z5653 u106 106),Z1834,Z1834⟩,⟨Z2729,(R Z7072 u28 28),Z2729,Z2729⟩⟩,⟨⟨Z265,(R Z4123 u84 84),Z265,Z265⟩,⟨Z1115,(R Z5002 u106 106),Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z5998,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7307,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4403,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1439,(R (R Z5168 u84 84) u117 117),Z1439,Z1439⟩,⟨Z2295,Z6702,Z2295,Z2295⟩,⟨Z3415,(R (R Z7633 u24 24) u28 28),Z3415,Z3415⟩⟩,⟨⟨Z704,Z4667,Z704,Z704⟩,⟨Z1658,(R Z5355 u90 90),Z1658,Z1658⟩,⟨(R Z2556 u117 117),Z6896,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3974 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u27 27),(R Z4853 u12 12),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1866 u108 108),(R Z5689 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2792 62),Z7153,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4172 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R Z5063 u84 84) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z6126 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3202 126),Z7370,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4463,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1496 u125 125),(R Z5202 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),(R Z6753 u24 24),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,(R Z7700 u24 24),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),(R Z4734 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,(R Z5395 u90 90),Z1718,Z1718⟩,⟨Z2608,Z6930,Z2608,Z2608⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R Z4002 u12 12),Z88,Z88⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z4890 u12 12) u117 117),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z1920 u117 117),(R Z5743 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),(R Z7204 u24 24),(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4245,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5103 u84 84),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2067,(R Z6358 u24 24),Z2067,Z2067⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7446 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z631,(R Z4540 u117 117),Z631,Z631⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5258 u106 106),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2454,(R Z6818 u24 24),Z2454,Z2454⟩,⟨Z3515,(R Z7741 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z788,(R (R Z4756 u12 12) u84 84),Z788,Z788⟩,⟨(R Z1759 u106 106),Z5530,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2652,(R Z6972 u28 28),Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4058 u90 90),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1082,(R Z4940 u90 90),Z1082,Z1082⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨(R u57 Z2948 57),Z7258,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1369 91),(R (R Z5134 u84 84) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2161 u46 46),(R Z6507 u24 24),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,(R Z7516 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4583 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z6867,Z2504,Z2504⟩,⟨Z3569,Z7818,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4786 u12 12) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u56 Z2677 56),Z7038,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4792 u12 12) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1823 44),Z5596,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2684 56),Z7053,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4071,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R Z4947 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1965,(R Z5839 u117 117),Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z7275,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z450,(R Z4305 u90 90),Z450,Z450⟩,⟨(R u91 Z1378 91),(R (R Z5144 u84 84) u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u43 Z2215 43),(R Z6526 u24 24),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3373,Z7541,Z3373,Z3373⟩⟩,⟨⟨Z684,(R Z4635 u117 117),Z684,Z684⟩,⟨Z1643,(R Z5332 u90 90),Z1643,Z1643⟩,⟨(R u57 Z2516 57),Z6885,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R Z4832 u12 12),Z887,Z887⟩,⟨Z1845,Z5661,Z1845,Z1845⟩,⟨Z2744,Z7093,Z2744,Z2744⟩⟩,⟨⟨Z290,(R Z4146 u84 84),Z290,Z290⟩,⟨Z1124,(R Z5014 u106 106),Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z6039,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7322 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R Z541 u107 107),Z4415,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),(R Z5178 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2320 u46 46),(R Z6720 u24 24),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3428,(R Z7638 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),Z4685,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5365 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6910,Z2585,Z2585⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3980 u12 12) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z954 91),(R (R Z4863 u12 12) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,(R Z5698 u117 117),Z1871,Z1871⟩,⟨Z2825,Z7172,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4183 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5071 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2033 56),Z6206,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3207 126),(R Z7400 u24 24),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨(R u126 Z1535 126),(R Z5231 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),Z6761,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,(R Z7710 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4741 u12 12) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z5406 u90 90),Z1734,Z1734⟩,⟨Z2619,Z6939,Z2619,Z2619⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4018 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z4905 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1925,(R (R Z5764 u106 106) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2936 57),Z7233,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z387,(R Z4262 u90 90),Z387,Z387⟩,⟨(R u57 Z1245 57),(R Z5113 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6406 u24 24),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3318,Z7472,Z3318,Z3318⟩⟩,⟨⟨Z646,(R Z4559 u106 106),Z646,Z646⟩,⟨(R u127 Z1588 127),(R Z5270 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6834 u24 24),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,(R Z7757 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z797,(R (R Z4762 u12 12) u84 84),Z797,Z797⟩,⟨(R Z1764 u106 106),(R Z5545 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2663 u123 123),(R Z6990 u24 24),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4797 u12 12) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1827 44),(R Z5611 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2695,(R Z7058 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4098,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,Z4983,Z1106,Z1106⟩,⟨Z1972,Z5855,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7285,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4370,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5151 u84 84) u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u44 (R u43 Z2247 43) 44),Z6577,(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨Z3382,(R Z7567 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z690,Z4650,Z690,Z690⟩,⟨Z1650,(R Z5340 u90 90),Z1650,Z1650⟩,⟨(R u57 Z2524 57),Z6889,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4842 u12 12),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1851,(R (R Z5668 u106 106) u117 117),Z1851,Z1851⟩,⟨(R u62 Z2780 62),Z7101,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4160 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1128,Z5045,Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R Z6058 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7327,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z577,(R Z4431 u106 106),Z577,Z577⟩,⟨Z1475,(R Z5194 u90 90),Z1475,Z1475⟩,⟨Z2332,Z6732,Z2332,Z2332⟩,⟨Z3445,Z7671,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R Z4695 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2592,Z6919,Z2592,Z2592⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3986 u12 12) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z4877 u12 12),Z973,Z973⟩,⟨Z1894,(R Z5711 u106 106),Z1894,Z1894⟩,⟨(R u56 Z2832 56),Z7181,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4211,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2044 56),Z6269,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3247 127),Z7416,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z615,Z4508,Z615,Z615⟩,⟨(R u126 Z1546 126),Z5241,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2430 127),Z6793,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3500,(R Z7715 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z774,(R Z4746 u12 12),Z774,Z774⟩,⟨Z1739,Z5519,Z1739,Z1739⟩,⟨Z2634,Z6959,Z2634,Z2634⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R Z4030 u12 12),Z141,Z141⟩,⟨Z1054,(R (R Z4917 u84 84) u117 117),Z1054,Z1054⟩,⟨(R Z1945 u46 46),(R (R Z5770 u106 106) u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2941 57),(R Z7241 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4274 u90 90) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5125 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6470,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3323,Z7495,Z3323,Z3323⟩⟩,⟨⟨Z652,(R Z4566 u106 106),Z652,Z652⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5285,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2489,(R Z6843 u28 28),Z2489,Z2489⟩,⟨Z3531,Z7780,Z3531,Z3531⟩⟩,⟨⟨(R Z806 u72 72),(R Z4771 u12 12),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1792,(R Z5562 u117 117),Z1792,Z1792⟩,⟨(R u56 Z2667 56),Z7009,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z865,(R Z4819 u12 12),Z865,Z865⟩,⟨Z1831,Z5641,Z1831,Z1831⟩,⟨(R (R Z2715 u84 84) u120 120),Z7069,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,⟨Z1112,Z4995,Z1112,Z1112⟩,⟨Z1976,Z5958,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7298,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4391,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1426 91),(R Z5165 u84 84),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2254 44),Z6634,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3388,(R Z7590 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z701,(R Z4659 u117 117),Z701,Z701⟩,⟨Z1655,(R Z5350 u90 90),Z1655,Z1655⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4847 u12 12),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1860,(R Z5683 u117 117),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7126 u24 24),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4167 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5060 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6107,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7337,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z584,Z4451,Z584,Z584⟩,⟨Z1487,(R (R Z5198 u90 90) u106 106),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z6740,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,(R (R Z7692 u24 24) u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),(R Z4715 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R Z5391 u90 90),Z1706,Z1706⟩,⟨Z2602,Z6925,Z2602,Z2602⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z991 u24 24) u28 28),(R Z4883 u12 12),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨(R (R Z2874 u117 117) u120 120),Z7193,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4235,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5082 u84 84) u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2057,(R Z6311 u28 28),Z2057,Z2057⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7439 u24 24),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z626,Z4535,Z626,Z626⟩,⟨Z1556,Z5251,Z1556,Z1556⟩,⟨(R u127 Z2441 127),(R Z6807 u24 24),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3506,(R Z7721 u24 24),Z3506,Z3506⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4752 u12 12) u84 84) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1751,Z5526,Z1751,Z1751⟩,⟨Z2646,Z6964,Z2646,Z2646⟩,Z3715⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4051 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1074 u117 117),(R Z4927 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,(R (R Z5779 u106 106) u117 117),Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R Z7247 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4284 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),(R Z5131 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2128 121),(R Z6502 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R Z7513 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z663,(R (R Z4575 u106 106) u117 117),Z663,Z663⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5290,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R Z2501 u108 108),Z6861,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3564,Z7801,Z3564,Z3564⟩⟩,⟨⟨Z811,(R Z4778 u12 12),Z811,Z811⟩,⟨(R Z1815 u107 107),Z5570,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2672 56),Z7020,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,(R Z4824 u12 12),Z878,Z878⟩,⟨(R u44 Z1835 44),Z5655,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2735,Z7074,Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4124 u84 84),Z267,Z267⟩,⟨Z1118,Z5006,Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z6002,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7309 u24 24),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z493,(R Z4406 u117 117),Z493,Z493⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5170 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2310,Z6713,Z2310,Z2310⟩,⟨Z3422,(R Z7634 u24 24),Z3422,Z3422⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5356 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6898,Z2560,Z2560⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3975 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z4857 u12 12),Z940,Z940⟩,⟨Z1867,Z5691,Z1867,Z1867⟩,⟨(R u126 Z2815 126),Z7155,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4174 u84 84) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R Z5065 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z6127 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),Z7377,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4464,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1497 u125 125),(R (R Z5204 u90 90) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),(R Z6754 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,(R Z7703 u24 24),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4735 u12 12) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z5397 u90 90),Z1723,Z1723⟩,⟨Z2610,Z6932,Z2610,Z2610⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4006 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z4892 u12 12),Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z5745,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z7216 u24 24),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4246,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5105 u84 84) u106 106),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2078 u72 72),(R Z6359 u24 24),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7451 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z632,Z4545,Z632,Z632⟩,⟨(R u91 Z1580 91),Z5260,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2459 44),Z6822,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3517,(R Z7746 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z790,(R (R Z4757 u12 12) u84 84),Z790,Z790⟩,⟨(R Z1760 u106 106),Z5536,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2655,Z6976,Z2655,Z2655⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4059 u90 90),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4941 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1957,(R Z5824 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z7259,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4294 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),(R Z5136 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u44 (R u43 Z2194 43) 44),(R Z6510 u24 24),(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨Z3355,(R Z7517 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4584 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5301,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u108 108),Z6868,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3570,Z7821,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4787 u12 12) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,(R Z5582 u117 117),Z1819,Z1819⟩,⟨(R u56 Z2678 56),(R Z7042 u24 24),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30517 ok30517)
