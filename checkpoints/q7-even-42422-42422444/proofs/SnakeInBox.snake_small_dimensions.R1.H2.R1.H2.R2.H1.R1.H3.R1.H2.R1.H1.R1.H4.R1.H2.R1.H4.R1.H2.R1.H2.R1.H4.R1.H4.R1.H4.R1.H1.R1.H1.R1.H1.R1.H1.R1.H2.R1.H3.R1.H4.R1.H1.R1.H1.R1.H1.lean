import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s43659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 8191291226307494019142) (lf 57349)) (node (lf 4228112407) (lf 1026940568519524359) (lf 4228112407) (lf 4228112407)) (node (lf 864795044787617948) (lf 7379562420672666271798) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181459523) (lf 7305604284502109274124) (lf 7181459523) (lf 7181459523))) (node (node (lf 13490069641) (lf 3162463) (lf 13490069641) (lf 13490069641)) (node (lf 125355399856260) (lf 1026906483659030556) (lf 125355399856260) (lf 125355399856260)) (node (lf 11953832472922519257092) (lf 128655746220096) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13355992209000575549514) (lf 6494001593950499291158) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 3288604689) (lf 819740903416971292) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 1035937872303685672) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 765696606900404250) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023543) (lf 936836688792551456) (lf 2023543) (lf 2023543))) (node (node (lf 14564139159) (lf 425995) (lf 14564139159) (lf 14564139159)) (node (lf 1387172460461703204) (lf 1035922479141011500) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728707) (lf 7674593206973476683784) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 1044931881982099498) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335429) (lf 3162431) (lf 1335429) (lf 1335429)) (node (lf 10625612834976808796176) (lf 1035953267949748324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575583) (lf 8412697182392592056374) (lf 12953575583) (lf 12953575583)) (node (lf 1603345245796859940) (lf 855785093665898508) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 81000834017453136398098442) (lf 3359083) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127005875298467) (lf 864785690750451752) (lf 127005875298467) (lf 127005875298467)) (node (lf 927851487757353094) (lf 9150639012831959007304) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071985919098699946) (lf 8191246163922941165590) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 100064618266664) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 1035947767908483112) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 972874284790382640) (lf 130306155323533) (lf 130306155323533)) (node (lf 1693419988264583256) (lf 8191147092427720228900) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 981884783653765174) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 918834384642424884) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 936849886690279432) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260687) (lf 1044939578966261808) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 7379472334386467536924) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 8043699252721969889338) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643271) (lf 1044953870201716748) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 3391859) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 426024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013063) (lf 15704342614) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943847) (lf 828753601236353050) (lf 16040943847) (lf 16040943847))) (node (node (lf 29139004465157) (lf 125353654517800) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819226791) (lf 981879282806980652) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 630578719186059272) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 7674638259462424887334) (lf 2105533) (lf 2105533))) (node (node (lf 8043618172539877081226) (lf 12483387450) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 12885426228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1044943974328483848) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 127556101013566) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 9150404801462079504412) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602263833815416992) (lf 8634103149472806371386) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076843046387410583718) (lf 972858889278619668) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695883) (lf 3416479) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 12482723880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979623499) (lf 128658162139236) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 1044953871141240858) (lf 1007715) (lf 1007715))) (node (node (lf 10256777031044682629126) (lf 11543830572) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105564995961004) (lf 864785692227010604) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436448785) (lf 7305604282303086018568) (lf 5436448785) (lf 5436448785)) (node (lf 140753462083774) (lf 891803990382641190) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 103914386186381) (lf 13422362635) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 14630469684) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 828743704692031500) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 7453376422963449479230) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548869) (lf 3375413) (lf 8191327260602071187536) (lf 548869)) (node (lf 10805829783) (lf 15301640199) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 9150449851752004452406) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 7674566187574735667212) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3342687) (lf 221195) (lf 221195)) (node (lf 30239321546787) (lf 9150566931048665137180) (lf 30239321546787) (lf 30239321546787)) (node (lf 47834058006599) (lf 8043699260418551283784) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407546245323) (lf 1044926383081701398) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805715085) (lf 981870490002604060) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577765) (lf 981896874993221672) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 792724801734443046) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 828753601907441700) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563844233) (lf 125351036878859) (lf 14563844233) (lf 14563844233)) (node (lf 1499191) (lf 8486484153190006341676) (lf 1499191) (lf 1499191)) (node (lf 14564352149) (lf 7305676339897124077576) (lf 14564352149) (lf 14564352149)) (node (lf 3260681) (lf 7453376411968333201450) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 1297071879269629968) (lf 1117019160754192486) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12819325103) (lf 126456051843126) (lf 12819325103) (lf 12819325103)) (node (lf 127558718603428) (lf 936849886958714892) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 112710479126669) (lf 3162479) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981061849222) (lf 981879282806915112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 8412697194487219961932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 8191327228716233981974) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 105557411561483) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 15435874344) (lf 4228243499) (lf 4228243499)) (node (lf 129756131049612) (lf 122058139721822) (lf 129756131049612) (lf 129756131049612)) (node (lf 141303956185273) (lf 127555698196516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897410068490) (lf 1026920777309929483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 1026920777309929524) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 855758700554993672) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7453376415266868084784) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 9150359765465805717532) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744801) (lf 12482953274) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777063) (lf 6493992585651732906004) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385031) (lf 3252619) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 900819985864507432) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125705) (lf 1117021358502264918) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 828755800259641370) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 136348770959400) (lf 10537312403) (lf 10537312403)) (node (lf 26941189365801) (lf 7379517379178834346028) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040730831) (lf 7305577260705321746440) (lf 16040730831) (lf 16040730831)) (node (lf 17249001695) (lf 8781442903887011250214) (lf 17249001695) (lf 17249001695))) (node (node (lf 51129505521691) (lf 900825487650652224) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622839) (lf 981894675969933364) (lf 16711622839) (lf 16711622839)) (node (lf 104576584816600607743361050) (lf 1044949471886704648) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490077) (lf 118759604551748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3359063) (lf 1237127) (lf 1237127)) (node (lf 29139809902597) (lf 102265050841116) (lf 29139809902597) (lf 29139809902597)) (node (lf 5570601027) (lf 112163071557696) (lf 5570601027) (lf 5570601027)) (node (lf 128108608659657) (lf 7674755343157132083220) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 900825483422728232) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385855918090) (lf 9150639028225121796196) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 1053936877918584843) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 8633941012189639344172) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 7674566185375712411656) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249018049) (lf 7969885243834116915238) (lf 17249018049) (lf 17249018049))) (node (node (lf 846764701413228692) (lf 13691314252) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 102816351084699) (lf 1117012562409111604) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913148743045081579550) (lf 7453151215494289850380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457321) (lf 1044953873557159998) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 15435874315) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 112162400469046) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 8781397853597086302220) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3424613) (lf 1269899) (lf 1269899)) (node (lf 56628540203047) (lf 136349911810076) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 119860189937736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962059) (lf 101165136642070) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 1026906486276390940) (lf 11879456905) (lf 11879456905)) (node (lf 6936768500368374268044) (lf 119852807929896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 936839990213214246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 1044926384021225508) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 837769590141796363) (lf 14564139169) (lf 14564139169)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 1720468) (lf 7305703361494888349704) (lf 1720468) (lf 1720468)) (node (lf 3195149) (lf 1044953872214982698) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 12953329823) (lf 900805692213231644) (lf 12953329823) (lf 12953329823)) (node (lf 7084410014100092207262) (lf 9150611981338590085174) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808365639) (lf 7305766414088694906892) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112711552835717) (lf 3342703) (lf 112711552835717) (lf 112711552835717)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 126457528238156) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 7453205266386399789082) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 5771689995) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 1117018059967332392) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 127556637384774) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315055288) (lf 7969885242734605287460) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120407060603027) (lf 1053942377691824182) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 102260353220660) (lf 105015642742935) (lf 105015642742935)) (node (lf 189124053770312) (lf 909801896486141960) (lf 189124053770312) (lf 189124053770312)) (node (lf 3211543) (lf 1044943977012838448) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 85767678754844) (lf 12013854883) (lf 12013854883)) (node (lf 106115288670369) (lf 8412697184591615311930) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 1044926382947483668) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 12214255656) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 136354072559706) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449747505) (lf 7453250302382673575962) (lf 7449747505) (lf 7449747505))) (node (node (lf 1286293) (lf 837764092583575563) (lf 1286293) (lf 1286293)) (node (lf 3288703017) (lf 9150404810258172526636) (lf 3288703017) (lf 3288703017)) (node (lf 14966972615) (lf 6124994647185017716744) (lf 14966972615) (lf 14966972615)) (node (lf 17248805055) (lf 909828290939273254) (lf 17248805055) (lf 17248805055))) (node (node (lf 51129505521685) (lf 12885426187) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576115755) (lf 981896874993221684) (lf 34638576115755) (lf 34638576115755)) (node (lf 120410684874907) (lf 8781623031379431981064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 127556637884486) (lf 3277089) (lf 3277089)))) (node (node (node (lf 40134926016521) (lf 3342681) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528894341157) (lf 8043681221830785957916) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1116998268757917760) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 6272586621870053474326) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187857) (lf 100064618266635) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458380) (lf 1026926274868150312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410282221763) (lf 666609718919331852) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 7305676353091263610912) (lf 2023603) (lf 2023603))) (node (node (lf 10134659209) (lf 102258474123275) (lf 10134659209) (lf 10134659209)) (node (lf 3959873587) (lf 109962706092076) (lf 3959873587) (lf 3959873587)) (node (lf 114912791199888) (lf 7305649318299359805448) (lf 114912791199888) (lf 114912791199888)) (node (lf 3252619) (lf 8191291208715307974694) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 1053954470104891403) (lf 1302559) (lf 1302559)) (node (lf 846779546229620890) (lf 16643981364) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070927) (lf 1044916486805815308) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 127556636950596) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (node (lf 12953575611) (lf 1026920777310191670) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 828759097855049740) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3359079) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952419553286) (lf 9150638988642703196188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 126457259802696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690250) (lf 936831191234412566) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027202705) (lf 94560953106443) (lf 14027202705) (lf 14027202705)) (node (lf 8707709974640019669132) (lf 128649974693928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249052440094493458444) (lf 127554758336554) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781943) (lf 7305703376888051138596) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878685320429716) (lf 900819990092513334) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437512784544503578646) (lf 9150611975841031946284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 1044931879700398088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 972878686393663536) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 1053928081825529884) (lf 12953329809) (lf 12953329809)) (node (lf 175926223028256) (lf 9150449853951027707962) (lf 175926223028256) (lf 175926223028256)) (node (lf 65427854647335) (lf 7969885229540465754124) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1333091880732508168) (lf 109955995041832) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 48933703852101) (lf 1026940568519524438) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927759) (lf 6493992588950267789338) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 1138728) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 864785690750517292) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 127557308473424) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 1044953871812329508) (lf 1007675) (lf 1007675))) (node (node (lf 6862900449933387776138) (lf 918836587893719098) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7010591510958326464662) (lf 1053944574500094004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 127552476184584) (lf 16711885001) (lf 16711885001)) (node (lf 3326231) (lf 1044949474571059248) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 8043600157037493141532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545776) (lf 126456320278586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 891813891221798932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1116992771199516712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044953874296258696) (lf 8634112174264247173210) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1007735) (lf 127555698114586) (lf 1007735) (lf 1007735))) (node (node (lf 47830836371475) (lf 94563771711499) (lf 47830836371475) (lf 47830836371475)) (node (lf 91880723694654925561987088) (lf 8412553061706957799468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 7969669054559328321544) (lf 1712209) (lf 1712209)) (node (lf 16040845503) (lf 127555698212902) (lf 16040845503) (lf 16040845503))) (node (node (lf 88521223397517) (lf 918844284475113544) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 704564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410617757850) (lf 6051198665889813790732) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162407) (lf 127557308973136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152082650513412) (lf 3473755) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 125905692565637) (lf 112160655638556) (lf 125905692565637) (lf 125905692565637)) (node (lf 1017928978064261315) (lf 8634058116775067467840) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 136355080077512) (lf 6125057705276382412822) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5435957261) (lf 1105931) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511147) (lf 109956934729768) (lf 103915728511147) (lf 103915728511147)) (node (lf 129207314800843) (lf 891789700288266252) (lf 129207314800843) (lf 129207314800843)) (node (lf 135255098540210) (lf 891813892027105312) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12416458903) (lf 119852807651335) (lf 12416458903) (lf 12416458903)) (node (lf 12550824099) (lf 112161729380396) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 6494001586253917896712) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 1044957170481479718) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 126452897726550) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 102266795671606) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 6125012663782550487052) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 999917870841004100) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 1044949476047454278) (lf 90117)) (node (lf 6375596055) (lf 1026940568519524363) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 7453178237092054122508) (lf 7181459491) (lf 7181459491))) (node (node (lf 900799099506311300) (lf 3211615) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1026915284114751620) (lf 1116978477548617756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 136352327729216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355992209000575549482) (lf 828753600967917590) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 5436088337) (lf 837755301926486044) (lf 5436088337) (lf 5436088337)) (node (lf 130303739125925) (lf 1053952271081603112) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058123378647646346) (lf 792723702222815268) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 1044943975939096608) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458901) (lf 1138740) (lf 12416458901) (lf 12416458901)) (node (lf 1387172460461703188) (lf 1116987273641639980) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728659) (lf 7969741112153366380552) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 909828291207708714) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3244351) (lf 1597573) (lf 1597573)) (node (lf 1297054836638056464) (lf 1053967664244621323) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 105015911309487) (lf 8634058111277509328950) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132901) (lf 101164465553420) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000834017453136196747268) (lf 3391851) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127005875364007) (lf 900814488306286632) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 13690912844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726117) (lf 1044943975268007958) (lf 15906726117) (lf 15906726117))) (node (node (lf 3422724115) (lf 100059182333963) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 1053962166686400552) (lf 4228259887) (lf 4228259887)) (node (lf 129756332400842) (lf 127555160989744) (lf 129756332400842) (lf 129756332400842)) (node (lf 206716307144792) (lf 1044931881579446308) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50031738740763) (lf 12214919222) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 100061329932340) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 972878683709308936) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 891809487940780080) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 3422855203) (lf 7527046286976412385308) (lf 3422855203) (lf 3422855203)) (node (lf 106115691389089) (lf 112162668904506) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643239) (lf 675621312529612820) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 3424627) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 125351036878888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 16643981398) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411994831) (lf 7453232287984164061210) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182836931262867980292) (lf 126452897726504) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040452263) (lf 11543150636) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 7305541231908302716936) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 7969786164642314584102) (lf 1941693) (lf 1941693))) (node (node (lf 1286173) (lf 1026922976333217803) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 1026926274868150324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 7674755336560062316552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293467) (lf 108863999754308) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3260753) (lf 319495) (lf 319495)) (node (lf 29140078370853) (lf 7379535384781250838556) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 9150611983537613340730) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 127553281490964) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302663) (lf 3441021) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 1026922976333217832) (lf 1417261) (lf 1417261)) (node (lf 58829174300739) (lf 136354743648356) (lf 58829174300739) (lf 58829174300739)) (node (lf 1007699) (lf 6493992592248802672672) (lf 1007699) (lf 1007699))) (node (node (lf 10256777044238822162438) (lf 11543085067) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97318457409680) (lf 8043645201829859950636) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436416017) (lf 7674539163777948139528) (lf 5436416017) (lf 5436416017)) (node (lf 135255903944894) (lf 936839987327434790) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 103914654638221) (lf 1035937874518523976) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276715) (lf 1026940568519524404) (lf 105015911276715) (lf 105015911276715)) (node (lf 1567303803656044572) (lf 7010429357724455305228) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3326247) (lf 7674737351848366751806) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 1044953874765119568) (lf 548871)) (node (lf 12819112095) (lf 15301927012) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211743) (lf 8043681236124437119030) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 7674584201973245181964) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 56628003282983) (lf 125354795368476) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687899719) (lf 112163608428616) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245291) (lf 7305703369191469744150) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456909) (lf 10469212171) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 13690830888) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140427) (lf 792724802137096230) (lf 51132727140427) (lf 51132727140427)) (node (lf 7986798647) (lf 7305658340891777351716) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139157) (lf 126452897726516) (lf 14564139157) (lf 14564139157)) (node (lf 34638307680295) (lf 8634058105779951190060) (lf 34638307680295) (lf 34638307680295)) (node (lf 1769682) (lf 7674611221371986198536) (lf 1769682) (lf 1769682)) (node (lf 3293449) (lf 7674737340853250474026) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 1297071879269613584) (lf 1117021359777448042) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 12819325087) (lf 128655075131446) (lf 12819325087) (lf 12819325087)) (node (lf 129757741858980) (lf 999900281742016524) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 112711552868493) (lf 3260783) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981531652230) (lf 11543085096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 8634058123372137234508) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1044957169407737878) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 109960223064104) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 15704342568) (lf 7449468971) (lf 7449468971)) (node (lf 129756332400780) (lf 15570763899) (lf 129756332400780) (lf 129756332400780)) (node (lf 136904835801273) (lf 1071957877390688292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102815008792731) (lf 1026920779927552054) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669463) (lf 1116992771199516724) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 7674701293364533772296) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227925) (lf 7674737344151785357360) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 837755296490618908) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171377) (lf 1026922976333447226) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288199) (lf 1044925283435839508) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385055) (lf 3375481) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 918834384642424872) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595147913) (lf 125358956118106) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 7010528444612839030810) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220755) (lf 94561490010123) (lf 1220755) (lf 1220755)) (node (lf 35737416622121) (lf 8043600165833586163756) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893198023) (lf 7674512142180183867400) (lf 13893198023) (lf 13893198023)) (node (lf 17249001663) (lf 855785095410728998) (lf 17249001663) (lf 17249001663))) (node (node (lf 15944730714125) (lf 918839882200645643) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 13422362676) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 8781587002582412951560) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 15570763844) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 55528894308389) (lf 8412553052910864777244) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 136904835915977) (lf 7969930269934786052116) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 918839882200645672) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 792708309462679560) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111830139851395718072385586) (lf 7305658338692754096160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282224791) (lf 1116987274916986924) (lf 12282224791) (lf 12282224791)) (node (lf 3691421747) (lf 9150449846254446313516) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199944) (lf 6493992579054663139336) (lf 114912791199944) (lf 114912791199944)) (node (lf 3187075) (lf 8191246172719034187814) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228684) (lf 13690830859) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 855787295844221098) (lf 15301640244) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1576312102422429726) (lf 7674512144379207122956) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3522857) (lf 936857579513495620) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 15704580202) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 8412634131997808754742) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 828755799320117260) (lf 15772442819) (lf 15772442819))) (node (node (lf 1400971) (lf 3457381) (lf 1400971) (lf 1400971)) (node (lf 88858040197222780681601030) (lf 8486529180390187106332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 8634058121173113978952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 891813891356016662) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 1053928084040663068) (lf 14026940553) (lf 14026940553)) (node (lf 8707709976289488486564) (lf 704552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140421) (lf 127554489901094) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712130743) (lf 828759099465662500) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139145) (lf 837769595577647158) (lf 14564139145) (lf 14564139145)) (node (lf 65425170161703) (lf 128654404042796) (lf 65425170161703) (lf 65425170161703)) (node (lf 1769620) (lf 7674638242969750470664) (lf 1769620) (lf 1769620)) (node (lf 3244301) (lf 101166881472560) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 918820090991149084) (lf 10805813393) (lf 10805813393)) (node (lf 1581121) (lf 9150639002936354357302) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 7453340366678639755276) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 100059182432296) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852103) (lf 128656551526476) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960551) (lf 7674566195271317061658) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013723795) (lf 119852807553035) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1117021358502264872) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 127556905820234) (lf 6376005711) (lf 6376005711)) (node (lf 1153058409375531192) (lf 1044943976207532068) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120409073885339) (lf 1116992772475125814) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 981886979388424244) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 936823494653018120) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 8781541988576371720240) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 10469408796) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 8634058113476532584506) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 8781397857995132813332) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 3473785) (lf 1187979) (lf 1187979)) (node (lf 129204361715875) (lf 1026920777309929512) (lf 129204361715875) (lf 129204361715875)) (node (lf 128107668906121) (lf 8486529214475047567450) (lf 128107668906121) (lf 128107668906121)) (node (lf 24696963152) (lf 7674611231267590848538) (lf 24696963152) (lf 24696963152))) (node (node (lf 1220741) (lf 864785690750451723) (lf 1220741) (lf 1220741)) (node (lf 4362477613) (lf 7379535393577343860780) (lf 4362477613) (lf 4362477613)) (node (lf 16040714439) (lf 675614715459846152) (lf 16040714439) (lf 16040714439)) (node (lf 16577847519) (lf 936849888703545382) (lf 16577847519) (lf 16577847519))) (node (node (lf 10478164982626875817996) (lf 1026926274868150283) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 34638576050203) (lf 13690830900) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 5534689831825006821388) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195173) (lf 936859785516154954) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 55528894275589) (lf 109961632350236) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 119859653066816) (lf 15235342531) (lf 15235342531)) (node (lf 128108541542600) (lf 828747003898052630) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140957193) (lf 102263641554955) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 1053947873035026472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206375243971) (lf 792710508083281932) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 7453250305681208459296) (lf 1859795) (lf 1859795))) (node (node (lf 12416376981) (lf 102263909990452) (lf 12416376981) (lf 12416376981)) (node (lf 12550856883) (lf 8633977040986658373676) (lf 12550856883) (lf 12550856883)) (node (lf 114912791167120) (lf 7674584199774221926408) (lf 114912791167120) (lf 114912791167120)) (node (lf 3260675) (lf 1044949473899970598) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 1106006) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 1035953265466703924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070879) (lf 8781316788803793485836) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 936859778536783940) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 16643981323) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 1035927976699150390) (lf 106115691372703) (lf 106115691372703)) (node (lf 55531981545509) (lf 7305703363693911605260) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 94561490010152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113812943986883) (lf 128656283091016) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071986469458690218) (lf 999881586957123606) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7674638256168252833928) (lf 9060122664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709976289488437388) (lf 136347495612456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 96765278191664) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 7453277329477995986980) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429704) (lf 918834388870463542) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11437512780695877238806) (lf 9150638997438796218412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 855785093397463048) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 127555698294832) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 864779649745649808) (lf 1116978477548240924) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926222913568) (lf 8043681238323460374586) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219142) (lf 1044943974596919308) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1333091880732491784) (lf 112155286732840) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535120437257) (lf 1035947767908483158) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 828752501724708890) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 125351036780551) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 900814488306352172) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 127557845344344) (lf 7449731147) (lf 7449731147)) (node (lf 1007709) (lf 828755801064947750) (lf 1007709) (lf 1007709))) (node (node (lf 8043492070650799079562) (lf 102260353220619) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 900825483422728244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 7674737322161552801800) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 8191327243009885143088) (lf 3162395) (lf 3162395)))) (node (node (node (lf 738671712145571973) (lf 3490125) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 128655343566906) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394310) (lf 127555698065428) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 918836583665713192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769480) (lf 9150621008329054142554) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 974947) (lf 7453340374375221149722) (lf 974947) (lf 974947))) (node (node (lf 47832446984211) (lf 981879282806915079) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783085) (lf 8633913990591875072044) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465229) (lf 8191029983444245594120) (lf 5436465229) (lf 5436465229)) (node (lf 140753999085790) (lf 1071957877524906022) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 103914654638235) (lf 109960223178824) (lf 103914654638235) (lf 103914654638235)) (node (lf 11585104749883086422042) (lf 125351037157428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999919527894007962) (lf 6124985642184786214924) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 127557845844056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152083120300038) (lf 3490139) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 94569074278532) (lf 8412634117704157593628) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336097181763) (lf 9150566950839874437184) (lf 42336097181763) (lf 42336097181763)) (node (lf 1925227) (lf 6493992586751244533782) (lf 1925227) (lf 1925227))) (node (node (lf 2214731785) (lf 136348502523915) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 981894675969933352) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 127552745070604) (lf 129207314768067) (lf 129207314768067)) (node (lf 991349) (lf 127555698163744) (lf 991349) (lf 991349))) (node (node (lf 14563942551) (lf 119852807651339) (lf 14563942551) (lf 14563942551)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 828753600028393480) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 1071984265803972646) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 14630469639) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 8412553067204515938358) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 6272586616372495335436) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 127557845057604) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 8191327255104513048646) (lf 155653)) (node (lf 6375858207) (lf 1026940571136852058) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 8043645207327418089526) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 7674539165976971395084) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3277151) (lf 1138699) (lf 1138699)) (node (lf 125355869642884) (lf 119857237147676) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953940559313576148996) (lf 8634103152771341254720) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13355992209000575352874) (lf 7305658333195195957270) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5436219409) (lf 900805696709787676) (lf 5436219409) (lf 5436219409)) (node (lf 130303739125901) (lf 1117002666804314152) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058124478159274122) (lf 792723702625468452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 7969930276531855818784) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942549) (lf 125351036878855) (lf 14563942549) (lf 14563942549)) (node (lf 11363716796102272647188) (lf 119858310889516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569923) (lf 1044926382142177288) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 127555698245674) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 1297071879269629980) (lf 1117018061242564708) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 105015911309471) (lf 9150566945342316298294) (lf 105015911309471) (lf 105015911309471)) (node (lf 129757943210210) (lf 891813890684928012) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 86321394720901) (lf 3441003) (lf 86321394720901) (lf 86321394720901)) (node (lf 819750800901554310) (lf 918828887084204072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 1117004865827684428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726093) (lf 7969930271034297679894) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570207763) (lf 102258474024971) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 1117012562409111592) (lf 7449485359) (lf 7449485359)) (node (lf 114362968260748) (lf 108864000188486) (lf 114362968260748) (lf 114362968260748)) (node (lf 141303956300009) (lf 891813892295540772) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85231410240267290920763402) (lf 12214255627) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091735) (lf 981884780365135924) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 127555697967112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 936845484885573680) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 8043555121041219354652) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744825) (lf 8412634134196832010298) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805726957799) (lf 7674539170375017906196) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253963) (lf 3473779) (lf 253963) (lf 253963)) (node (lf 90068884532267570048622602) (lf 136347495333928) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455614601) (lf 1117018059967332438) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994799) (lf 8781397861293667696666) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1243008891726479364) (lf 126453166161960) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040583343) (lf 1026915279751774252) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 7674476113383164837896) (lf 14027448519) (lf 14027448519)) (node (lf 17181802684) (lf 8191147093527231856678) (lf 17181802684) (lf 17181802684))) (node (node (lf 18143888236565) (lf 1053944576715079738) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526455) (lf 1116998268757737524) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 7969930263337716285448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326235) (lf 111063023042628) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (node (lf 24741763391493) (lf 7527109337371195686940) (lf 24741763391493) (lf 24741763391493)) (node (lf 4765294659) (lf 9150639005135377612858) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 7674737328758622568468) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 3473789) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 1053944574500093992) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 136354877866086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007667) (lf 7305649331493499338784) (lf 1007667) (lf 1007667))) (node (node (lf 10256777044239291965446) (lf 1026915279751708679) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105564995960976) (lf 105564659515436) (lf 105564995960976) (lf 105564995960976)) (node (lf 12396576851988690042896) (lf 720650711733633032) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105593) (lf 972868784883269670) (lf 2105593) (lf 2105593))) (node (node (lf 103914386137229) (lf 1053952273296474184) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911276699) (lf 1035947767908483124) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 666609715228344332) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7969885257028256448574) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 8781623070961850581072) (lf 155659)) (node (lf 14966595743) (lf 15301640203) (lf 14966595743) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 109963377180726) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772475619) (lf 828753600296828940) (lf 15772475619) (lf 15772475619))) (node (node (lf 614411) (lf 3375461) (lf 614411) (lf 614411)) (node (lf 56628540153895) (lf 126454307012636) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687883331) (lf 9150503904843137646664) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307900334283) (lf 8191147084731138834454) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14026940557) (lf 10470121500) (lf 14026940557) (lf 14026940557)) (node (lf 103915460010125) (lf 1053954470104891432) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 101166210785318) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 7674593222366639472676) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 126453166161972) (lf 12416458889) (lf 12416458889)) (node (lf 34638307680279) (lf 9150566939844758159404) (lf 34638307680279) (lf 34638307680279)) (node (lf 14497235092) (lf 828759097586614280) (lf 14497235092) (lf 14497235092)) (node (lf 3326217) (lf 7674755355251759988778) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 10805829789) (lf 85765396955164) (lf 10805829789) (lf 10805829789)) (node (lf 12819292335) (lf 136351656640566) (lf 12819292335) (lf 12819292335)) (node (lf 129757943210148) (lf 127555697999884) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 1026915279751708712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 9150566957436944203852) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 6272613645666841002010) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 112155286634507) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 16643981352) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 130854232744046) (lf 1695823) (lf 1695823)) (node (lf 1153058410315186392) (lf 1044939578160955428) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407194837147) (lf 1035927979182309430) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 900822184887795764) (lf 105015642841239) (lf 105015642841239)) (node (lf 189121973370952) (lf 7969849198544423469064) (lf 189121973370952) (lf 189121973370952)) (node (lf 3277077) (lf 7969885249331675054128) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 864776894657495068) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171361) (lf 1116994970223034426) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288167) (lf 828753600833699860) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647199) (lf 3408249) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 100061329932328) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668971721) (lf 126458467762266) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911023) (lf 765696603612069914) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 819749693805658123) (lf 10537312403) (lf 10537312403)) (node (lf 4362477615) (lf 100067101294636) (lf 4362477615) (lf 4362477615)) (node (lf 14966972619) (lf 7969660047360073564168) (lf 14966972619) (lf 14966972619)) (node (lf 17248936159) (lf 101166210383910) (lf 17248936159) (lf 17248936159))) (node (node (lf 51129237069845) (lf 105562176667712) (lf 51129237069845) (lf 51129237069845)) (node (lf 136352328261814) (lf 1026930672914726964) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 8191327221019652587528) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 936857586492899398) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3178841) (lf 1630343) (lf 1630343)) (node (lf 55528088969221) (lf 105563585773596) (lf 55528088969221) (lf 55528088969221)) (node (lf 97322144410151951708749891) (lf 981890277923536960) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136904835899593) (lf 1044953870738587668) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695919) (lf 9060024331) (lf 1695919) (lf 1695919)) (node (lf 11068262641749675245580) (lf 981890277923356712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410416455883) (lf 936823497538797576) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 7674593220167616217120) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 100064618266676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 7527172396562072010796) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 828752500516749320) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 1044943976341749798) (lf 3195139) (lf 3195139))) (node (node (lf 846763051944411276) (lf 13691347020) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295844221082) (lf 15435874356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1576312102153994270) (lf 7969660049559096819724) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162411) (lf 972886377069330500) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 15704342539) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 9150503894947532996662) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442787) (lf 7305676342096147333132) (lf 15772442787) (lf 15772442787))) (node (node (lf 1663115) (lf 3506533) (lf 1663115) (lf 1663115)) (node (lf 88859811084653856798556166) (lf 8634103132980131954716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 9150566955237920948296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411765419) (lf 127555698081814) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 1116978478823964700) (lf 11879587985) (lf 11879587985)) (node (lf 8707655931444491223180) (lf 125351037157416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 101166479269930) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023655) (lf 7010555471708161441828) (lf 2023655) (lf 2023655))) (node (node (lf 828750302433935496) (lf 864791193073483830) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 65424633159703) (lf 136350985551916) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 7969786148149640167432) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260685) (lf 891813893100847152) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 12953329821) (lf 85767678656540) (lf 12953329821) (lf 12953329821)) (node (lf 35738356162593) (lf 8043645209526441345082) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391780423) (lf 7453376395475658784780) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 102258474123304) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 136353133035596) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960527) (lf 6125057707475405668378) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 1105960) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 819749693805723692) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 972891876976427088) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 7969930278730879074340) (lf 1007723) (lf 1007723))) (node (node (lf 120409073901723) (lf 900822189384204346) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 12482723892) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777865) (lf 972852292208853000) (lf 1777865) (lf 1777865)) (node (lf 3277079) (lf 7969930285327948841008) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 1116978477548339228) (lf 12013887651) (lf 12013887651)) (node (lf 141300197630113) (lf 9150566947541339553850) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 792714902841458708) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 3506553) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 1035927976698888232) (lf 129205167055019) (lf 129205167055019)) (node (lf 972891882211819656) (lf 8634103167064992415834) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 24696963120) (lf 8781415875692177211418) (lf 24696963120) (lf 24696963120))) (node (node (lf 10537312389) (lf 900814492802809900) (lf 10537312389) (lf 10537312389)) (node (lf 4362477609) (lf 8043618180232095678508) (lf 4362477609) (lf 4362477609)) (node (lf 16040845519) (lf 7305586267904576503816) (lf 16040845519) (lf 16040845519)) (node (lf 16577847487) (lf 972878685722574886) (lf 16577847487) (lf 16577847487))) (node (node (lf 10478164980977407000588) (lf 1035933476472012864) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 32439015923739) (lf 1117004865827602484) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244826) (lf 5682263784414951669772) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260709) (lf 127556906319946) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88255274378863047984037892) (lf 8412616103305648078876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 8412697187890150195264) (lf 14161633475) (lf 14161633475)) (node (lf 1117020816129425608) (lf 7305631311597431685142) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 105562176487435) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510409228) (lf 1116998268757737512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314784459) (lf 792710508485935116) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 7305703374689027883040) (lf 1859763) (lf 1859763))) (node (node (lf 14563860629) (lf 105557411659787) (lf 14563860629) (lf 14563860629)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 114912656949392) (lf 7969732104954111623176) (lf 114912656949392) (lf 114912656949392)) (node (lf 3318163) (lf 8191327237512327004198) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 704523) (lf 2214846487) (lf 2214846487)) (node (lf 12953559227) (lf 1117018059967332404) (lf 12953559227) (lf 12953559227)) (node (lf 122610177917086) (lf 7453160222693544607756) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309867) (lf 972891874627551300) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 16644137080) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 1116992771199778870) (lf 12953575607) (lf 12953575607)) (node (lf 1603345245797105732) (lf 7453277316283856453644) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617059360931) (lf 819749693805658152) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007083520195) (lf 136352864600136) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458493610) (lf 7674737329858134196246) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 3489988619) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 14630469672) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 891809491497566256) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264583256) (lf 7674638258362913259556) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972878685320413320) (lf 100064618528822) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091763) (lf 837769590141796404) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641470535) (lf 101164197117960) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 1071957878195994672) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 6715389547731715719196) (lf 1335331) (lf 1335331)) (node (lf 106115691421881) (lf 109963645616186) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219110) (lf 8191264172823892541452) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7527046286980775231620) (lf 3539313) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 5771788328) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 15301640278) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833839) (lf 7453223280784909303834) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1220629) (lf 125353386082344) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 918828887084269612) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 130857453969518) (lf 6375989319) (lf 6375989319)) (node (lf 208915397509212) (lf 828759099599880230) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 8043618172539944263818) (lf 12483354682) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925142) (lf 918839882200645684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398212635) (lf 7969885227341442498568) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 1044953872617635888) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 29139809902627) (lf 8412535038512355262492) (lf 29139809902627) (lf 29139809902627)) (node (lf 9445602264933595480224) (lf 136351925076026) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 891794094777991188) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302667) (lf 3375485) (lf 1302667) (lf 1302667)) (node (lf 8633913991695816810634) (lf 102260353220648) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1044953874766045320) (lf 9150639022727563657306) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 974931) (lf 891797393312874522) (lf 974931) (lf 974931))) (node (node (lf 47832447049751) (lf 981879282806915083) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766673) (lf 7379562415175108132908) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465225) (lf 6272586614173472079880) (lf 5436465225) (lf 5436465225)) (node (lf 140753999085758) (lf 1044939578295173158) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 86322065875085) (lf 981894679258415176) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124557991190806554) (lf 126450683002932) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241869901) (lf 6272559594774731063308) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 127558248497246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9731907717) (lf 3539291) (lf 9731907717) (lf 9731907717)) (node (lf 125355869642914) (lf 9150503880653881835548) (lf 125355869642914) (lf 125355869642914)) (node (lf 55530505183301) (lf 125357211287616) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 8191093041535610290198) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 774704900767711243) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577771) (lf 13422362664) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043708269824413548682) (lf 101165137092630) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958565) (lf 7305766425083811184672) (lf 958565) (lf 958565))) (node (node (lf 12416376969) (lf 425991) (lf 12416376969) (lf 12416376969)) (node (lf 837769598262853778) (lf 11543429164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12470404365078690807826) (lf 747672309497905160) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3482023) (lf 7305703380186586021930) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 14630469643) (lf 4228112411) (lf 4228112411)) (node (lf 12953559197) (lf 8633913996089433210934) (lf 12953559197) (lf 12953559197)) (node (lf 6778806307) (lf 6493947545257412608012) (lf 6778806307) (lf 6778806307)) (node (lf 3457325) (lf 7674755370644922777670) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 1044953874094030918) (lf 286725)) (node (lf 10805829787) (lf 1117012563684425818) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 105565330604086) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772459235) (lf 7305631306099873546252) (lf 15772459235) (lf 15772459235))) (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9150639008433912496192) (lf 1630279) (lf 1630279)) (node (lf 13355992207350703931434) (lf 8191102048734865047574) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 9731940489) (lf 918820095219302428) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 112155958018088) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 127554355683364) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 6494001601647080685604) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416360585) (lf 125353386082356) (lf 12416360585) (lf 12416360585)) (node (lf 1387172460461588500) (lf 8412697176895033917484) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569875) (lf 765686708007419912) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 7453340383171314171946) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3309887) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796176) (lf 1053968765970890854) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819325111) (lf 125356540198966) (lf 12819325111) (lf 12819325111)) (node (lf 1062977070778040484) (lf 909828289194442764) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 94563771711528) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177416278150) (lf 119860458373196) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726061) (lf 8191291199919214952470) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 102263909990440) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 15301640232) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027697804) (lf 114361558327376) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905775456441) (lf 999900283352629284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590831888008332066826) (lf 1026920779659116598) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 12214255668) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1071957875511640072) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178773) (lf 972874282441408560) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 8633995063081749282874) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 7674566191972782178324) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385035) (lf 3539315) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 837769590141796392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906183) (lf 1117019159478976598) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943823) (lf 6494019610548032061466) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243022085866012676) (lf 128652189450280) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1450033) (lf 1116987273641361452) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 666607516205088776) (lf 14966989007) (lf 14966989007)) (node (lf 17249001711) (lf 1044931881713664038) (lf 17249001711) (lf 17249001711))) (node (node (lf 18143888236557) (lf 1116994971498381370) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 918844280247222324) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 8191291192222633558024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 114361557975108) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3277139) (lf 1122439) (lf 1122439)) (node (lf 55528357437477) (lf 8043618171436002656284) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033730115) (lf 109964048269376) (lf 5033730115) (lf 5033730115)) (node (lf 136904835916005) (lf 7969885233938512265236) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695879) (lf 3506557) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 1116994970222805032) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 136355146301546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 1044925284241145888) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 1026915279751708683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105564995944592) (lf 8412580083304722071596) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 7305631303900850290696) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105537) (lf 7674737338654227218470) (lf 2105537) (lf 2105537))) (node (node (lf 720662262378037388) (lf 981896878281670732) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911211163) (lf 1053962166686400564) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 7305577262904345001996) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424553) (lf 7969930293024530235454) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 1071984268622544976) (lf 286731)) (node (lf 10671579287) (lf 15436144742) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893935505438) (lf 9150485880549023481910) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 7453232280287582666764) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3391845) (lf 1155211) (lf 1155211)) (node (lf 56628540137507) (lf 128653330300956) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 13422477384) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307900137643) (lf 1044931880639922198) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715081) (lf 1026906483658555403) (lf 10805715081) (lf 10805715081)) (node (lf 130303739076749) (lf 1117004865827602472) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688581) (lf 101166210834470) (lf 51132458688581) (lf 51132458688581)) (node (lf 2040055) (lf 7969741127546529169444) (lf 2040055) (lf 2040055))) (node (node (lf 14563942537) (lf 136348770959412) (lf 14563942537) (lf 14563942537)) (node (lf 30239992635415) (lf 125355869110316) (lf 30239992635415) (lf 30239992635415)) (node (lf 14497235092) (lf 792708305771692040) (lf 14497235092) (lf 14497235092)) (node (lf 3178765) (lf 7969903260431649685546) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 106113677910173) (lf 837755296490520604) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292319) (lf 8486529194683838267446) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 1071957875780075532) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3309935) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 1053936877918584872) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 125358016593996) (lf 48933166964805) (lf 48933166964805)) (node (lf 1067481769849749676) (lf 7305631313796454940698) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 9060401192) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 1035953265466703912) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 127556100513854) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315186360) (lf 7674737337554715590692) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 102814874558611) (lf 1053942375476805643) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617327796375) (lf 918836583665713204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248486510664) (lf 891787497708224520) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162391) (lf 8191246178216592326704) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 900805692213329948) (lf 11476983971) (lf 11476983971)) (node (lf 106115557105825) (lf 119859250413626) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 747678906567671828) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647215) (lf 3424633) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 981884780365135912) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013001) (lf 128657491050586) (lf 119311039013001) (lf 119311039013001)) (node (lf 1076488969238724782) (lf 7305676349792728727578) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10537312389) (lf 819749699509993516) (lf 10537312389) (lf 10537312389)) (node (lf 35737416605737) (lf 8412535047308448284716) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 8191020976244990836744) (lf 16040714443) (lf 16040714443)) (node (lf 17248936127) (lf 891813892429758502) (lf 17248936127) (lf 17248936127))) (node (node (lf 18143888187405) (lf 12886007872) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 1117002666804314164) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1044953869933281288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 972886383511928902) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 29140078338053) (lf 7527172387765978988572) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624729795) (lf 12885606464) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425608) (lf 6051225692985136201750) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7600842271574581133446) (lf 9060122635) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458404) (lf 12885426216) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509478091) (lf 666609718516678668) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023635) (lf 8781397864592202580000) (lf 2023635) (lf 2023635))) (node (node (lf 10805764245) (lf 100064886702132) (lf 10805764245) (lf 10805764245)) (node (lf 3557187603) (lf 8043681230626878980140) (lf 3557187603) (lf 3557187603)) (node (lf 941365585509941392) (lf 738665110243147784) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 7969930279830390702118) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413179532) (lf 1026932871938015243) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 855787295844155546) (lf 15704342580) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913148743045081579550) (lf 8191020978444014092300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 999907975236206660) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405471) (lf 12214517814) (lf 106115691405471) (lf 106115691405471)) (node (lf 8634112179769926238370) (lf 7453250294686092181516) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (node (lf 88859811120682653817520134) (lf 9150611967044938924060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 125357748158536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 891795194289618966) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 94567060045864) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488486540) (lf 126450683002920) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12248998395249496195084) (lf 936842189236469802) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023607) (lf 792723698934480932) (lf 2023607) (lf 2023607))) (node (node (lf 972865490509791368) (lf 864791188308672523) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437512784544503578662) (lf 8486529189186280128556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 8191147077034557440008) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 936849889374634032) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3457347) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 10469310492) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028272) (lf 105565599039546) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 7674737324360576057356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7526974222789667537028) (lf 3441009) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1333091880732508196) (lf 105557411659816) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933166964745) (lf 14630469718) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960495) (lf 6272631660065350516762) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013756563) (lf 327691) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 837764092583641132) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 127557308424272) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 1044949473765752868) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868947) (lf 918836583665713163) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 1026922976333217844) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040025) (lf 999873890375729160) (lf 2040025) (lf 2040025)) (node (lf 3293463) (lf 8191291214212866113584) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 7379517370382741323804) (lf 15235113123) (lf 15235113123)) (node (lf 7121298999747529801888) (lf 125356808634426) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941351) (lf 1044931880505704468) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 1053942375476805672) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044949476249747592) (lf 9150612001129799385178) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 24696717360) (lf 7453277323980437848090) (lf 24696717360) (lf 24696717360))) (node (node (lf 1237015) (lf 918828887084204043) (lf 1237015) (lf 1237015)) (node (lf 4362477585) (lf 102266124582956) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125297862) (lf 7674521149379438624776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577716415) (lf 999900283486847014) (lf 16577716415) (lf 16577716415))) (node (node (lf 88521223397525) (lf 918844280247222279) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957909034) (lf 119852807929908) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060489179290) (lf 5903624713299868942348) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309861) (lf 972891881070067792) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 8633977032190565351452) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 8486484164185122619456) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093896) (lf 1044923084546768918) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288473613) (lf 9060401163) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 918844280247222312) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439491) (lf 891789699885613068) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 1044931881311010848) (lf 1728691) (lf 1728691))) (node (node (lf 10805764233) (lf 5771788299) (lf 10805764233) (lf 10805764233)) (node (lf 12282388627) (lf 8043699245025388494892) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1044925282630533128) (lf 1728595) (lf 1728595)) (node (lf 3326211) (lf 1044953871946547238) (lf 3326211) (lf 3326211))) (node (node (lf 4228128799) (lf 1138774) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 8043618185729653817398) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 6051225687487578062860) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 127557308121156) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 35736342749213) (lf 1035953267681312868) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 119858981978166) (lf 12953575599) (lf 12953575599)) (node (lf 1603345245797105700) (lf 1044931879968833548) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005338427555) (lf 837764092583575592) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 9150611991234194735176) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062978719843958954) (lf 7969885235038023893014) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 9328558120) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 1026940568519524392) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 936845487771353136) (lf 130305886871693) (lf 130305886871693)) (node (lf 206716307161204) (lf 7969786163542802956324) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269787) (lf 100061329932299) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 900819985864507444) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 891813890416492552) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 7305766433879904206896) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 7084324429206577840156) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421857) (lf 8633977048683239768122) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777123) (lf 8781559983183671934988) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 3359091) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 119852807651368) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 15435874390) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 6272640667264605274138) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29139004465171) (lf 125351036780555) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 94563771777068) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (node (lf 2105581) (lf 7305703377987562766374) (lf 2105581) (lf 2105581))) (node (node (lf 8043618171440365453450) (lf 12482723851) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076626847213796245654) (lf 981890277923356724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 8191246156226359771144) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 1071984266475061296) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3211601) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 8486322014807327686684) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602264933327044768) (lf 8486529196882861523002) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8781695141208057757862) (lf 936830091722784788) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433739) (lf 3391869) (lf 1433739) (lf 1433739)) (node (lf 8633913990596238000266) (lf 981886979388424232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7674737332057157451802) (lf 974899) (lf 974899))) (node (node (lf 10256632915856606773254) (lf 981879286095626284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864788446912544912) (lf 7527136367765052981292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448841) (lf 693629113969360904) (lf 5436448841) (lf 5436448841)) (node (lf 140753998954686) (lf 8781505954281794551846) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 103914386186389) (lf 13422878792) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559979) (lf 136347495612468) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869853) (lf 6493920523659648335884) (lf 6241869853) (lf 6241869853)) (node (lf 3260711) (lf 130857454469230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490004101) (lf 3342685) (lf 13490004101) (lf 13490004101)) (node (lf 1026915284114751620) (lf 10469687324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940561512800755778) (lf 126456722931776) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 58830516477995) (lf 1044925283570057238) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5435957257) (lf 774704907143184412) (lf 5435957257) (lf 5435957257)) (node (lf 103915460059301) (lf 1026930672914726952) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 127553416159254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958517) (lf 891800691847757856) (lf 958517) (lf 958517))) (node (node (lf 14563860617) (lf 1105972) (lf 14563860617) (lf 14563860617)) (node (lf 1387137825643986964) (lf 1026915279752052780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794259) (lf 7305658325498614562824) (lf 1794259) (lf 1794259)) (node (lf 3547567) (lf 7453277332776530870314) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 14630871130) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 9150422830154240180278) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 828747003226963980) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7969930297422576746566) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p43659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b40b0518b82164622282c0950a094626035833501dd461e25d8564a30307f40449180a30b036c0768362a3070e443f05181824e0e4488a517f8076027a8bec0db06c945ee3c387f0a2ef14bc02f846b22ed45e602f9177896a124a8b9d17301a145d63ec809aa2e71e7c3c380768f4b1e94068517185c60d8a8b7c05f02c145b606b80e906c545ae33e84eaa2d30e2415251678f0e21823b8c05f0ee145963cd80d0a18f431c14a48c191c22304375516380be0ac401f807290071e1c401516181f60acc19087e0a1f307c406b80e90822434621983648fc3017c87c88870fc20a4c009800721a143e602f878b0f6e43e2875d0eb053120964568824a1a703448698228a2bf0b8c1af50d98032034486c876c8feb221c3fa483d919220f28aec249062d212e414884a8fb31f64068515b80ae0c048acc24904f5455e3ce80d0a08f03442b290470f35455689a843aa2a7042c1af50df848e437a8a8c05f01e6026c03a914f8f0e1e4a8a6c12702bd0b061e982c0a17b01ac85e513f81d244fa8a5c08b0581452615b87e911a5451e1a7843aa28b045422891369037238440d47af8f5e23643d38144a287017c07d81f50442057c8a0d0ef0f9d44fe06b8364a27b04541b2513b90ca20a43cc51398fea221c3cb5137866a0d92884c08f02160c1c8845135919e20ba899c335054944c638f912f8e7a233447088dea25b203c3f4c8bb0fd1430e06890c300e942f619a90bc90eb238443a512b8cce189a894c4c30add41f61aa8436919f234446747a38f46034240cc6ff06da0e0a3f6c7ed20fa0d623c0c7811031449e1b68380a24b1bec1b683d9103223ac465871ea24715240774779820e1de2890c24704f5430606b80dd2181444637f836d2221447e161911d81a243643f7511b91b21fb288cc2450c6e0a6a3eec8c90fb9445e3e7878791921e1a885c0630566442a88ac06101a243b40b35113820a0342888c381213e0f62887c8eb1031443637f8381215e1c7a885c03d00e51e4646d8790a06f1bac39e9037117d442602b80b4a1fb022c031824521fa0b0c3ed910791b61fba875d0eb0fb9441603190fca1cf07cc0e380d1013a1f663cd88d90f1d1de6047804f01691dd642580d10ef21e923b5c7d90fc21dac3ba87831092439a422c79f01a11dc6068879b0f3e1dac3b88783108a439e8738076a2070344249879f2203232442250ff8fc2221c42450fd848a0a5287dc46b0b46126287cc073000a057a87bc05320a943d604a90f38a8603ba878d0ed01a143a687480d0a1df23243d950ed8f6643ae464879ea1d31e84836815e900f1dd440350e78012124a136c8d90f5d0996132826d04d22d12872c061007e03ec871c07321c30344861d0c30f05437e1a0806b07460a923e0c8ad0f81433686687d8a1bb07ec0af50db91b21f623dec8db0f79210646c8840a1b3236c3ce50d78ed643563e58222a1a7430c3e541bd812206f23dac7b5115a1f7a868c15f00e6433e3d790cd91b21e0a865c8db0f510a160498284a0bb025482e50c98eea1f82451c8e11145431e3f080d10eea1e8a142c33d05b909f613e80210509070604881c0a18b091414941c182620702400c35901a22004861c8d90f35430602a80b4a17f01ac1a090bd848e0a9245cc6d50efb1df445c50bb804600d413d48dd91ba1cf285cc11106c542de2ac8522902f02440e0477f8efe205a84fd09f103142d612882530df142461fe9090a16716cc335872c86ff04f412d837ea16302a42955099a1322062857c8cd1017238440550ad8afe162a3bdc8cf0ef620bc21b50ab868e10da854c70909161692853c57f0b1942963898769078e1cc2415d061006d1e063c0882aa14720ac40ac8eb102942861aa903ea13f23ac40450638706203639e90631019230e1b5828d072d21ce46186ea8f8f21cc47587c6a13b1c3c3ae509b91d621ca84cc8eb119521a64758868a12f0fb41f7837905b54256468880ca127095c19f82daa12308dc05481eaa11f0cf416c508d86760b6a845c6a90a454226352857589ea148a2b5c56b01b615d2843c7650e5d4216125824907e1420e1f683f10126092419e82da85ff092417f82d8a10310641f6504388de410a83fc0950a9611bc282507d91b2200283dc3f707e141e606b80db0be941de10b85f49043236441050758ece41ce1fd8744a0e312cc6e044a180da1282837c84720db22b43da506b894641a6320864b0df1419e07080e7006d419639e889120c7234447150618496093437c505f80da152c250505d8a9a141282dc55501dd41662a39057841a17d2399c7690e65220646c8880a0ab019c2688082a0a71c3c39850518a8e15ca827c6790ce61c4437c504d80ce0444041504b822a11441b250498aca2104823c8d910b9411638787150cdd410e04a854b09f941062a284c5094140fe39e843711be2384416503d8d5a40ee1ff8744a0730ff43a2503791d6237281ac68b20670cfc16e5031849e0b62817c73709c21a12816c6fb0e3e187c815c8cd111f2384447502985de409e39e87fd11762392812c6ad0e89408e39b85dd09c21722810c13903751c8637d87070e41407e2c08583006d40761a986d6a0371ce41b8840507ad4066127833b055931be63785ab18cd405e60b85ab181940561a982eea0270a3415b471d8df61c72808c55f1969) (q (ReplayFast.packedGroup 6 0x482e2a284a0a4130e04405882d086d481e32384a8a40b4184140520382c21ed414d52018a8a15b2187c30f061a1d128ffd10f11b947f6395862f0ced47ee2228744a3f3222c3d28783109601dc0048490a35f1a948d751f79076141c24151f58b46059a8f9c88b21a947c68a88844a2ff45fc11151ef843217d28ecd1d9086147b63d68772a3d7009c13d51e9848a436c88d8293058e0e248f3c3cf0861479631784a8a3c70f3c0d251e1a0c20a0a8efc78700ed4776885803d0f51476e3bb8808a3b30d143ad51c388ca124a8d8c0ed0861148629080b8862b1a9c1894311862a1d0c18851af84f6093434f519990ba15928c3c6a50e894606110917fa2a21f3a8bcc7a900e945be3c3807aa2d71a9c18b5165813644e416147ed81160b9412087eca2c31e4c8a8c7ab028944960ff888aa23301cc86790dca0a71d948295111902a202287ec0fd063e00fc172824105861fc43c3807287831cac33b43b987721bc41e050fba1fe124a3cfc06b0f3d034610180d08fdb0c7c3f647d9810e1f62863c063218d43ae03190eaa1cf1c1c89250e581ea439a835c06d20d51dd629b87748ed701943b5507183ea4392160c08b058123ae07f918691d302348b548e7811a4662472c32d2301238e032911891c314e487d48df810e454246dc1f52385236603691b091a301b48d748c983ea45ba463c1f522c122fe29891789177021c8bf48b1864e43f2457c739222122a625f907080ef017c03b407380be01ca03cc05f00f101d602f807480f7017c03d46858e6a1a12343c7350d0d1a0e39a86828d031cd434045c78e6e171a2e1c7370b85069604481a48527018c149409f810e027a051c08701450b0e04582c2834f02240d341a9811206a224ac0650929124e03284928137021c04d44e7811a139a248c065092112660328498892f019424b429780c60a5a14dc06305350a5603182948533018c14c416780c2059a0b0c06102c1058e030816282cb01840b2415f80c2057a272c08d09c913a604684e8813b021c04e40a1810e02821c2c6ff07090e0e37f8382870f1bfc1c343818dfe0e02163c08b058d13ae04684ea8e3f1bec38f43d78e720f5a2e4c7370b91171639b85c487bb1ce41ee43db8e720f6a1ecc73907b11c8e37d8722858b022c16246218dfa188230ec6fd0c39187e37e861e90e72344439489d91a222723f3c8d10fcd22464688890914f238445f485791c2215a3fcc8e10ff11dbe464876e8f5723243d5488b91b24592426c8d9115120d646c884c906720d4419481f906a207a409c83510251ffe41a87fe8fd720d43f5487b911621ea435c88b10d5216e445885a8f93222c3e4446d917611b2450c8bb114d227e45d889e90b322ec42c48939176224a3bbc8eb0eed226647588a0905323ac44c45e39052178a456c82911612226414888890e320a443848659052219241fc829107d221e44388ae8faf221c3eb457d915a15f2442c8ad110921be456886e8fa322b43e8476d91b61db241dc8db10751f4e46d87d28e7b23a439e48c591ce1cf245fc8df0e7921fe472873c90cf238c39e46eb918e1baa41bc8c50dd51dde45f86ea8bc721fc2f1457d90ce15f2236c83708d900663bb80188ee71dcc00c476f8ede00623b6c76d0031475e1e981fd06521032862c06321894376093806121b947360f991cca33b15148ce513380d644ca893c6ff224d42ce38890b2a127024c849508d81264232847c093211d0bfe04982fea08301b482051d5822e414227ec09509f902f604780bc8173023c05c42a580d60a9227fc09509fd140e04a8502855b01ac15642a980d60aa2153c06b054d0aae03582aa85c3024c17042d981260b6216dc09305b50b7604982dca063024c81842df81260b7a81ac0932069128e03684a282db01a40b640b7811e02da05ac08f016902ee04780ba8107019c0415021812240820ddc091037506e604881b8837f02440df44a580da1292253c06d094d417e237905ea09b014c82650f7822643da80cc06b2031474e1a291228fdb1fb416147a98f0a236c3d48144a3a31aa43a251cf8c1211e28e6c089024207140d251cb8c2600da8e4c80f0ffb22ec3fe510b81fa442a8e3c6ad062545361918101086a0d623f7c3fb20491ece35685228f3b07f40318391229903463f887ef1192236c3d9879d01a20582254c06d09514716877882281a3179c068511387ee0fba413c1170add117e443882688af117c3a0845690ab20a442a47bb8f1e23643dd50d7810e03dc175804501351e6e080808d2226435c3cd51c3823e057a8e0c319237f042c1b251bd878a0d928ddc091042646b28dcc26b205946de10480eea23b44741635033812640ca8dac06700a6020a2e0c5c10b7a40da8d9c5510cc91e863d080d0a22714bc88951b18996020a8d7c1190a8a03ba8d6c1192357151c07747d98fb2027a8b4c33906c91eb645687ac8f3f017c068805f0f3e23243d9916902bd46a621a8220a34f022c88a51a58b42167481b51a390821e0a3bac05f011a1dd48bb51a18f7a210a8cfd07f0cc9467603584c30c9e129a8cdc5070add45068a08228a33311ac8b550eba1d60342862c3272189465e2f09036a32b04648c851939086213e46d884ea323024c19980ee8a030254280518f80be03443cd88d90f0601dc00390c6a31b1f2c11450ed81a2) (ReplayFast.packedGroup 6 0x1c0c4d64a25901a449a486ce6f144a24340d08dfda70a27fa6fbc6a50ece1d12512c2e3003a00b451293891bfa09ec6fb4a2581be0b8c069808f012602446fd8a251d6e0bac1b18ec69bfb023c04882e905ca37f29c8c707271f1bec898538d8bf6187a9c5c5dd22614e26171936a903b20749c3c8cf0e3d281e11a815103cd271e270868092d713842e14915938e4e044b58e6f122a06845039385812a024492e5383811e02440f54df7811e024c0488df71d6e0b9c75c4e6f87fa023c048823503d5263e1fe808f01260244188845103d525ae737896b1292263c13188ae9cdf25ac4d980df005a02449c182a5129239bc131898ea7070b8c512c01d005a09ea4b5c9b301be0074016896b07f64e0c1528949131e28941408eb58d5641d2512c08f0126024418c86ab144a09ac737ceb5072239ba9c1c3fb011e024c4a4898f115e096c13583190d5628929c0c0dd005605b29bfc7670ebd18fe31f86f8a3ff21fc3be86d29a031ce4049809107b634048ff48b9917221fa9bec87f112618729bdc31701be034c1b25379803a00b41405377a5621a0a9bac739114d0f5e39c83d6a6e71c1c9b9536590264d929b9c3990e3a1dfe3bf88d6a6e315cc293536f86da418a9b6c03b00ea453c45d5111a2220e62702c1cf038a38129b5c0df01a60d8a9b4c77d10fd4d9e44788a70dc2187a9b2c8d70e3d4d8e19d824f054d4d86867815ea6bf0cd49aa43d7857e237488783d6a6bb095412b86f8a6b71d041bc93598df2095c1f8535781160c7c3d15355848e0a9a9a9c0d70ae14d4629b846b0932464c275534f823215c29a6c12721d94d2e046853911154d26196820510894d1e07e80ff1e394d1610883e703714d0e08a820b01dd4d062288360a67f045499ec20d01dd4cee2a984a6a6730ccc17b933784920b6299ac20b066e111c21853339c5a010c72d53318c424cbe815871ea65b4c5c077809107e14cae28685091bc94ca68978720a64f0d4c81f5325a53e1a0a991c6d526431df44695275a4ea124298fc6a10d4a13f298ec117021237aa98dc5bf09c944e6173809b2272452a98cc04b02894c5e049833d01dd4c56352869aa6270d041525179897a45e2988c11f024e3752987c137102d43b603090eca2f745ec8a5530d85ce4c2e122914aa613183c983c7190df14c1631586a90d5602f2981c31f04820b94161530181da036c153802101054bfe10792fd826205b2974c54b25d143c60fa90f102c94bee10883e7067a10c297cc3e7211d0d9e20182bd07d50d861b380d906c14bde84a882ea5eb10541b983eaa5e702cc0f752f18bf2187a977c7690e894bb609581b8a5d704342b852e988de128a973c6ab0e894b9637f887ea5c721fc3be86d6a5c3043405c52df86d6204c1c052dd810e022c95b52db836607b296cc57f0b214b5e46e88990d094b5643f88a10d0d4b4e40e909510314b46168907aa59f181c34c52cd89ea174a965c1b30ba9235646a871ca59320ec42f52c782aa1642962c60b0c1200da961c57f0ba54b060d992bf8afe175295ec6ef0ba54aee046808b0d0944d689a8438a57305442c652b786a60bc295ac6ad25670fdc3a252b1914221fa957c2d10d354ab639e86d90e394aae46e836d221e0f6a954c3f50e894a9e16883eaa54b0db41ed52a384920b6a950c08d01164a6a94fc8cf11494a76897871ca53717ec343529980c6212488090c9108a003c14a5297811a14ec4455295811e04240775293803e09ea948c7430a4520de31e889f106d4886110922101354a3e1e98412a51b0164140528b8926468c03b5289841a045c8d5528780c2168c470906f02cd4a16021806101ea4a0c46d826d0f1d4a0e0e7809aa5030c8c21a840ca4ff183434c527d864610d43d1845f081949ee07b8511008e027a93cc0f70a22011c3ec5277808212c42499275a34601d292ac04924a938fe71f86371c6949ce02780b6a4e30ce42a486cea4df1ab4294526d8b9a4082935c09b2442088a87ec2010722057a0a3c2b321fa0c9c122803d2216047c3c1878521b6446c86590c5058e0e44457814683af04ac10381d7037149a607c80470a2a027a90dc6a32435499e0dc81bd0272174a932c05309a6020a1e0c4cd0781498e08c8362a39718548e552618b7617d292fc033025a04bc25486518ca2195437c525d8afe1762239c47308e21be288ec08b06520f4c88e525ba19a0a5222ac3370882494a227d25b08aa113c3a2525b86ca0d9c07680b30ae149662a284a28a430c2c2905257847e458c8668292a4ab098c0a1525382320d92919c115246549460e38220a49f14cc445524d80d20854077524b88961d12924c03b09761454923c075248b453c04e52438d4a1a7a920d0a3086d435613690d4a47f181c312523d842a0cdc22083a5086148ee19c8362a4730f4c20751b780d246da91bc337227948d62dd81a8a467111c1b25231843210c2917c3d303fa0692916c441066e0d92915c337043246b282dc21920b548a62328490a44f1a9c18c5225825205b28e9c21500d2474a911c223013a48863c887cca43f1544254446d88da20da82dc34520b548762a884a6a437181c34f5167a2ce159288bd117044548662a884a0a42f177481f5165807603cc8b2521586da0f5a909c515013948461c48430a0ab044c82a520f807601ca906c1cb0289))) (q (ReplayFast.packedGroup 6 0x354246448f93460a34507448d8cda15ca147c0e701aa19ac2b9415ba7fe0f2c2db806d1ab640140358f7500d23aa4804899d13f24ffc072805d079239f4476892102ba056c4ed870f0eca1cb49fb866b1f76250c7fc832101fa0a3c247848d008243624edc5b7133a276c4fc4e7d8566494c7dd4d5b8b6e26744fc80691ab63a9c6df89db00d227e4755806900da3a8425b806b1d0e039c07280d50036009c336925305023a6c2b88e8d1cfa0104232850701fa458c790c785107612026dfc3cb27fd365e4d18a0f051a24d26add3ff079601b44ce859b200216dc4fc893500d601b47b580e50566494c7d749f980da01a40338dcd1ab6166c6df499da7fe01ac38787650ebe26747b884551e8a24bc1e589cd86aa27324cec92f27fe26741e580e501aa0acc15883650e1e16dc3b2872d0036009c7db8f2127d219b4140499d8e1e16dc3b2872d0ebe4ffc0338dc727d211543358d97125e27e41aa828d139a0f1c4ce53ff8b6e414a4edc06900da039c06a857320123a9c80084b70b36276a9fec9f9133a0a3449753fb88664fda9fcc2af1b314bce1ff92f2a7ef039406a8364a7eb0bdc1af53f388324fc61fa845ca7df01ac034842706e60f0a9f6c2b305623c4a9f5c06d00d6181433053e981ce03542b953e78f12211c25a849127cb002403a528183ee4a029f1c321218d4f863b58294a7bf1bcc37b8258a7bb0b8416d93db86e64f0e1fb83ec8f7703e40ff81cb0b7e484c3dd93c2a7b311942578490a7af08fc9eac32f0529477e2b291df10c14f4e297850909ca12049e8c83d10a14f3e83384a2a79b154c25153cb8c1a1a829e4c64f26a94f1e361860d0cb54f1619d82fd06c54f0e09081cb034d4f0638b875ca77f0c9407b8844a77b173440b5139a16a0a920d2c3d305ce4ef40d28005002644e29dec7c30f821fd43ca82c1000e026a9ddc3f90e894ee62df81a8a76f022c0448d8b07ce358a9dac2050662104a89cc31f22714ece0fd812702cd4ec603082030f454ebe23b86f8a75b173c82153ab864e0a6a9d4c13502d94e960838082a747016431553a183d607bc0958816a733153c348847709fd4e2e43f88a10d0140be8178879914221e29c0c89910114bd61fa92f4930f4e0449e8263130d4e0613882671235496e03582a7005a03ba3e3c8cd111e18720e9c5c50f8e074a8d7c7150eb544c6381871ca24316cc2c54f838dce0e1275dc5fb0c3937f638b841d26fd28ae23e861c94531b7c38f4a2784164c5a512c4f50a5128863028dfc93671acc2ff8680931b0ffc35680b3062d247e486891f13661da4387898c936720744d8c769274526b637f8a24935735ec7a684b11e9d2636737873112df16cc3394941912e1fac15b491f81be270440e83fb121a038404a808f01262504338921b0d561b3c18b8319068e096c48f49499e763d4433e8f5a923f037c01682a5123e28a44d9894914560a343598f5a923f26b438f88cd11a6202c3f4912712de2634809891e928320741fd890d012a023c0498f83135626c490d86a70d3e250418b83190d3a17dc1a3825b0d621b54739861e9363251407080df128e1b3c3598fde935726b440e83fb121a038406f8095012626ac7c28fd50e3e233444789b10d9e289c33e8fde93630254047809324361a9c34f8a21063217dc12d861e9357037c01682a5103a0fec48680e11d7626c44d586ce9363037c01682a51d7626c47ef49ab93620254047809324361a9c4d5831706320d1c12d86d525e239ce44888b69363025404986b10d6639cc4d84f8381be00b4152890d145226cc4a48ebb851a3d62739c6a70d3939be3b4872e9bff496c03b49099f0a38b41738f9a903b270440e8909143937f633486249a031c2c2ff9036940f100c3ae49a184ce1882483c769120d266e367875a9227025404885d692131c3c3b4890d120f16dc3984901805a0a9240ec90d103a39bc4838901270a26840d08095011e007404980911d9237fc15f809905d226c44cd91af1d75241e40e9381121a39bc48383710df61ce4047801d012237f42ef81a10e7a34046ff8e73103e0ba41ec8ebb072244847604907a70a242450387070df61ce448689132716241a489c6fb0e72025404980910d4a244c15f871f1d923e0c46685bd114d281e9c28909012a023c4c785dd0a52241a4c7c70712bf1bec39c9130929f1d9c8e848ff8bea1d8240ec90d01be023c0168091270a257c15288ff129e0dc43839381012206847398ec10722207248ac8cd1016206247fca0711fd24361e58915121a27044c7894f1cde23fc3838739270a4e644af49e78706264e40988d70e39263e1fd93a1068e114c220899325ce1ce44c7890113ce177c9c289a093cf1bec9c788a70e0222d436a86b10eb9263e016898e93274e840168347274a279c4c7c98f251a264a4f3c7070e721bec9d486ad0d4e4eac9c291310bc2177c4f353ab8e0e1ce4488890712261c7c2fd88cd11a6223c3be861d0dae144c9c753a987f64e9e047801d012600b41408318a74b4e8422993a387f64b9a9d0c3fb273f023c049831706221aac9bc539d8c3e4e6e449880ea733177c9c7539786d60e0a4c9c3fb124f023c04881ec921b0f2c48a890d124e264a9cac08f012225ce0a881ec924f249c38389732727098c9c4c36b22193ade84a9126903b20741ec49ad8e0e) (q (ReplayFast.packedGroup 6 0x1e0c0028072925f168c47bc2b3125d112e0368067089623dc6a48d4d095e351a47bc44b11ee12c425b8e6091ef23dc072806d00d2019c72c819708a2494a47bc06d11ee368c73384bf1cc9368e25b84b51cd523de03680671e163522225c8f71cbe3dc422593f691ef01b403388f71f92367c6d184af1b393f260368fc91f9e12f47e14fc9896212dc7e44f7180da3dc47fc84b7096a3f5a7fccfcf097e3f3247bcd4f11ee114c9fb48f78e8a060c47b93f69fcf12dc7fc48f789564fa40338441201223dc6ac84b307963a848004d5980d2019c6ac8f058b4627ca47bc53d00d601a402e84b5096e3c147b78ea51fce03ec2d188f71ae1402625593e900da401479883cb1d414016036806900ce36f46aa859913e5400625b8dc89ff312d48054fe5848a431a7ddd39b0c413ede19391049f5f0ac492b4f75868e0acc48b4f7180da019c6cf8da3096636827b4c2af27c53cd60fa82289b634d949cb4d6f8a62019c02e8f351b0e022c193888b0f1e3da433c80e701aa019c014801b0d521aac31180b909fe35bc6a08db105d2143404f4f3581ca009c79a82db1ed31a8c33c4f358d5619e2780c0e501aa0d8a754c1b306e60fb26dbc71727dd264e4c988189b5b3bfc25a8f009a9f353c79a8db71b5a12ac07380d500ce3da46ce84ad1d513dae135897e9ed336dc0c58d4e9b5b12d425580e701aa01b42b9818b1b5936de79a8db7096e3da26dbcdb71e693da625884b50956039c06a85731fe93cd67b48d4f1e6a12ac07380d500da062c3968dd09ed3353c79a806d00ce062c6cf4f3581ce038c0368f35200a24ae495858a9ecb1b7c1c14f3582b63cd450c4f45919a202c9cb4f4187223f8a79ac5ab13e50a3e036806b1ed20a3c7b34f31a00612fc8034d4f80da353c72f893d1cc9397e25593e89a9f353c25593e9096212d472f4f0f8e3a3c363bb88ca9e1735342598d4a9d5f166c4f94d4f80ce353c07380e325b217d2755c847220241b4422800d02c13aa62b98da09b9b18143134d85a7f236126dbc0e701c6019c2c5857f0bea37342578db69d4f19e433b86050c553a8607280d50cf21aac1b14e878112439273cc84f0fb539be2fc861c9c030cb48c1466390160e1a32fc6630dda197a6e8c5731b5b3f346c1c4b11f8d27260e789c89af335e475781cb1c0d35e60e781c51c0135d6136815e9ae713d434c4d7187220cb48784d5b8d5a02cc2954d5188d6139250fc1fb269927e646689e390160e024edc26b224d245648a872293ab0e4487449cd84e218824e4d1610139269e3968d9e933b005c003928a93331c3c843415b8b6e056a4b6c04100ea120c41d8784927b01b449e84b50976397249ec06d00ce35242568d468e5b12d425d8fc2891f1c4c1e38e6e891b1c3c396415b891a056c829870f07960f243b2872d126a01b4035801b004e24f44b684b51ed2123c15882811e6125b607280d500d6019c00d80271b06123c1408998927b039406a806b00ce006c013896d050224f46c189999aea0abc4ce496d81ca0354035848f0cda27241b283551e8524f607280d500d6006c0138281127a3c3c15a89da927b039406a82b105660d9478f448d926a1234490c3cb20a51236246891b8e260f243b28730891b056c2ac806d00ce006c013848d12da136c336866b0502246c490893d04d60354072836500da01a478c8e7b0b364ff24cac36b241125b6246815b01ca035403680670036009c4b6828113be12cc25f8d71055e0d946c8498b86aa10ea4b6c06d00ce123c4548999051a278c38893ea891f199c247494388ca49da246c15b0ab21c6c07280d500da01ac03480670036009c24684db0cda0a041b28917128635446bc859b1399250e48b8531051e01ac03480ff128639e42cd85af10de4f9a4a1c06b00d20ad401f8e8100ea166c3c4886f0b5d245e036806b00ce35fc78582b51e7d12360ad89df051f01b40358067096612fc6bf415b8b6e4ffc0ad870f1b7e1d9439683c9122e24d4147848d01ce038c495c57f0be9123600d80270e1e1d94396848d0502448407380e501aa0d942b9806b00ce360478682b51e81123607280d500da01ac033848d0cda36047b38365096e3d041aa89c8851f123c333801b004e0a0407280d500da01a41b2892b05620acc78c8e7b1e3a166c14793fc92570354072836500ce006c0138281125635ac6b9828f127b24f4146835513a924f61aa89949257019c1578d93051e246c1358921934e0a3450f491b92da0a344c54917a7fe0f240ad870f0b6e1d943968dbf01ca0354033801b004e24ac255866d0cd60d941408e87122e27e415782b11b29245e07380d500d2019c490891b128624f41b58d5b0ae23a6c48b8d591ba20e443ac8dac9d374bc44c3d39b0701245e2838921127a0394071806d00d200fc4c38079122e1e14356883b1d363a7c1c88fe5256610c274dc5f90c6e1b4c45a888f0c3a3a3623284809d0f006c013828101aa03941b284ab01ce01b403580671b063dbc7b48f0f1e8615c401f80fd1eca141c03a8e7d88ca3c824fcc0671aea3cd415989f89ba301b40338dd10c6e36f26adc06d00d23a947ff83910c6e3f9c3ac900c9257039c07280d500da01ac03383650ae637147b78fff1f6a0acc49584b11fe927e6072801b004e494c24682811e3d276e1b28f42933b0d946ca448d81ce) (ReplayFast.packedGroup 6 0x245c46a84e30322048c14784ab00ce397c6ab8d5303ea1cac7508f0127ee3a9c1718433060e35040218d43839e03d49104cf9a0de1262497c06b00ce35146be49179cbe048c25a84b1051e2354271819100d6245c4978f6299ef12c47fb492f896212d47fb81f501f612ac25884b5023e01743958e671f4a442c15983210f061e1c476884504da12244644917896201b46d6444b8b46112c3cb48d5851e21ae09e859289c7048c03384e31cbe35923d4c4ad1b391e5e101857b8b460582271c123096212d472f8fc6824712ac07380d500da24bc091872d0ae63f32206c2eb0135048e091892f00da397c0c8840c88f70d4c21d446d9fe212ec801440d9cb212fc25e8fea83c70804700414783c61d12091c92f051e01b40918ef9028e3bd42068f0106163982206c06d00d239d408f806b1dd600f470380f3081a11b43c9809b05c6350c77287a922c511b6206806d00d239d408f803d22a110360368e0701e601a473a811f00d63bac01e80e501c6035401281c31af206e41e7847b1dfa0804196839121fa460c3db82b108be3b94206843306be0b8c17b846d1de111ee01280e303720f3c07280d500da11049a28ef122be11b6035806d1dd6091419380f3010e01748a587f10fea1dbc3cb88bb08f63bfa0a3c28f00da01a40918e75023e01ac775892f01c6009488583210f06446c13690fd1dfa051c0e1846d1c0e35e49a281b91de20f3c986446d851e24bc091806d1df2051c0e180691cea047c09e806b1dd6442c3c1826d21fa3bf43c588070f0a1f4c86d8321056603f401e84ab01aa006c05a80b705c61ab41ac84331e0601ac0368eeb00ce01a42368ee506023bc40cb91fd220911b617180e501c608fc92b8275052a0e2430c862f086219bc1fb838f8eca1d120a3c06d00d239d408f806b23ba3baa091c28f125e00f4036806b00d2397c0a3838f08da032c0fa81f71d263a1474e8e8b097e442c1598e9f1d461e0c3c2872b21b6432c0a2801302460a4c9b98a1888db24bc14780fb007a01b4035806904461f3c3c387ab08da442c1ca8e8488db01b40348e8b072b047c0a2438f9aaa12ac147892f028e0e5425f838f023e4fec236438f80da01a474f838f1d4511b607d803d03ea46021cac1471cbe24bc147806d00d601a47e68f671d3a047c9fb843308823d048a1438f8e56399a0a3ce5f125e0a3c07d80e301aa01b40358069004a006c0e181cf038a051c7b38e9d1c6e3b7c0fa80b503720b8c1e7838f22120bec7978f8b22c608fc193917a871f009407181b9079e01a40368e9d00d63d9c7d5891722160acc8c187831fc6446c9a2930b1f15051e497806d00d212ec74b892f097601b40358f6103ea0a3c08f81c3004a24bc25d886b097e07140e780fb007a01b4255805d11aa33e467b8e251c7638e43958e671c36245c88582b3118e460c3c18785072a0e3c718826d268a232470a808b028e3f3c445857b09c6180423648d5925e0a3c06a801b016e02d435688d51cc2355246acd61122e038c01281bb03720f3c25d806d0b9e3fbc29988f911a9358648b80e3004a07d40dc83cf01f601b46b0855d11a93586045808d1f123ea41f382b323063f8248bc06d004a0c8419683271f3e4d147be48d581aa006c05a82e303ea047c07d803d00da0174445915721d21e0c88380732216245c1448fd722963df2435c1c500da3b722d2c7050b4a21ac46a4d55851e04f403480670329245e7ba806d122e0ac478c4d43803647aa497c06700da01a46aa828f1b3e24bc7da8d6703ea047c0b090ef0f9e12ac9f48dbb0206088c0e181cf1a86040c033806d00d235540fa811f02c241b40358d7f01aa017400d80b505c635846c482fb0aba364447c83210f413586081806700da01a46aa81f5023e058487787cf0f62441c0358d7f01c60094193824522960f3c11181b9038a35827e4c1cf1f913f5e06a801b060202d27e7c08b048a1db27e4c0f501393ed603680671ee206446de4f71827a3c2e2d485929d23010c9064e65828a398e3d587be8f77012c3dd4e55839e488a721c069032d3606377858c9393010c07a89c8925f12ac07380d50ae624ba6b4c62513d31bcc2c8492f80ce01b40348d55125e36f42db806700da36ec147813d0956354c2af89e90b221bbc379857f0cf2039c036806b0052422c28286770d821992497c5990b56056c50c428f8956039c06a8573051e01b4033892f1b3e35966ce84ad1b4124be147892e9aaf01b40338d651ad212b46b34d5380da019c6e08db9095a3722497ce55125d35162568d809a8335142568d409a97363c2568d92927b01a40338d53095a355a497c067127a352a147ce5f1c8612ec497828f00da3f340c58e649cbb0e444634e5583160a3a727c2eb013d390e036892f1f860a3c0c58e5c9ba318143124d4f91a61c8a497c4b50956039c06a806d1ba2353c255828f0962390c035818b1c9e398c3958e67125e3952721c0691d22062c7214ea5906610da735c847110a17b2733cea11cc34fdc229c4532495368e15f901a9ab30fe40dd48f790260e1a225c7b9111217b2147cd4f0896397c14790051ab240142cb89f2851f01b40348da3051e398425f8e9d1f56166447b4e6180da39667ff84bb1fd9368e0358069096e12d47b78ea5125e3ed26a6c71f1a9342bc1c14d4781fa0acc190888b21da)))) (q (q (ReplayFast.packedGroup 6 0x4a0e46787229ecb229c43388cd212a3d9438f526b8cce181493552778bf24df26e8c6671ba149ce45188b50da549b62fd8edca4d71c4432d525fa12a0e1a92bc8090701492e33188cca4934bdc21d5223870e425443b522180460a02909c20708b9483601380e505c1439e3b390e6a413122c31d51fd849218aa8f8c5590a5547ae332865d0cd612828efc0e5006d3d167a287209a93352439051dda26a1c828c0c2790c5545ee84a8382a2a3081c077514d90ce42549cb50f180c243c288ec35525c5442e1998364a11b1bf48465105849e0cec17050e78ec21d7c38a8e1aa1cb1c3c3af509d840e08ea4eac06113a9423639a908ca1271ce4955508d8bf64b525dcc7390e6a2ee20e9c5df03a5421e07f91de834b0c8c0d2508181ea49aa818c21702d940360fe911c881b0404206500981fe4f9a802c46727a5400604393be9ff3018c9a445ed8a6617b27f7c203250d3f9e194928e9fc7154c92f477581fe1dd2236c55908d9354e3538d529d2304847484e4f808a393a7e7c0631f9d3f860ff93b89faf03e49094fc9823248027dac33726853ea602192829f3f03e492442c186520b02474c53b11d1239e29b88e691c70cac47148e180ca238246fc03b11bd3a4e1288e929acb14bc6b24d55866a35527c5c21311a93e260218fc89efb0ce482549078796241a290c10d0a41236e03088da91b3044446c48bb81e622ea7bac3f521013a7e3b38e9e9ed31a8c9674d8b8426362a6a2c6431a890bfe19e82fe891b1d942464f67809e4e927b1c21324d93d8634990929e831d9484e4f31867640c2797c5e113d53c0e96c85009e0318dc70a4eff8366175a77ec1b31df3175437b83f09de3022404592a49dd7155419f80ee8d0b04f42c84519930214643424ee58dfe1ce443f4ea38de20faa4f8c27105e51fde3fb89670d4625a23fbc6ab0d4e288a342c0870116285435386a312c6283413882f30ff61fdc84a909b0d0a164448cc13d070d1a16044808d0aee15fc2e489fc8a331a1428c891925422834355896293a7199c397865d06820e8c314892d848e0a9248cc73510b31bfc95845198e6a1bfc046808b25ae0234043808b204e0bc4368887f10b21462342c6ff0e7e0234043808b12321a8c35586a913e2255c39a92b10d0a26cc34386b114221b9c38a875d125a272e81382f0925b100c1a989cb07ae3a8a48cc9190dfe1cfc043808b13de1ab4352896714461cd449682f106a6274c958873501120234045868513661a1c3588a110dce237438a910f0eba0f6c20c89c2925b1cd481349199dca246435386ad13e24a842fd88a511223b744964ee58116021c13882f30ff642543ff86ff07021b9439e491992ae1a944b492a10bf622944488edd12313b7e1b983ba9dbb09ac30f4ea3883226da750c4190eb93a7e20e93c09d3b099c9784e99866a0aaa74bc031003e0a02749c39f05513a1612382a89ceb4a7c38e4e678c0e1a8c3134e5fa63e1a6a72cc6d726421c8a72ac0fd1c2938e637b83be9c6f433c03a449588ca1252718c2e52299386e2a7833f0d2a1b3a70ac99d27c1381e12293aa9b973f547ef867d1f0911b625a846c9b8f04441b24dab87e20bdc84148a99b5637244548dce9b573f9c7984da99ce61b526c5c1392779362602784d12749361e11f832d052535fe08392729af3092413f4d6f84264bb26b3c611006d3596233850909c9358e32393cc9ac3093c8464d5f8272174440b4d5784220e9497e4d558c920aaa1dbc6a50c2613cc34c43af812a01a41db83af216a1be423b80369aa70b441894d4b846a0ff43b3845a9a8b1bb437990b51a830cd415347d38fa61f6a49ec481259215923e3c7030bf21f1a497c36b206d1f1e3e3871e91f718dc9ea428fa25e1c8a091c28f0246397c47d440d839e103248bc78300e523ee034893d096212d474c48f583b202da479c5d50a0923c611f8f6891df1dec39148d58b9e06ea271c04301ea395217fc3df05fd11160fa810121d90a3e72f8123122e24bc0338d451a960c8446a84e30322355c0808d530e5607d4147811f095601746b38d411abe111425682291aaa022c0018d871ade456c7534445925e0c840c88d57020207d408f80e300ce009422290fd07221edc877845f0f9e4a0411083cf038607140dc8d62888b019c6d9804b08ca354c39581911aae07d4497811f095601746d588f5078a111433c86770c0a35841108d5500ce36ac676808911f64edc47888ef21ce23ca6b0c0d50036070c05a830f260923d60fa811f00ce017447a8d55044235fc6b28d8b1f9e455a6afc067122e35140918d4b11aa138c0c88d57086a357c29f85310a7a372c6b08daa9abf019c48b8d450246352c46a84e30322355c21a84331ace35044978321020207d414780e301aa0174012801b1af212b46d48d890446070c0e280b51abe0b8c0dc9345079e361c1228dada2961fd49ab4d8983ea047c033805d0f9e3554877808b0112236c6c38d5f1afb0e2497d4d798322355c21a892f064204040fa811f00ce01746d98dab08ca012c6be91571f9e362c6bc8d7f80ce00940e181c5268a358a6bec35511d935e608f91f09acf048c48b892f00ce35146a5832111aa138c0c88d57020207d4147811f00ba021c0e78d5504453596033853f0a7a372c6b0c7591b8d35563e787cb21de222c24481609a8b) (q (ReplayFast.packedGroup 6 0x1aa4a6587670eca2e5450e8a19185a320c1a993ef06d618ac1c1825b101e1ff43be82f5203a025c8f851df87f21bbc37b91df29d21d8a8efd1df0dde53b46a484032827530ca094c07a9922d349938c06a42f32cc5c98ccf19020d4c39b9216a8271bfc6688b951906528c39b9326a3bf532c3b294129a930fe46a4857f270a4b040d9858b0b2217c42ec94c10b5204f40a6815523be13fc01a948d06d24d6c4f350978ece106484b83ef29cf0cfc3ae535b8e0a1c1c60b51df83660fe4a6584f10e921d449ad91df212d35266a4949ea53b0dcc213871729220f0a6a4cd4907f215dc8bf94e523fa4a74994c5a929514a7694e9328a3fb1bdc37783eb07da084c2fa80ed0aaa47f4a6bc73f0eb94a7639a86ff080608643ac84190bea535c296855129ce4dcc38394eb03ea4a7438e9489119a232c46b880b1182205441983810bfe0e5c21b828702024bf450888f0a9cb1bdc37983f90d52532c315875121060fac10991fd296b03b42fa517f8dee1bbc1fc842707d635841e18edf030252a26a4c3f929ca45fc2c585a929e24ca439a8591027a162c2d494b529ce3524a6454f186e64c14213871729df0fac7b086f8a2ff52a437794ed07f253bc37994e5038616a4994873529ae1c1c38e88cd10160dac37f89e7253a0e04a44825b009218ac39f875f08064dcca75877b03ea047c080917ea9df1bdc982842729d30fac19f94e8a9db1d9c20c875ea047237484d9022a6531bfc6598ccf18561cdc2ee9328a9d71c1c8ee94892539535e60f94c918222d34a6b8c06a9d31bdc377875f07d61cfc8fe54e78dfe1b7c1b594c92539539638d94138d520fe40a894df0b22504c37986f70b02160c3158625210602449ea908b0a52043490580af0ae600dc2a4824725fa19da9eac6a902a2164437986250c5616042c994cb0ece4f5428292ff01b6150c932852b28230764a0854e386f2182c37c54e18ed242caa6fc15129bb16d42c954db846e1172a2dc15128b553662bb86e92699535e39a86ff11ba426c1a994b5207e15dc37b84032046067c1f65461882a51829f7c6f30c1618249f78590a9ab098c1c054d38aee162aa68c6610cba533e2a984a0a99b1aa451054cb8d524eea9a6d34d0b21532660f85dd1821531e830827aa98b0fe43fd882f086e10ec201821d07d607bc15e809705e1530e2db94a8a7ab0dcc982941f0a9e4f5423a8504a9830dcc21383eca97f0af4a5ec373084e0faaa5dc263286952e6383941ca96f1ac436a54538a9e50f63b2943ca1cf0fd4873876728a552d62c8858b027a16a48bd54b386a609c44ca517ba2f61b6437289e693c740b446686e713c552c636f8986a95f015405a54ad8ff22332a55c13d0b52492e9258722a95305442c954a7a7364bc2a52c27104d62aaaa51ccd10bba32d2a50d0951f05527e0a88590a93b1c64a4dc6110df15266138826b1561525e02a810b0169525666885df1521524e5e985dd17c152466b083eaa9071bcc3779482a91f07742c8548d87e20fb419e82daa917294c2ef8be0a2f71bec8bd548998d217746395487995e1774665548584e22aa2a19c6f32865520e1508664a9031bec94e547f8dea0faaa3ec685070951ee815871ca8f304f49cb517ba83a219c36f917aa8ef098c59354758b562f62a39c26715814e769ce838688470dcc21183eaa8e32a442f08cb4a8df31a42f08a6ca8db178451b546b995e1784545546997a6178452954678afe519602c8590a8c71bfc96f51fda3fa0b6aa30c3c51dbd1dee3bd871ea8bf0dcc1f9532fa65e3aeaa1fc347287d51761358994954309c41358aa0a8b708d40f751fd8c1647f2a2cc81328b13c3e1b58f0ea8b31b7c1c05457821202d2a2acde70b4637baa29c4191d4551460109132a897122c2d5944aa89f06d421585d50dde1d7aa25d44b0e39513641488caa897234c44f863aa89317e4381902ca88f0dac3858776a157100c8555445a7360e1aa21c09705e9510661694371729502ea05872093f30dac4fc871ca87f087421d543d8e1e1d6aa1dc7030e3d50e602b80bca86f09c4a1ac36b07013bf61fc8efca75f11d49d748f791ee1cf2a19c6b10cb54b7e96f873ca863153c077542f87ea0dcc20a83eca85b1bbc2ea542b80ae02daa14c34706254e069c08686a84f161c0db85d4a84b09ac97854238de23dd2a10c54309fd507e21387170ebd507637f929ca8370dcc984541988de152c27f4ea39d461d7aa0bd07b282b0fac10881baa827048c4ef5411879a0652a07c7350bf65036832861ea8170dac4fc538b8e6a17ec9c554098a86162c2c094078afe1412a02c5430ae5500e3888664a803036c28253fd90320e0c1b58bfaa7f71b9c34353f9a03e162a9f7c14d006d4f9e8578722a7c314142a1852aa7ab153c3a393af0a094f4e0198504a5df0fec97753bf8df61bf45fa53bd8b5633029dcc40523b94ede3b290e4a7573a9c31653a586660b82964c0e901d64b229b7c19f25494d5e0f6934d827a0e0a9a4c403072d4d0e2b480eea2ab455438e531f913222ca986c22d01dd4c162139304a6171d9c3ad53058e2e1d8a97ec7150c0a199296bc7390dfe4dba96ac54f067e4b22967c7150cc94b2617080350a0939d63818e7513654ac61b591db272d4aae107813103754a7e12d862aa51f045c2b9528793f21c8a873c41921cd) (ReplayFast.packedGroup 6 0x2b02ac8cf3d27da3632ac7c12d025e1be2ac6c6670e221982ac5c58d032207ba986c233261956260f5818503d956161e483baab070db41b58bf8ab030914806557d8abe4b8aa93cb2d051a3392a51c0a703d53be62c385d4998f10144ca402987fe181c35382d10d3600a40d98ef90eb20fba014c6070d4e0b4434d869f0a9e561427e84752b0618ac014957d012a137c1ff86c12a4e56040538369062e0d1c08a825b0e8a07ac0f78765033e04f4a518cd117e20e1440788090fd2426c2e48579183a2c6c8098cc6ab0f0d5445c5585aaf2181c35382d10d3e025434d83ff016646044c684f306320ce413b836501aa045401b81af03d5560e16883ff297955f6353860705a21a7c34d854f09fa55e438d86250052410c35883ff2afa03640538317068e4d3c6e386c10cee13542d493230e4556061f5957f8eaa1be2abec6070d4e0b4434d869f0a9e02541ff95278d9203bc2159526aaf31a9c83a552783560fba9cec2712739539e2bb9526a92317ec5155423857a508aa30c5810b15508e26f8686a6b31774a5c529d8e321972904c26720293c363599208980f099c6d449f987f210ac0d583ec934311f44d049e78852539c1f54879980e530c4fc8ce32af227e460388790dee530c6718373184e1c1c1b48beb0d0a279a43ccc0713f22e3ca6183f910f2309ca30929d0e2e109ca6f8c7d29220d4c0c083610cf23ef243cc9f9180e4d646658cbd0af2530c671870517d6338439a8b8f06d6279c38e8f0d027a233c66f871510f2508c63e5579997a16aca6f8c96aa4f04f42c65473833e408a8edc7070e3d21e63b391da8b8f1a0443c85c6a3b70fe420c909729da549c3ae49f993f21bdca4f4cc18bba32ca4fcd47323b62e4c13894c319ce55e46608705185627e49de94df1935408e39a85dd204552c6a58861ea3b7476ca3985fb2afa2df438291b9155555f6a39827123b617ecabc935b2059359e3078d66a3b7530c9ac8cd128e617ec39a8cc30af255e48ed5473a8e655f45ec85ab29be2f2aa39cbef2afa2d0c5ec870528e555f6a618bf0aaf7353c30f557987f2109c94e871702a252440c08592a6b306cc1fc83ed0afe4b043ab9358aaef426c2e355758ff220b2ab9d13b0ac9353e4498d4ea05740ac3914dad863e36b2a39d4732add3c3e3838f0ea8830af43588682a3b71bf461691db288155c637e828eaadf1c74815d02b27195456a8a8808a9b7536c077556d8a8e17d2ab5c57f2aa955a6a3b9434aacf06acaaf547384e251caa48c37329223b7a6d4c3551b524e32ab2c897111e20cc45a84372ac7548c36a55619616177458e555f8eca4394a9d85f4a3b71c341b591daaabb02bc0f7555b91224bc2a42c26b290921ce1b5870d10e554d61389534aab3067c0f4555786aa1b52aaac1510b6e1632aa8c5fb0d0552361359550a6b34d64a46555384c62cba398c3c90e61272e1a989caaaa350d49cd938caa9f1cdc39a8b8a930f261c9c6554d90ce4254448954b87021b9c30f5549aa5e10daaa3ce730dad55161a99543a64e52de4538403116a52dc7a04cd58e6e1cd466a55418bfe2e5aa9fc5ff0e161acca9ec28d0c7954ee3b28f410aaa4392a9cc54d0be954de2a793af0a094d0e2b39342a4bb06cc92e553586d63a6aa99c4730951503e37e940eaa6316e4336848caa5f1df441849d38c0a274aa96c5e5287954ae076833f11fd54a61aa8e58aa4f06aca92c5550be923fe3b388feaa471ac4a90c4031e81547e1aa8b5ca16f137c85b5321a6421b5aa8ec35306a22bb2a8dc3510da954661a88e58aa2f432c4215515a1361712655c7370e6a32aaa89c35515515446358943caa1f0d4c36a48b3905222caa86d50d16ca0d54555550d86a60d44577550b8cd2197284bc419212d54262a684feaa0f098c592550586d6418a6a4c2491a91540e3028628aa0307a40f681090171518697a8d610e2e5182a7fc7370e6a333a983c605260d4c961a9877aa2634c9438f4f0d8df61c0c2ff8f0d226153f6057852aa9f71aa401180af242d53e61a882eea9ef0dac3838396a9eb0d3c21b5371811e025406980e126e153cea0983eaa163045c85854e58b6e1232603d4c3180d514e0a68590a3e314048bfc54d28a5301e8ef91f122fe301c9948be729c953c62ff86b30d055396a498bf126b652025f3c7370e6a2f9a5d1c7070e0a2e8aa21d4430a5547c6a4f86a922fe0fe437986f729ca47c2a75c351158153a637d828ea9970fb41f7809328255316048809307dd52262aa9056a8470d4ca62541386f20dec01b5411865a3eba84bc3ef07da024c3789096a0c71bfc83153efa84653b29f0c41908b5308e39b873518454ab646b92aca7ab1c8c46792870dca219a8f8c62b23e2420a90bd3e10a5147c6354858129be47c4282908b0a5247f60868572a3e305442c992ff29961d9437986a90c4a18ac37794ed01b64f5493294110a5145fe1fc8373084e1c5ca6083eb035647c416d917f26b947c6213837307d603b419f85f52609301e60391df8afe527a8a6c353086d301e603949e9a930ccc16d4c07980e0fe48fe8419080653946a49412980f35241fc91df0b2253c409e815523e2164409e94f10dfe301c9db8cd1185a528c39b914c980f1bfc2018419242e1cd4603836b0706204c405873d105a522421b8353170a17745bc51f19a92))) (q (ReplayFast.packedGroup 6 0x96c18d54798b7e3b029f5c6371fa139561908e54a5fb0b541648878a1e7081c048811721e54abe10381b8a54f119c0268772a2e7017c8b9529fa16a0aa2923c03d0242071407d81a72bce01d2749ce93095254cc01a83a9055147d610185992b8546e629e93d8a35714c42cd93d8a2f3044c03382192355430e049833b01dd3efe29b846b09213ece09081f3034d3eae25e8511248d3d7616e82d904ae1a62782c1311f153bd601e91789d17112421f87449b6f080c8fa4d9788ca12bc2404d0b8c0e1a6a50cc0fd00ed284e1358e9a941f04f496c4a0b8d5628824f9c60d1d5d277e0d989cf87f20fb24dec53f047e43ea4d1c69509fd25fea3c858e92c30db41ec439786e20e5a49ac5b5215923e639c836d0eed1986405873906da53643bb46319af618dc6cf401b803624d22cfc5a31191056e1b88405072d038eaa8825b057a0c4a02ec7192bca1bd41e1401b81c625fc09189df003628642cf815b0cd2282c135805d142617ec9c691b9112e1c1c40989a3224e36dc4de405d81c61b0402e459f8e2a038a1c6c3f7254d056e00d8a1912fe038c036806b0cc24fac2fb8a0b04d623e4abd401b8246277c4bf80e300da01a400d802702b60e343358a0b050209ac73f8f051e650e36302806d00d65632071c0e31432283c09189df12fe54c450585f904d63b7444b8813224e26f46db94351345038e507805d0d621c0c38f88d30efa038caab89ce81c7017407380e50d9e283c381871f11a6227c35888cd1016038c6cb863d0bf2282c351876712fe0e3495489bc871b56ac83a896081c736dc4de897f2b5655e44b0405d9dea017407380e300d61bec38d8e8b141e1c0c38f88cd11a6232c44f88151d3e1d9c4d18d971f561acc509838d072e0da41b889bd08323dd447f8f5d0ec2173c7b48670871b1acc509805d1d3e268c4f9957901ca0354036806b00d20d8c4b083511e7e3a0468586310b3e0e344604fab9d3e365c4d18767141e039c07280e300d6009c7bd863d0ce217dc37385ff072e284c2018f690d461d7447f87610d361bc42e78f7520ea0b627b5c6ab13d218aa7a4ceaf05a251fa757c6a7255d3a2e09189df00d601b432f8669141601749678e9f0bee268c383961c80bb01ac036805d25fa4b3c505865f0246277c3358a1911f2587c7b589a291f31bcc2d4858a80bb273c1aa80d501ca0d9447c80e701c6283c7df8e8b1b2e3abc50c86770e061c7c46988d70efa20cc02e85a90e2e10dc201892b0ec53a2e7458ef594323abea96815a9d17283c06a80e506ca01ac4e783551e921acc509806d1e7e01a47408eaf139e283c381871f11a61df43f4812313be0354072836506aa23e4b108a0b0c0e1a8c02e929f056d017609183551f7e01b4034806700ba0a2cb118fad1f2a36447458fb3099a064435c8fab1dea3e8c07f81f50082430ab11c6370da93efe036806b1f7e3ec431b8f46ac431c6c03680670c3219c4a94855909ad587e4e7835501aa03941b286190e3601ac1c4961f142658846cb86711e8d5886036806b0c1a4b3ab0fc7070bf658768dc897e9ed701b403580690e323dac33286f50786100c39188d71d3e20cc83e89ce9ed71b0450985fb1ed655eab0dc6592b451036021840c9fcf07f47f353e18ece4f82b0cc0b324dd585e3569180a5ab1a5496a56158d5218aa6a9c3f71aa5393e07b8e4e944b1a945124fc989863f227d4c0f51f5143963b290e4a77f1bfc9df492f8dfe24ba680c7351a01584e39b85c0a1f30cc487c4d7180c635c2874c06121d149f60fb927c889f043422751e9864e47a2068c06101a13aae0308eaa93a71c444e950fb8c6e43ec47d561183ea570a93ac4bb008201d2804c7df0f1201cc00382949193402425a906d119200540029274a493492440c560f8dfa229a9b3c6fd26cd58361ae835b01dd582e2ee8866ac13100c83e50e58e1e1d6c1a290e4ac0f1e9445686beac0b1c54366875cac070d54990d3210e3d17160d085c4ac03045c89155ff8bbe229aafec75d067e279c1f78137037544d689a871eabf713b42e955f986724cfaafbc421083e03ba9f0c3f527c157d618d831906b60b82af9c69b1e621992af8d5c906c557be04780950a5104ee37786f1027557b608380b8abd7182431241a581ee0692af4c6f50dda0ef2af3c7bd0f09195e32b86f8abcb1c6433055e38afe160c40b55e1825e07b2aefc1b1029207b2aeec377102d576e10581e6abb300dc0d794caabaf0afc17755b584c656d2aeac2e5086d574e2c08590aba3313c2ee8c42ab9f024404983f0ab9b1d040f755cb84320fb277cc1b11df1572619983390d353f5e0238fd6ab8f084440b529380624a4aae2c50d1d0d570e08f8160ab830cf417055bf8cfa0b0aadec47509f956ee379862aab730d0415355b78b46287aadad4f525ee449a7d2c4f10a45364e6c98fa509623eaaad8c587036256c4ad9d5090bb156c62e985d509fe06c483341ad835a1752ac8c7192b421be29f6c03d00e935b6ac88d6d27da3c22ad7c34f05d956b613182b6ab57098c89355a9826a1be2ad3c3bb2b430dd4ad35591ab425642ad3c377006d56962a3856cab470d0c1534d4780c6351aad0c2b5055e35eaacfcda51f3656761598f58ab37407c01b814d0b1956660f781ed045a205aacbc0b30a4d565637b83baa1271bfc849559386aa) (q (ReplayFast.packedGroup 6 0xc48b5775a1ee37c2bb9c2af056637c46ec8d3f0da243dc6f557718c6e14fc88087dd0926005c47d576f9bda5db60c98de0aed7041419782b32ed312d47805767855e0b9445857658a6e14c46f48deb012a45e2bb1c5cf20fd37fe001800f1bfd5d863238df0aebf417c6f45183a306374abaec3f903dd5d6eba98de0aeb34d8c6ee57579bc25d560be81811a7e12dc6f6575382f2375c0f992ff1ba95d460be8de0ae9f18dc232853f09315d369698960ae970f7c1ff908e8c7f191431f52f787fe029c0f74ff5a9ea4bdca6a4dc582a24bb26dacdc51b6a12d47fa4dc5895a12c46e257478e6a5d1aba4c0fb04415cd61fb9734ae8f1cdc39c8c529cd35d1c73485111bd55d1e28a85091bd15d162a9961b0cb200d4254574383ea166c0b25721823e43a23eac08b2e411eb63d687d4a6db03cc9b6574190be213c273573f8aa612a2b9ed36326be0c62b9dd0ed1d565ce600a8490ae6f3ca47ac82b11b495cd683d821107d55cce09b81b8ae632adc5508af0ae5f12d42568db8ae5b096c47b572b8e721cd44e25099812a024c04883f30dee1762390c7212132406ab94c2bf012a023c04980910132385c6fd84e103422712b93c08f0122596a4f6c9ed0bba27fab92c08f012645aab91c08f01261cfc3a08318ae430ca4874571f87ea573a9c5c6fd27155c7601784a8a797025404993caae370fec1fa881cae331aa4af7571786e6573ab8ac09301220dcc83d571381be037440e8430a8bf024c048842728bd5c460e38222ae1f4404249570d81260244b85511381260244889570b87ea0fba8d0c8e123423f82b50c7150c1a5a82b84c36506215c1e2d98592ae0b00d4019837cad5f1814b5749e993d25852b81c7350bc2229ab80c7152935483618c831b241a4642b7fc0330b0a5bf62ec963b0ba55bee05583f70d5a0c6c08c852aa8f751ec75d54db87fe536ab7ccc4f0bbe29a2536ca6d0bbe31cab7bd1210b02485ab7ac3f72dea0b34a7956f5806e06dca6556f389e249bab78c5e114d15bbe303803305a20dec757921b20f6153c0db84fc9983330466756ed8126025490d51818d564602b75c2d107ee354cb74c319021602dab73c60b04ee5852b72ca8f0bbe333aac4c6ab0166356cb0c94092b12485c0a895d2adc70fa437c558981660fdc0d99588adc31cd4a40413f86de04fc1c156df85f61de2b6ec54f0ba55b6e2e79056adb3047c0b14297847e0ac414b53898e0e4e22a52cac117d6099c5a15477a94a51dc5c756d78dce0e02b6ac84110d9536eb0694daada7468c7df56d1a25e50eab67c2d125e95b364208838ad970804ae156c981fe49d289ac7072269365e0258d96ad8f1c641e145c789c217742e356c586da5b0e15f83daad831a9cb5fc60d0d3554f6385953cad7b3d6474a83911f8144c62ff86b3226144b689695acad77083410393eead730fa47b194eead6f20a440456b58c1a5ace360869aa853101480d8437057a50a2b58c7350bf624ba071c34701c55abeb178664ad5b099c9c656ab88ea172c28253e7827a20642d493e6ad53106422c4d6f8bb235bc2e956a7886e281e3588a06ad4b09c44f156a3859a41eab50c6c10cb55a7e13589e2ad3b1814b4dc6a90c495a663608e9ead2f1aac31349d38eca274c7a056958abe1b5aafcc5552bf15a4e360943caa8f551c3104eff89ea3bfab48c5550a9a49faae5c2132b955a3e38a86c10cb90e5e14683969b0b5a3c6c28d76ad1f5a3c15982b11e455a3e78882b51e8d5a3602f80fd063e1e82b45c74303d55a2601a802d004e00841fc94f29007591c15a8802a7a3119c27393d1090557b602795ecad0f0bf41b0496b8af225aab42c6a705a20fbc1f586f5026e3e2c34f462d8d5218b2097c12b025e1752b41c093067e58026fcc1cf038a37e2acac6ef2b293c0629f8f00ad0311448b4567f81e601dab3ec1f702061e92b3dc6cf0aaa1d7ab3cc33f05c159de385828d02b559d62a284a6ace73ca47cd82af1eb159c63b395f70ebd59be9058023010543ee29f90faacdb37946ed8de70a7e08fc87dc465095e43eab35c4af08ca091429f90faacd32cc4562827115612ea6131826717e92cd659a8ba904c62d3a59ac26b04ce2cd2480c90101dd591e01f9646accf00fc03a5665861209f2402c7d11009598e15582a7075242d2b30c03b0135597e0938160a51b4184946565d824e069ab2dc3fd03d559669ae82d8acaf08441f39266acab16ec2f55653849e192415356518bd204742dd81baac9f4d74847480390060d62b26c71b0cf1434e19190d2ac97190c37c564987220592b23c2b500e55916196888aac8711ac29b8492ac834d9440c563f807601d2b1ec37107b158ee10981b8ac73022c0448dfaa28307d48a0815eac6f08fc14a5635907e1e62b19c6ab0c4958c60818222a2571814895562f849e0cec152562d822244dab15c54b08de12a2b14d2990926589e0088017218d58966a2935f0c55588e2598564ac4357943144d0b8d46342ab0fc5410d7d0e6e03080630735587627a85d8a9630d0c15545c58bbe17124f1c9e30db652c24f1c9e30e3d3c3e37f8f0eabcb1bcc2ea85d908ee5422ac6c5e9034e1ef44414e738abe11f43698e730c39106e118841b08ad228627d85d281c717ec44988a101c6187a147c6fb0bc20a3a939d2730d014bae28e92eaaa5b) (ReplayFast.packedGroup 6 0x60a617b8362b04f049c04481f101d21e7ac12c3890549607e3278df082b3093c6ee808b048e37646e9981f0682168c6f78219047a18bcc108df30a7e6094c138de902b237ac98e81191bae377c15a9070b04f036c12782510c2200d4b8096ab8b96397cb5558259bb2374c2cd8ded0b4637bc11e802d004e03bc2a3854d1bd637a40ac9823aeda34fa0acc46b00ca00fc8bb8775108605643b65821afc600d4b9f97f31bcd607e1278ddd048e376401a802d004e0cac6f9981b20b637bc2d18de7303b1964b9f581b865637cc18f8ddf2fc65faac0cc21502d95e0ebc18ddcb02f46f4b17581586460cc46ef8df3023215248c45813ac5e3772c08c59b02be37b40fa81911bad46f60888335237a3782c07c33526be0aacbde8dd8b01b04548db580b8a5e119c27358098686154c36751798682044cbc88dd703ea5f8404191791bca00846f78465054e168c3178cf999f20592c03c00d02bd60161a28d630aa600bc07758038c5e0cec6ee80612f8a44046f8864f1bce1264c00c4651bc95ffe1e981a88027080403083912406211488a87dd00260a6a901c00d001e480a9d9c29b0f6a4ecab1bc2b12c6d5ff618882e5056a2a8abfdc43511161f2c3d1845f07120e9c94091d71ba60f3c6ea90e92e920474be957f983ea07dcbfbcdd32feb0ec46f157f38b465fc63ac8deeab530ec40b681332b5143368668076afd704646f597ef01e2044469f81191bd604546eb97eb1bb60364bf98de72fe20a9abf9c1151bae044469f81f50116017c08c8deb01e212d446485a32cce37bc3c1878711165f1419597ad1bc55fc601a80db09515fbe29785312fdb37a4b158de6afd7022c0fa8327056241c470085330a6a378cbd68deeafd3168cbd357e7840607e46e98dd702ee5ea469f57e5af024064bf1c6491be15d7ebe38deaac9319ec17050479bca044c04191b5208e37646f382af2e9e37846ef884708aa41b4b248de2a08f014c6ec82af1bbe3784088818d1bae37c40119047208237aa823d75f0a5e023408184cb0106379499580231ac637cc9808ddb00c60cbc6f0819302fa37b46e984b903ea411a980c4cb0c9e4c0425157e1803a02540698de91be2020c2688deb099643446f357df80ce044407757dd87120ec486e8dd2afb7375c03f838900be01bc078819d074e0f141d28ddb1bc60cb40fb888b1f5e022c6ec97d99bba5f5e17b8360afa337bcbe8859715de37b2beac3cf2fa7070c0dc57d19bde5d5c420807f01e2124400880091bc201d41d383a50f0e376c7fc8de2af9f04646f580f11bca4cac93a84bb22cd5f364328564af9707dc191888aaf8b022c194884480ff01fc57797c52f7f05e46f055a78a6214bc29a8de71bd246566f997612c552bbe0c08de080ff05fc03f43b586420c9c6ef91951bb901fe0bb807f1bd62bbc6f183ad076a569c6f3853f2eca0d146f955a788e6410203fc17d00d214c429785351bce37a46f9809508de58ac82f97bf0e32196403f95a6af8b14b40ce83ab07420e946f18aef1bd637c429885351bce37cc323953295df375cbe281190226377c69f819d086a0e9c1e28ddb05662bbabe2c16b00d20e246f697511a7e06741d383ab0742376cbe28de708e65f2690597c7898637c2be2c0c3019e14b425b85370a7e37a46f9809501de0cfc19c8ddd1bbe091415997c38526433403d57c188de4102bdfc52d012a14c429985351bce37bc6f9846f0942020482d57bd85625eee6f083a71bb55ee60208de4af6f0804bdacde12f170e9c6e950d1af5e4344bc58ddeaf671b44bd6c7591be54346081846b0a5e019c088932b2f5a37bc86881f703ea07cc6f18dd31baa05fc0488ded20b6588c6f988612202124c31b92ff2f630ec46ed50d1a6560444bb7810300ca14bc046962310ba218c44587d1063a434411457ada656040c297856510c24404bd6578baf1607d4ba88dd2af17594c032808d0a5e040c445885d2eda040c2978ded2656588ab29c31d063e0c841928ddd1bb6594c6f94105864214c403281050aaa153c6f78de9011a5e2c6eb81f9108a4404bd697af89665dbabd6cfbf0b46165c6e9978d82fe37b2bc5c08d0a620194bc7978d22022114101978aaf535e3c6ef8105056a00fc03b8783108248cc6f985550a9e37bc6f48fbf0b46165c6e9935182f637b2919c6d11bbd35561728ddc853f0a7c128824f048e0c441fb83eb2466093c12383f706321a9c356825120f60c446ee829f054218bc01a8031005a01ac0f781bb0b7635546f58119235a50844808def1bd215240b68df31ba619f42d193509aab093c0188dd705c6377415083cf047a14c40818d551be60cacbd44d55849e091c18882a11aaa37c2bd5c4411bc15ea6032808b2296441c8ab81f52f4f05b46e957a58a6a37cabd0d7a100425e8c04157a181b65e84bd1c4cb1be15e8601a84a0af3f128406d8082aecb14f4bb28deeaf3b4f646f2579ba27a5e662288de0af2f1b446f957958da237aabc6cfbf2f16166cbc6579381fe01dabc8c18d1bc15e3e25a84b31a7e5e360c78decaf1705dc6e95789874e3782a28d45101055e1e2a696aaaf0b05ac1de5783ac5e5e061d18de0aeff44141f3977da1ba3752bbdc4671bc94fd606d833d27e93f960458fe4aef30e24bbbcddd25f63752875c08b011a37746f48543262d245e14c90eb21b6))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac4728dd70a62040c4648d3f07525dba472c79d1bd614c41288ddb2f22081c106820b1a7e37546f78de301fe168c47243a98f3a37ac29882511bb6166c1d48dd72f22081c1058d3f1baa378c07f88e48753166c3ce8deb09660ea487cc7b910e216b23cec79d1be10ea61288ddb2e860ea487c518daea234fa3cec79d1a7e1344718c0eb01ae15ca6c3c53d231a379a3cec2511bb6018c0f88df10f3a378c1058215042208646eb8dd31baa4c446f780fb0112361c7188de7231a378422a8ddf1bca0c84159804121c546362a085391be64f746f44e318f3a378c1088dd50112082c6eb80fb043237bc10a8dd3262209446ed81f101d214f42d187971a8e56dc8368ddf064e1e246ee9163246a37626c3c4ab098637946f380411c6e1e5a3cecdf104a2376c0f880e9065a1e746e9820f042e08246ea8def1bae022407d8d871bbe38c48c682511bb6018c0f8934b111637a42a0853d1be6379c26193dd88de358a718c43324a5361e3ce8dd30412375c07d82511bb607c4159843504521e746e982091bae03ec1078dd50112085c6f782511bb60cb403181f10f961f4444590090a7a18bc7188de68f3b09446ed839103e203ac06b8d870f3a05946ea82131bde16642d18ded1bce13042b94d8784a2376c1c8832d03e203a43db845f2192361c1598ddf24a64c0621984109b0f09446ed839103e203a47008d87218a03f46ec8ddd1bbe48d617b9262a19f433c03d517184a2376c03181f121c602246ea820f042245c2913d35d05c146ae3c1807aa2e3460c6f150f98722378a749c2e10a0a0f3c91a4e318a7258ac6f4465b820203f42bdcdd72f2234fa1d4c1f1042a084410c8dd3262215ec6f74253842a0844bbe8dd284a309441298d3f2f123a4a129d7b904a208246eb80fb041e375410a8de304a6035c07480730f061e2c88d880707520a94b17823d048e37746ec8e31058245c46ef43a9af1209461298dd304a237cc1d48d3f0cb660bc87c5179af02378a54fc64f054d196e6e9825303e203a469f90f901f645e46f6865b02ca41b43c4807b00e612dc01f8df11bce4f246ec4251b09609441d4d76d075109461288dd3043a45e40cb4251848e093c6ee825104a6035c6eb8207041637541f98de31bc20f4cb408ddd1bb2377c18882e5153d43e66eb820b1bc608346f782071baa03a48d582a530960e246f990dd0a820cc43db982708be03f487c51ab9bae082c6f182071baa094c128824f1bba0fcc1e98ae0a2f334fc12980fb22f237ccc258247049e37646ee803f00e61e0c3c5826d100e46ac6f18e31244d46ae0f8821130424c440b051799a7e610c8bc803f306237628bcc253305e03ec0f8917900e600349b0517980be094c0f880fb305e44648718dd5066208446f1465b9a7e094c0748ded0b32166c6f78de704260834ba28dd51bae37c46f980fb279260bc88c803f1bb10ea6749979103320e7c1d4865b08e64c0232dd791033237b46e98e930712375c6f3859b2e861ee4425865b1bde14f4bce465b9bce3a4c1d4839f0746094c07482132356093c9b193dd309618bc3068df322f2196a8d5c2131baa378c6ee83f307a62b72749c2532c5e03a415282512f42379c7498dd31bc2064c6f6859b16253a4e6ee8215041e085c0bf8de31baa0fcc6f78ded07a6165c56e425384a6374cba88e9284a7094c8d58e92892f1ee4425849684a703a415280351d26094c980d3011be1094e07482ab2fc6379c07482a50042035c74980832c5e37740458253055607c46f9853f06565e0c38a865aaf0712acbc88dd709a613446f68deb0b36040cb9d51aba35618bc6f886490c9e37cc6f391798a7e37941c497911bae03a4bc18deb09a245e46f19839020237846ef83c524a55e0e29f8465020612b4c1c84931bc6211c108821920da4c446db8deea357035c07482a70556008401a8389010637c4bc88dd709a64c042688ded1bca379c6f5974320de46aa749c1f101d234fcbc1935526c60aac6ec98471bba0e2415a97bd1be6022c1958ddf1ba63784c2683a324a63a4c6f58dd72fde03fc103931121d15e0e6f88d3f0c5e19243278df31bce14fcbc18dd30412375c07d982caf0737c43248df30c9e379c29f8d3f309e5e0c6f78219041a60fac27cd3f01ae03a415282471bb20ad46ef8365309b34fc6f082b51bbe1144220983f9d26375abc1cde70b4637cc31781f1071205943dc884b307e12640388011002a43a4198832b2f06378ac25c0e930935f8c1534495892a3792c23cdd9056a489e6f892271bbd39ae2cb8e6b237161162388590b08714fc29a853b1bce37ac6f498418982417a87cd0f91bbd60fe2d18496b07b3f9c6ee583b899a15cac17c3892c5e3774195808b01d20a941238dd900420aac0f880d71bc260bc04197a1032612ac6f38ded0a7e166cb9d81031bd613446f8582f9a7e41c46f8853f0c9e379a749cdf11a7e03ec0748e9307120aac317864f0c9260bc6f34e939be234fc07d8de301d660c46ec82b51bbe37849138df33072379c3278e92a44f03ac06b80e90c9248ec1b286cf26c60fec913583983e20cc429f98350b4637bc1098dd5262260de04490e8b06b3aac878808b306700446ee84990c5e4d8ac18cdf11a7e03ec07493c926aa379c3178649305f37cc29f982d92863792b23d6471bb160aeb17808b1bb9) (q (ReplayFast.packedGroup 6 0x43f631790fc875f07e46f385311be2134c7358dec80cf37946f384650a62019404a84ab052209442a693d91be659446eb83af00ce0444bef918923220cdc6ed8ddd1bc618dc0fb970f2f890ebe04a854d27b237cc6f38de50ab2094469f84d72cda18bc31b8ddb26be0cd48c48d451bb2016c9b18e99054e377401880352fd65aac1d78dd2acdb14c41488942aca3379c2988de505220944bc881151a7e46246ed863712854f666f38de506724f64bcd8dd6a7b309442a683392fbe34fc298829127b218bc4a153d98a6201941488e1b0eb237746f1808b03ee0ca4b405195909637942558291232a379c032853108ca4f6436884930b2e37cc3178def1c361d646ee8de3011607dc869c43521a546563689194ac5b191cb154d71852215646f48e690a5e159250fc55304a20ce4bef801d11b237c23cdc08d0a660a44bc88dd700ce09442cc8d711bc61e6c6ef8111300a37c23cdc59900c602340fc853305220944190879b0f4a287c87681c3111259446ea5451acda5dba87dd74f1bc9411ebc88dd709a2046412880672fc2448c6f980830046379487b8dd928a2376c11f90472416379a823d7911bae275c6f781f921f65d446e985a3208d43ee87d88fb1bda1f8c0bf884b1ba6168cba7545182321344b169451078a3782891c339224559ae15797751bb14516232853f095e18bc249884b0f1a01049a08dd7228a376c87f97731bbd451602084650a7e12bc317849310961e348a28ddf01fa01d29f2d7c51bb945162578041268245146eb534181f601d287fc62f2f2234fc6ed832f27ca0ac46f08dd908aa4d0417b8de31bba09140bc8dd31bca0e442cd829b21fe5d3a9f2cddb1bc2412c1998ddd2cd6379291bd3e5040a07e46f18dd72f5648da9f2c4b5052214fc032832b01161e8444587a520da1e0c425973d27ca18dc6ed935f1d3237641c4803f00ee603c6e985a32e7236da9f2c08b065614fc03282910f4a212c4458783096a4f92b9ec06505221e94425888b0f0612d431793e5a7ca22faadfc33506c60d94298854d201a37a48bb8849110e56fc6ee832b2beb19f435f55bf866a0b8c2a68de922ee210c88395bf10961e3425a83fb05220bdcb17824f05fa3764b4895f5007e105403b8de32f7a0cc46e982010ee956fe9b182a722e3377411e9167865656fa806c62f201a376c19a8e9906ca0d8c1fd973d0d5619c41e38de0a01b18bc298829100ca094431b8df30aaa0ce436787590cf6378c8a0919101de37740488245201a37528a0c32d00d2374c100839127ee10cc2088823104a43bcc0387a0a1fb18dc71bd3631bb5275ebb78df10226151c3ce8de72f22375c033825121ee37644eb8ddf2fc2379407791892456119425783391bb6378c6f981f7137a5d446e9859b208d275e87b81130a8e1e746f3806704a2379423284af1c6e37a404a80ef1bc2594cbc88dd702020d1c6ec817d1ba607d42cd90f90a7e37cc1a1833f1bb6377418882af13ad43e675584909c6f1e746f38de5095e594cbc88dd70202023429b8de102fa374c0fa859b2e75275e1728aa28f3b48640118df120aa15ee01188d91bbe594cbc88dd7020211bc6f4808d1bca11c401982511bd61494734852f2eda37b425c856513ae217c42e884f11165f2c6b281f503e6378c2dd8dd31baa48740b6941b2b8d0ea68648e0684a30ea469f82510f3a37ac6f081931bda12e46f243a984a21e746f584bb1bc9094e264905e84a309446ed879d1bd6094c2998def0432378c10b8dd3072208346eb821326220a4487e914084a707c41298de3042a084410c8dd3262237bc1d48ded0b3243e40b043a99c6e608a129c79d1bd60a441298e371a7e0ea42bd8dd704a2376c03181f1065a1e843e8822921fb035c0748433086a0d946ef43a98f3a37ac14883a91bce09446ed80eb011a02240638de91baa11bc10782110426374c6f18def0026166425084c91bd938de3ce8deb052209446ed91670112000c0068dd5041e08446e98de31c6e43f28b3cdf10f3a37ac14883a91bce09446ed91711be6191c6f29783064e377470d92751cd2459abc1cde50f3a37ac14882511bb6018c0f89681908a4f763c39274a2e31e746f5829104a2376c03181f1065e433e42287870bdb49d46f2457b8f3a37ac14882511bb607c4104820704165a046e9429181fe040c2bd42538c5e0ea46f382531a7e5e8c1d48de701d6129a129c5ed04a2376c19682910516378c86782528bdb37943ce8deb04a2376c03181f1008249d48b88783051a09b44458089001a37540af820f1ba50ea63ce8deb04a2376c03181f10a620ea46e98215041e08246f18dd51bae0cb40448103108a1e844459101104a21742f68d3f096a1594bc18df327ba18bc6f280411cd245cc70d828d30795e0e3ce8deb0bda34fc25a82511bb6018c1d48dd30412375c0818531041e375404481f1042a378c19688450f0e440431b977d80ea002424953ddb002124a2f6c3a91ba617b40bf93dcae8712b491453dd8f3a37ac1d48dd3042e37bc6f684b311cb165c64745ed8f3a37ac29883a91ba6083c6ea808903e209446ed80630412375c08182151bc60cb43d08885042e37bc9ee8ded0b2e17b21d4c79d1bd614c41288ddb03e223946eb81030752168c6f7821904265a066f18dd526220cb41c89836a7bb134c6f843a98f3a) (ReplayFast.packedGroup 6 0x377cbd5836490a714b424988bf09665e3469f47df8262375404483b50a5a458c6ed80630f421f043d28855072637cc4229101023a00c46f4869305c20f3c7f08def0aa2379c31b846b2eae124a349cde91be614b404483b500c61e9442a8845220219ec34985bf1bde15442a38de71bd618dc23584930abe139a349c52d2ef613aa1c9c52d023a00c42a985550a9e379c6f78de90b7e3f8423596488717458c6ed8063026237540448133076a0474018840303fa214c45587df0f820e2c29685530aaa153c3d28de71bde37a442a85bf1fc211ac1e997ef09d50e2e429813502661f143ef87c110a622ac0988dd503fa100c8b18ddb026a04cc08e80330062587cc07838b1bd2601cbd7905d1bba16ecbff438b8066214cc0788ab026237540fe91631bb604cc09a961f0fbe20943e08403023a00c467786932f5e37743a983d31fce1be40d48393071617dcb09469380c619ec3a986f90d265602c07c853115604c46ea8089076a07f48b18ddb00c600cc09981352c3e1e9442a87df0f82100c08e80311bde603c6f485bf1fc20f4c6ee97af0cf6605e275846b2f79603e6ea88f3300f018c33d86952b0356046ee561fac3e37bc29e97bdae7e379ab0fd73f1bce601c29b8de88fbf214c45581311baa07f48b18ddb00c6022409a8133076a1e843ef85310a5e379c6f486512c551f7e0198133026a214c0988dd503fa02241da91631bb6018c45587a100560094128852d01de5ef46f787df080600c46f591ad0226377c69f82b32c3e379c29b8de9300e18bc7db8ddd0d2a5ebac03c6cf300b1a44bf5c7530df15ef6299853d1bce587e328975f279922ae012802b04a203c414880ef0a9237aa429c1311baa07f420191631bb604cc1da8025005600c41288df32f7a03c414880ef1bd615142a385431bce37bc6f486370b7e5fac45588532c3e239cbf7c67b2f5e3772bf5c2911bd6151c6f785431bd216fc06188850bd55ef66f997eb0262375404483b503fa458c6ed80632fda1e9442a87a3110e00ccbf78def2f7a18dc6f38df12c565e846f48deb0b7e35946f257bd876a587c33d97bcafdf5fb4019921f1bce37848b18ddb0c6e018c0988dd501120ed40fe88450f0e44040be97552efa34fabf6c53f0a765fb2bf5c7152fd55ef60988dd503fa100c8b18ddb00c604cc1da80312f5e377412283d32f7a0b041638de105c619f40be8de91a7e5f847f282b125263762bf5cdf3026237540fe840322c6376c0318089026a04cc1da811d006600c437c860d2f5e377412283d32f7a0b1c33e8de92fc21e843e081a90b765f8e82e8762afc300cc012802b04a214b429a853f09fe37ac6f3934324155ef604483b5023a1fcc88387c122ae06a429f853b0b76379c83f8de8af5f0b849e182daa2c75e248b1564989d60f3cb245687a4fe1a9cb43841505b145e6019981ca2c700c415243b5876a0c7401882a5076a458c6f9833122f1579e25a97af1a7d458e1da831d0062612232bc6530cad167e9e18d6107e50ed6060831d023a00cc00f8025005609446ed832f065a0c841938df31bc6377c6ee97bd2fbe34fc1da83cf28260f9c1ef8dd50b3e36ac6ec87590d9e37bc3e285870a0a37a48b195e71fc11f1631f8df08b3f376c1968de3065e37ccbf88ddb064e37741978df30d2a37a433d832d1bc60ed41f38dd5079e0c846ef825100560c74bde97df1a7e00947da8dd7019e047401985bf1fc21efc3e2878710aa13ac004846b1bce533c2559340876b376c1908ddf04a200ac18e97bd2fbe34fc1968de3004a3ed46eb80ef076a37ac1938ddd065e37cc06780c1006600c4170908f06ba10c41bb87592f621b046f781352e7e374c2cf8de6af7b376c1978df30a9e37a42aa8def064e37741968de3019e032c18e811d00621b1c17083cf07ce37542df8fe10f8a22242f543b5865e37cc128854907695ec63aa86930df15e761029753074a378aba0c20303f2374cbdf8dd6ad03017c29982912d014cae01a84a92c565cfc252852d1bd237ccbce8ddb049e377433e8df1099634fc6f2932b08ce5d04475579d8a5a37c425584cb1a7e37949958467008223ac843885f0562213c6ec84e7049219f46ee48d98d6208f401a80210c5e1844bce83890e320a8432e8ddb11b20cbc14d8d3f21b61e0cbd0973d1bd55e86261920aaf3b00c4128816caf3719c46f853b3865e168c31b93b2af07018403197b11ba55db629a853f0a7637ac6f38de9012a2342411c33901de0d942aa8dfc8823375c0fa838901e2034c6ef834304a201bc08d8de10746378cc0a8435082237c441186490f0e591e9aa9646aeb308043c3806105225f146ee87831082003400a888b065a0c8c6ed8ddf302e34fc9b1862f0cb222fc6f3574584020184148973d0f061e1c420826d02be003400a966d1be65d146f38531117e5f143179758ae7b0a442f6570f8402018414880030012001401f815f1bb21ee4877935f109618bc45f8de70cb237ccb36c53506622112b28c0631bba022c3c1888b1bc24f666f182011ba607dc931c1791bad3f3e3c188410f0a12ac22a84c31bc6379c6f2832d08ca48d46ee82451f9e047493183391be614fc31b8492a4c748d46ee84551bc61e243e88783223609449299263209610cc1718dd722960b040fb83cf1baa5f4c1105235866648d250cc2b31431))) (q (ReplayFast.packedGroup 6 0x196c2f647c38a6a45e46f94393806209441c983350f8523a650c8d3f0ca241b43c487b7219212ac1da88e911e2377c0618392943319443dc886509565e4426284c91bae37ac6f28ded1ae246546ef8393143e5e92478cdf1098617b46f547c58f8a01da474c2b314321f1600382928ca304d46e987c5019a07ec6ea813702725d7c1c98ddf006612a432897968f8b04d46e9811d02bd0e4e09a8dd300c20ed401987c5066a0cdc1998ddb1bc63774100808b072621141488deb10a75f1c25047b58f6a381a3e2c1351ba60ed408e8033004a00ac12880ef2fbe03c408a8d3f1bae07d40af90e920da022400187891baa01d409b8139095641ac6f847c3aeda37cc32c82a68c730cd4018982487271f748f28e0687170e2415441a78f86117c3fa87bf0fba09141c882c105260d3c8eb413580660e4c6f981352f7a069c1c98df30672377c1a18ddb0c7204c46ea83451bc60cfc6ee83d30cb60e2c1da8de102fa34fcbaa817900f6375c3c184351042103a31cc2b3231904d61c98df3026a04cc3e243938716069c0988dd5011204d409983b50726377c19a863910a65d4469f8df111d241a46f348e99bb6018c29f9157052203ec6f58dd721fe4d42429c639034e0e4c6ef83351bb6018c0988dd5071602241da97ed22ae5d446f08d3f01f6498a31cc1311baa069c1c98ddf066e378c1998ddd07a60cd46ed8245071603b41da811d0066441c3de82c7035219ec33e85bb0a0a37a21c9c3931bb600c409981351be237841d382a90c9a592a1c9d773072518ce32d863711e2376436897751bd5176e03d84ab09410e4e01983930a6a14fc6f597c91bcd0e4e143865b034e03b409a813300660e4c69f86d11be237ac87b84d11bb241aca2843938716018c0988dd501120ed442281a701da00cc1c98de72eae5dc21c9c4a9094218bc255918e8717069c07680d90262375409a8133076a00cc012802b017e07fc0f981fd1bde375c6f1905b2f223ed41a08df31a7e377c6ed82b30c66379c780976b095615cc6f541a780560094128839301de069c6eb931d071637ccc069232834f176c6f386391bd20e2c6f991630066069c29a97ed2fc237ac30697a12d1d069e0988dd503e6214c31c8de9071637cc0d3802b004a09441c980ef01e2458c6ed806301120ed408e803300621e843d187c1110e3f9435f8ddd0cf63a4a429c5db1bce18e4349cde90c5e58aa2edc38b1be6069c015802504a20e4c07780f122c6376c0988dd5076a18dc29f85da8c730e2c6f981a700560094128839301de03c48b18ddb026237541da853b0c72379c31b85db8d26375c0f985da8d2703c4bc8931d2f1e3c0469f4639872604d409980330c6712a438a86f90c8237c22edd7572c510e2e0d3802b004a09441c980ef01e20e2c6f191631bb6018c0988dd5011204d409983b5023a00cc01887550eb21be46f781ff09d637a429c85bf0f421e943e088551fc20f3c2ed82e11bba3f9431786ce8bb719ec3069816834f00ac0128251072603bc078838b1bc6458c6ed806302623754044813502660ed40198df1034e379c83584ab0986132c6f28deb1a7e01041598ddf1f6a375c0f993412d021e0c6f7888b0eb25e920d3c02b004a09441c980ef01e20e2c6f191631bb6018c0988dd501120ed408e8033034e37cc31b97730a7e377cbef8fb5023234fc6eb8deb03e637843d087a30eea48f43e088871bd20f3c0d485bb0d7e19ec28241a7872637c41c58de3034e377409981350c7e5ec436741a7806604c40998135072600ac012825101de458c6ed8df10c7e587c078838b1bc6018c6ea8089076a04743aa86f90eb237bc0ff87a10f4a1f044428855034e37a4275c69111e50f561d28de0834f07fc6778cf108d616fc7f084eb09ca069c1ea867f0bc246942f743938716378c8b18ddb00c604c46ea808902660ed408e802b19de33c406d852d1fce0e4c6ee85db0d26379c4748df323a615542a78deb1bde37a40ff85bf2bce11ac3d088450f4a1f0488088551fc2069c4298fbf09ca0f543198639232d23a6bb98ddf1bc248f4220907b06bd1a4e8b18ddb1fce0e4c6ee852d00c604c46ea8089076a15442a585531bde37a46f981ff0b7e1e9442a977b11d1176e8b18ddb1fce0e4c6ee81311baa04d482e8de70aa2152c2a98def0bb637a46f981ff0b7e19f43498b22a0bb41746f591631bb63f9c1c98ddd048a14b403181311baa02241da811d19de33c4ac08df30aaa153c6f78de903fe16fcaf3846b0f4221143d290c70f82440442a86330c723f840d38fbf09ca0f548cbc59d232d5606122852d026237541da88fb0c6e1f8c7f2884b03fe214c6f7846b0a9a37a282ecfe70726377429680db0716378c8b18ddb026237541da802b0a8a474c2a38de71be637bc31b81ff1fc93f9e1c58de322c6376c0988dd5026a0a444558deb1be615142a385431bce37bc2ed8de90c6e16fc7f3905d1a7e03f407d8ddf1bae05ec6f6859721fe32ea82ecdd5052237ac2a18de90a8e37bc2df85451be65e446eb81011bbe4174823865ea0bb376c1488deb0a8a379c31b8b209fcf5dcc6ef87df88aa37821c9c38b1bc60e4c6f083a52ea50e4e29680db0716378c8b18ddb00c604c46ea8089076a1e843d188450f4a1f04864910110aa0e4c6f987df0a96150c6f38deb0c6e214c00b88fb2ee6) (q (ReplayFast.packedGroup 6 0x34fa6d5c2030b4643b250cc5ef1bbe0e4c6f388531be618dc50c87b58726379c09a8dd3023a0ccc19b8ddd1bc60e443da8db6943304d46e98a19052235046f583911ae31f7c6f14a198726379c4298df30c6e17bc6ef81351ba6168c1da88ab8026378c6f084412279214e2f78ddf026a374c10183931bce168c1da811d067222ac8768633827637540198031011602346ee86331bd117be09a8dd304060e4c6f385a3076a047432d85ef1a7e5e446eb8a191be643b4018808b011a37746f48853143f1a54b3c4a198cb604d46e982030726379c2d183b5110f18dcbb981a690a704ec6ea83931bce04d46e9811d079e0f9c6f183911b6e471494045ef8cb604d46e982030726379c2d1813b1baa0ed401980310566069c31b8df30bde022c0468ddd1bd20cfc319c54f0d2a0b840db85048bdf04d46e983b504060e4c6f385a3023a43b20d3d2992c4e126209dc13b034d06a60c98d3e827718cc6f9813b1bb604d46e981fb01120e4c6f383b5023a00940158251067222ac0d480ef023237ac29895b721d228646f741a98c6637cc09a8dd303f602241c98de700c20ed4296854f0aaa15243d28de91bde37ac42581a8834f18cc6f981351ba607ec04483931bce01841da8ddf0cb6214c3d2884b034e153c2aa85491bd237bc6f581a988d6168caf38490834f377c32d81351ba607ec1da808900c2214c3d2888922ae441c09d8ddb035237841c88de30712069c3198df30eb237bc4438ddd0276376c12283931bce04d46e985a30c6637cc0fd83b5006609443a785ef0b7616fc6f485050cf61a2416383cf086210f43a248878726379c09a8dd30c6637cc6ef81a90276376c1c88de30eb237bc2d1865b03f60ed4044806110a61e9444480330bde16ec2df8de90d2a1412429c1351ba604ec6ed81a90722378c3198df30726379c29e97f08353377c0d3813b1bb60e4c6f381351ba6009401582510352378c429852d0a625d94077931d1a7e231c6eb48539bbe06a46f1865b0c6637cc09a8dd303f602241c98de7076a0474bf991148353069c32d813b1bb6214c1c98de7026a374c012802b04a214b429880ef1bd6044c98e8d3f1cba375a0d3c65b0c6637cc09d8ddb026a374c0fd83931bce0ed408e803301da0d1419f8de31bba0e441e981a710a606a429b85bb1bd21b2428246338276376c09a8dd303f602241c98de7076a18dc29f88871b56377c32d8633143e34fc1c88d711bc536ae44380ed0726379c09d8ddb026a374c0fd811d04a20ccc19b8ddd1bc609141e983912766238c6f787db0f7a49840d448878726379c09d8ddb0c6e04d46e9811d004a00ac1288dab110e03c4148865b1a8203bc6f58ddf0722151c2a18de31bc237bc6f4844123ce4682443c3931bce14fc09d8ddb026a374c0fd808900c20ed43d190c9110e377cbb9863311f634fc749c00721c5221e09a8dd30276376c50f8de10722378c1c98de70a7e07ec1da808900c21e9442587a3110e455c3de8dab0c6e04740198251088210c41e786bf035219ec2dd8dc71a7e0d9492980db1bd614148bb8de89b570e4c6f3853f0276376c31b81351ba607ec04483b5023a0e248748d418726379c09a8dd3023a0094015825101e20a440778deb0a8e150c6f78fef1bd104ee018813b1b56196c6a08dde9b5704ec6d580310716214a6d5c3931bce04d46e98025005600c4128852d0a7e14f42988df31bde37ac1a19601235a0ab40778113082234fa09dc03102760d04328d781054904ee09a819f027600c46f886510522196c6f58ddf22660cd4823925306ee0ef469f845101f6375a328c62f1bc637c43248df30c86194450fc3931bce14fc429c1351ba602240fd87c3823a0ed487446518726379c6f9853f026a374c0fd808900c20ed408e803300620e2431c8ddf0cb60a94b1791570f4603b46ee87bd110e0f4c0d485bb1cbe1414afa8de88bb715146f5439390a634fc328862f07260e2409a8dd3076a00cc012802b143e376c1c88de31bc21f0c05f820303ea07ec6f78dd71baa154422192fb1f6a37746ef824505660a5486d87830bb51f0e09a8dd30726287c6ed8de10722378c4298d3f0f861944317838900c20ed4019801f004a00ac1288d711d26377c46884411bd610c4148871528263f841588df11bb2190432386f91be604e46ea80890f46221c35f867b06c20fdc6d54fe1806600ac09a8dd307260e446f183b50ca218bc3e188531a7e35c41c482511bc23a4c6ef844111a237ac1488fe51bba4bec6ea8089218e463c11f84ab1bb24fd42504e9390a634fc3e186510c5e0ed4019865b05663a4c2a984a1095637fc8c74e939be237cc01986d12f4237aa6b8c337067a377c6ee865b05663f9250fd81f0ca1214ebd18033003e5e7a3e1c393026a374c4298deb0a6a14cc6f98def0f86376c50cc39111e31d646f14853806614b442948e9826a374c012802b04a223a2328c0330ca212a2474d22b0232378c8c483911bb5194609a8dd3076a047429685510a9615146f78de91bd6080c046829121da15146f58291026a374c030852d0aa237bc10183b50a9637a4046888b0f0600cc2cc84a51bda13242f6cde524ea34fa1c9c3930aa237bc09a8dd30a5a080c2a28deb052204741da854b1bd20234874439380661284328906d0f12286469f88e91bb60e4c6ef97c71bd6) (ReplayFast.packedGroup 6 0x11ac44584932b52374c47081f51bde375cbc792891bd5069e1a0884d223614ec33e81a7260637641449354834f14ec41a867d11ce16ec4268ddf034e0a2631786be834f19f41a0826d223600941288e99054e08f416383cf102e5f746ea416788d614ec42084930c6e376c3178065106a446c046802504a2059c6ee88e70cfa16ec0d38ddf066a0a9c11e82c7079e0f4c0d4c8171ba9069e88d82510cb64c0c4458dd9040a4d54a5a8dee82cf11ac29d884121fa124a0aec1f9269504ee21a8228823b14f46f384c31b0d039608c91228057375c69f802b023a377c6b880c3019e01ac6ed8de101ca03541c88faf1bb20d8c1848e60805704d4128802b067246b209ac025005a007401780951bd237c429b8de70c8e130c9e7411d80d604746ed402b9bae34fc6ef802b0a5a0944077811d1bb61d642088de3086a34fc01580c3019e24b46f88dd90c92200c80c8d54823b3974478402b86860d146ed8e5d1bc5009601983931bce04ec6ea813702720094296853f0a7a14dc6f98def1bd2173cc028504804b04ec6ea81351ba60ed408e8025005609441d98def02ba059c0d38df30c66155407781a91bd64c748dd8dd7088a377a0d4c2890352375a144c3931bce5e3c0d38df3076637bc14497911a7e04d46e983b500c205740b385ef0c661ed48fc4289834e37cc3cf8ddb076637bc012802b0352375cbc895f91a7e0acc6ef41a982ce069c6f98633076637bc2f7815d026a374c1da811d03ea43b20d3c3b31bde059c2f7815d027637541c98de7026a374c1da811d004a00ac12881a71bbe46ec6f581a91bae07d44648d3f2fbe15346f4808d21d906a60b383b31bde069c6ef815d026a374c3cf8ddb0bde0ed41c98de70c6e22aa0d3c3931bce1e7c6ed8637076637bc0b385ef02ba04d46e983b5004a00acbb981a703ea375cbc892891a7e5dac6f5416782ba1e7c6ed83931bce04d46e983b502ce06a46f986370026378c19b833d1bbe3774bb98fb70fc6212c87d416781da05743cf8ddb076637bc1c98de7026a374c08e80bf0522196c6f58ddf11d20ce419981671be637743db8637075106a60ae879f1bb604d46e983b5023a0d1419f8de31bba08041c891a682bb1e7c6ed83b31bde0e4c6f3825102ba0a4432d85ef1bd6377c07688e906720ccc2fa8df31bba18dc7038e791a8105761c98de7026a374c3cf8ddb076637bc09d8dd5023a009401581a903ea08040ae8dd71bc65e443ac8d3f143237cc6f4863708d60a249448deb117e211c83698111bc10a2606c80ed20ae107c0d8909c83531e7c6ed83931bce1f0c6f181a9066e0cf41a28ddf1bba37cc04582450c6e5dcc9f141a9835218cc4298df2835304d46e9879f1bb636ac6f083890f86378c1c98de70b3637b41d98def0276375403083b504a2455c8838db710020a240d48ddf08824bec2188ddd079e452c171836083530acc0d448018f3e376c09d8dd5026a374c03083b500623f948638ddd047e0f9c97c92fb1bb24ce417184331002377a6dbc6372f5936ae3e18de3076637bc6d597ac8f8704d46e9879f1bb60ed408e83910f8636ac6f9863321d136ae09a8dd3076a047487488538726379c3cf8ddb0c6e1ac41d98def02763754019808b011a28446ee8de90a9a173c2828697259d1f0e3cf8ddb076637bc09d8dd50726379c01980ed0f86022c0468ddd1bd20cfc2e785051be61a5c31b92cf14211f0e09a87c31ba51e7e3cf833b1bba022c1da83351bbe196c09a8dd300c20d046f1820111161f2c4298dd7086a08041144d41827637541c98de70b76173c4738de890a71e7c19d8ddd01160ed419a8ddf0cb604d46e980610682378c10087a510aa0d0c6f980ed076637bc09d8dd50726379c50c90571bd216ec47347b5840223c23cfc7b5076637bc2f7813b1baa04e409b81351ba60ed408e80310f3e34fcbc88dd703ea214c6f986570c660ab41c490e890a700c415291bd24651e7e09a8dd30f6a0ecc6f785ef076a047401888530f3e08046f180310ca128662a696da90a70e4c6f384b5076637bc09d8dd5006602340018de900ea15342e784fd0f1a141cbe647b5876637bc2f7813b1baa04d46e983b5023a0094015803104a237ac94485471bae03bc0fa81131a7e17d42e78de9011a1e7a31cc4b11bc917be012802b04a203c414880ef0a8e37aa1d9c0310bde376c31c8341304a17bc6ed8639068204d46e982030726379c2d1813b1baa04e409b83b5023a00c46db87b910961ed488a808b011a00446ee8de909320f9c3179105055a1a5c1d986f88f6b00c442946398bde376c0188de30c721ed432d8ddf066a214e6a0862f054d1ed66f187b50726379c08e81351ba618e46db87b9109643bc2f78ddb0406168c09d8dd5026e01841da8031222a5f140088ddd09320cec31782ad0e2e0ef23dac3931bce047409a8dd30c7236dc3dc884b21de17bc6ed82030b4601841da87b5222a5f14c1947b58276375409c865b1bbe0cd4b31862f1a8118e62f78ddb0c72377c32d8389026a374c10183931bce168c01882a930060a922f7c1351ba617bc1c88a191bc517be2f78ddf0726379c4298df30c6e1ed409a8dd30406168c1da811d1a82480c88a4a199432375c2f78ddf0726379c4298df30c6e1ed409d8dd5026a374c1da811d0712378422092fb1bba022c6d580fb1b8e)))) (q (q (ReplayFast.packedGroup 6 0x1f143288de700da126c6ee808b064e1f5c6f785512e3a03ba3ebcde500ce34fcba09680893701b4033802504a20bdc8c8805b09364cac83346518f8a176c6ed835b0faa37ac3178df1201a37bc32887e32f3519466f58531090e12ac14882e300ce34fc30c87d71bb20bdc6f284d51bba119404597ab1bc63fe48808de10ca212423e2c5db1bb60d6c3ea8deb0c5e37c433b87c51bce40343f1d7ab276d1f5e158823f007e5e4c13a87d70f151f166f8862f0cee09443e285512a22154c6f947c580da1f1407747d58c5e37c4128811d1be618dc6f3854511a2130c3e2c02f0945176e3178df1066a4d7c9b18e990bb637ac929836307f60c6435586732f36133485245db8c5e37c49b18ddd04a21f146f9833524b6176c6f380671a7e48dc8068dee8f8b0cd492d80e11d3201ac41147c39bc2168cbc597e88bb70cd43cf85da8f3b0a5c01f90cc8f375ed4bf4467f888e375a033c0671be116766ef8dd90b330cccc14457b86c60b8c8b3438b8f8606e2033c38b1bd65d446e985991be6019c6f384cb0c8e358c97480350af637a4b0d8def1bb61e6cbb7406780ce377cb2997511ba60e2c6f597911bae0a44bb783af8a6207d4259859b075e0044b9d459980ce377c1c59794875f12cc2ce40679bc216646f2838b1bd65e446eb84cb1bce0ebc8688def00ce37a22cccde52ea2374c0c98ded0cfe166c2cc8de70f3a37ba33fc38b1bd637b425c8c8e87170e2c8238dde87170e2c26881132cdd0e2eb29865b023a37cc26897511ba65e446eb89d71bde15040fa8de720aa168c0108eab1bca5d3c2328ddb093218bc1c598348b4306e46ea459d83ea166c87c43a98a6212b48e141059bce376c1d48dd9020a5e5a1d4c32100ca0a4429680db004a09443688df30a9e15546f48def011a11acaf383a90f46222c42290c90f0644046f884912fd2165c1c48ded0f8a499469f43a983f2080c6eb8dd32f220ea469f8fbf10961e3403d410586420d1c2a78de90aaa37bcaf3808d052214b40828d3f007e5ea48b981f91bad0f461a38df30a9e37a42aa8def2bce11ac046823d00ca0a44296802504a233bc6788287048e093c6ec8ddd063e0b94bf387a3108a36b43fa910126061244249867f2fd216842ce85a3106e374c1e897f48f6b080c10297f68f3f37c49958a9e8c8737843cf8ddf066a0ca404597f901f60e240358251074e190c6e98deb0f6a43c43ea9311012246ec46894548f6b046419a82510a5a5db48c481351be51e7e194808b2ff203ec1c4805f04a237846f897fb0f3e5ee403a87b51bc91e7e21a87830f3e20843e1c3cf25011ed625584b11b0e379c6f7864f24391e7e01282510f061e2441087d123ae5d24be98dd48c9b3784321c389074e0e8c6e997451bc517be159865b22dd12566e982012305048e29f8ded064a196c25b81231bba022c24a8ddb2ee63c0224acded096e437c7428de3074e374c2cd82012e75048e192865b02464d8cbb98dda8823181c31543b5807e0c9432d8f0100ee376c3c1806b22360ed21e0cddd03ee5f121dac251064a4c0c7808ddd2186376a091c4b71e0238da08ec495022634fc1da8ddf1be2378409184111bb60acc190865b078218bc3238de70bde37b408e86338c72385208ec11d1bde00ac32145ef9be2191c6f3862f092a044c69f83b51bbe378409184111bb60acc1908dd70cb617bc8048e550fa2033408e82291bde10d447843c1892a044c69f83b51bbe37c46f081230822376c1598dd70cb618cc1e08ded00f61e243e8879f0986379c6f2864d1bc61d646f7811d03f239aa3cfcb010cee0f2c0cb83c915d22ae40ab8ac9086a0dac1c1870b222118ce25585ef0cee1cac6f6441181b2192415583a70822374a24ac5491be2094424a8df10a9218ccc1d8dec8ca3168c321c1811ba518ce6f88de1076a377c31986431a7e0c8403181231bae196c2a482510b5217bc03d87890fa2379402086510c9a378c72180ef0f3e02440f98dd48f3f152412880ef21d604d487146518cb60d146f1864d83ee04ea321d055032613440118ded02fa37946b18dd31bce12bc2cd8af88c67152412884451bb60accb358d3e824715241289791022e34fc09182b3092b376c222c3430c92496a091c6431bda045c32d8549024618cc6ee8783223612546ed83430889190e08b8549307518cebc88d3f00f617be25e8de4892b094486d8fb7218a18bc0bc8dd30722378c1a284430d9e19ec8f44123af2234fc08b854904a2024c19f9683236e01b40918dd31bce17bc6f6859b00f6468c24a45ef899a4fa224acfbf1bd2386c3178494888b0944035864921864d543678ddd1bb219ec98143b59be2152408c8339076a11142b784559bc2046492984530d5a0d8a222c6491bb6411c69f862f095637940208de11efa11546eb8de301f64d0419687831f9e436cb1b8dd8876b0ce408c927124a655e41b143b387120ec492993011bc50ea62cb935087275e646eb4289866a19420d3d11b04a20d041448ddd0cfa069c6f3864f279237649818ddf054e00b499588d11bd50a261a0826d0a761ac426f824f0512377cb17936307120ec4b43977f1ba50a2612780930682023401283470cb60a249aa901907625e0c6e9888b03f637549a283e725f25d2c17086a706350a261a0806b10820234128862f0c9e190c3268de700ca) (q (ReplayFast.packedGroup 6 0x379c0d3853708d60ad408e8dd91bc237cc9aa90df125a0e9c192862f1bc6374c1008845220218e4249423f81c237ac03582510a8a03bc0178df10c9e130c92c41a781c237ac035802700ce34fc12881a71bde151c86180ef1bba04746f9867d20a212ac1da8dd926aa4f2c4a341a781c237ac01380671a7e069c25b811d1bda37cc11f81f90406375c0bd8dd2847f0c942358537011a196c0338d3f00be00941288845220208fc470879b093108fe192865b00ce34fc02f92970f0618bcb2341a78a6e02340708deb004e196c0338d3f1be204746f98325034e1dc48b9862f007e4d546ec41a780ce34fc1028de3034e46aa070cdf1004e0384073c6492f2d038611f8de7004e0d1c1289233054e0f4492d40279bbe37c401380e11bd6039c6ed8335047f193c3cf40e781c237ac6ef802700da094411f80e70a6a14bc6f98de90672025407740e7853e08fc0738ddd064e022c0338d3f1bc203846f582911bbe009c036849b00be094442287dd1c0e0e241608df3067245a4077890d08825c32160cddf0936039c6ee832701c237ac14880671a7e017c14f808b108a1f747038389047e009c036802504a20b046f4809501de0cdc1d98de28583377c24d80e71bba0c9c0708deb0522019c69f805f053e022c3d288ad2be90a7e6f08ddf245a4f6211fc0e71bba091419380671a7e37840708deb0522377c013805f01da14b42a8854b0aa637bc6f48df3047e5e741018dd2847f022c3d187f50af5039e0338d3f01ce0ac42ce40e781c237ac1488ddf004e01b424d82511bc20a7c8c880e70a5a15442a585531bb237bc6f48df3047e02349eb832f21920e4c863429f9bc203846f582911bbe009c036849b1be2019c69f805f04a2377404583271f6e1f7486482c1053e03bc29685510f4637bc1c9d79d2762374a14fcddd012a251414f8de885833774045829100ce34fc02f8339066e37cc6f193d92cd90a7e32086470d4237cc33e894681cf16646ef40e19bbe37c40138545098615ca013c49b1bce0384013811d1be6039c14f856f30021154283853f00ce34fc1998ddd0762146c6f48de50cfa12c4273919309250a7e6f2846500ce34fc6f28041095614fc249884b0f1a0e4a073c5571bce019c69f8de50962379c0138de508ca04746f9853f0936019c69f805f092644043ef80e706ca378c6eb833301f60f02073cde7004e04746f9853f1be2038424d87df1bc2378c2b984cd02f237b46f28dd30b3611941c8820119f1009e0708de7093609446f580271bd20b046ee8093232246246ed80e700d2374c0338d3f088a1dd4196829e888b07d410085da8583379c24d80671a7e37ac0138de922ee21248648453088a376c1938e0705821dd433fc3892eb6374a222c453057a379c24d80671a7e37ac0138de922ee210c42780e11be209440358d45066a240422291890d424bd46f98091065619f44738dd50eea068c4e24453804e37a46f38deb08a6155e89b8dda88a7126c0338d3f22ee210c8838245064e1dd48b48de11be64f648b3833722bd009e6f38deb0a62019c69f829101c2017c0128251012a46246ed802701ce37741b291691bc20cdc6f98de327b25f143ee88e307120ece1c897a681cf09449fb9190804f038412880952312376c6f385310522126c0338d3f00be039c6f9833901de009c0348dd30582377434a82e1083245046f142c18a62019c69f829100be37842208de327b20e44be287dd1c0d039e29880671a7e12d4148849b00be0cbc07382b11bb2378422884411bae378c0fb85991bba5944be291012ef90a7ebd58de281cf019c69f82912ed103866f380ed01c20d8c29680ed00ce34fc02f802504a20b8c073874306ca0bf41848ddd1bb2022c12082b11bb6378482584411bae07bc6f180fb03ee190c19487a31d3244cc3fa829f05821682073c0ed0765038624d8de700ce34fc0708deb01ce48ec8b4854f1bd245dc425878d0cfe00fc6ec83090761039e2968de700ce34fc24d80e11bd60a4425a876b133a03b46f988fb1bb6039c6f4854d1bde48dc6ee93c507670d941d8c4531bc1039e2968de70936019c69f80e11bd612d4148899d0ed637cc47d8ddb1be2137cadf855681c3126c29680ed01ce03846f880671a7e094408e91ad0a8637cc1b18def1bd25ee417192530762376c1d98dd9246a377433e88b087674f5c3e987c4876311ac3e184991086211c883906d104a0ecc1c487b5076205946e943b3a26658bc8b843b18f6a0ecc1d883311bc51f0e01282510f851f1623582e327ae08fc4de87db04ea12ac88386190cf2459c97782fd1bb919fe25a97928ca3156425d8e6908ce5e4c3598783106a139a2edc67f1bc5126e2ed8ddb0c5e37c424d91691be618dc6f3865125d21f146f58fc924de0d823e2c49b221637c424d91691be6176c6ed86371bce18bc32892e91bd2019c69f8ddd1bca19f42ac853b008212ec73493d10c3219ca328c5db1bb637c424d91691be60cbc2618deb1bca1944128806d23223774317962b1bd614d414880671a7e37a473484670cfa139c9ee88508ca315442a58def1bd202343eb449b8bb6376c3178df100ce34fc24d923b06c637cc18e8337066618dc6f38de5008219447a086768ca337c40338d3f0956130c6f582910a6a59441c9d3410725126e2ed8ddb0c5e09441ad87d51bd6) (ReplayFast.packedGroup 6 0x1fc0338d3f001e0ad415980e11bb2091c6ed400f804e03c40338d3f00d2374c6f18201001e38046ed400f80fe019c69f800f007e3764066c247004e0364152400f80d2374c6f1820100ce34fc02f802701e2438c03f8de300d2374c01380d90116000c0078ddd019a376412480e101aa1e0c86d80e7125a376a073c3910525038601380d900ce34fc15982a51bb5035601380f100ce01cc69f40cd80fe01a46e98de300ce34fc15a80cd1bb60e4449140cdb05601fe6f1807f1bb63794066800d00060e240348dd30402009c07880671a7e03546ef81191bd612ec9b0807481ab03340448dd501163774006838900d2374c100802700ce34fc012825101aa4c746eb843502be450c3db81c308be0e2a06acdf101ce4d8a066c38900d2374c100802701e2019c69f805f111621143e590ef019a01a46e98201004e03c40338d3f00be00941288deb263a04646eb8ddf21ba10d493e8dd52faa5d22066c0670c9a34fa03fc38900d2374c6f18201004e03c40338d3f00be38041598ddf023237ac03bd0cf00db009c08c8deb00d2374c07880671a7e00340af906d1bca1e2493a4069804a09440b697bb00da377c0348de7004a09440b6807f0712009c07880671a7e017c14382b3064201dc31b81671be637ac08d84b5046605e403d85ef0f06436cbe88293001e1d6438b88451bc63b7c0fe85a080ef01b46ef832100ce34fc15980691bce0094128816d00fe009c07897571c2901b6012825102da01b41ea8de280db009c08a8dd7023237ac0348de7004a09440b6807f01e2019c69f805f03ee01b46ed80770c5e18dc6f98de52f9e49d46f487871c364f9203bc02701e2019cc168d3e80db0094128978902d901a6577802504a205b403f8389004e03c406d80671a7e01a46f5931d0232375c0ce8ddf074e0e941d583a11bb6378ca9982b3064207dc317891680d30094128816d004e036c033806d1be601a46ef8115033a0eac1d097612a6501b603680691bbd01b60338d3f1bda12fc012825102da009c07880db01aa034c08a819d07560e84bed953308e61e0c46c8037007201d2034c0670ab2009c1a397bf0235009e0348de70346009c2a897411bdd009e0d180e11bd601a46f3806d004e01dc6e9820103f6080c6f18dd51bde024482d979680ef03846f580cd00d2379c036802700ee376c19080671a7e0acc012825102da0e240d3878321b6431414982991bba001c31780932c5603bc6f48de5067e19446f941a781c237ac0338d3f004e01dc6ed82b3023a37920d1c0e11bd603340348de7004e01dc6ed832100ce34fc159865b1bca010425d91731bfe0234349411d808212ecbc940e1823a069c0348de70522038209ac1f51bad038609a8de91be601a46f3854504a201b40d380e1047e4c5c6ee867d00ee376c12280cd004e0c840338d3f056600947db87db220e213c16383cf0ade141c27485bb034606a2070c1351bd2023407080691bce069c148c62f2ce90386066802700ee376c19080671a7e0acc32d805f01c108fe6f1820503ee37bc8ea8dd6834f01a4be38de6826b01a4082c1a71bcd033606681351bd503360828def004e01dc6ed83210cb6019c69f82b3019a12546f180691bce01b429a852f1be637a404a905a826b01a46f381351be614ec6f481a7af8e417a09ac1051bde009c03b8ddb0642196c0338d3f0566033424a8de300d2379c036813520b5041601380771bb60c8432d80671a7e0acc06684951bc601a46f3806d04a214cc2a085391bd637cc6f4834521e903360128251034d01a6012825100d2033408281a780fe05b2034c0771bb601a46f5816700ce34fc01382b30642196c31941678c6e048a082c0691bd60414091c11d1be504160338d3f004e01dc6ed8dd300d237ac19082b30cb63c0429f88870956168c8288dee81c33a4c8634069890e009c03b8ddb0642019c69f82b30cb60944bb58105096a14c46f980e11bba024c19f80ef00d2374c0b388ed0245059e10081a71bc5038603b8ddb00ce34fc01382b32ed637cc243810501c2378c1a28167034e374c92680911baa07fcbf841a784065fc20b3c0771bb6022c29880671a7e12d401383210566196c091c05f0245038603b8ddb048a022c29880671a7e12d401383210566196c02f80e10247222c8d540e180ce34fc25a802700ee376c19082b30cb65f0c100867e80ef009c07083431be65e5407083411bc60cec6ee83431be60c74013865b00ce34fc0d384ab047e376403b8df11bc2130c2668de71bda37948a2812280ef12ac19d8ddd01160d046f183431be60c7432d80671a7e37c42618de71bca14fc020807722e61e0c10281fd03ee059c6f78dd51bae28646f4423f8116017c01f82b505ca090403b87830f16446c403930322960d6420386b51115069e6f881a7233a379a0d3c0671a7e379425881a701c20cec6ee8027068e08fc74297fd1bb108fe0338d3f1bca12c402081a701c20d0c6f9853f0676377404583411bc60c7401386431bae08fc15a8dd91bc20644091423f8cb6019c69f97b722e5069e07083431be614fc19d8ddd01160d046f1831d004e196c0338d3f0c5e3794020846509624a2c317853f0cb6019c69f805f1bc237942589145092637b48808181108a08046e940e180d6009c32d80671a7e017c12880e11bd643d46f4808d047e))) (q (q (ReplayFast.packedGroup 6 0x45ea4cec3470ab21b5a4a3c94510f11cc62db8730928b1ab49dd4923833e4afa48bc6f70dde53b42e68f749203233440d963c8c3b1d9c30e48fb865e0a6a478c5b3215923b60a9858e91d30a8412c48e78a3e5422471d3a9244a1632470cbe7271d2366991871e919304f4aac48ab8c0a5852424c4ad1091221e2fc953c90a71014b1e81c523b9213637e85f920ca28aa424c5f90c750a261448ffe906f15fca3391e0901b50ec46686611195200e1388e9a90031aa427885288fc71cfc34f869d0de61d342e947e18be6175c2e982110dde1d8a3efc5d70ba6499c37786f329da4c143b192fb0d411f762f886c726151f6e04c85e1204e0bd23ebc6c124fe1a843538f308fab0fe40d995008fa7183430882e08f8b022c88f47c385ae09623dad44525e11e7e1e493fe8f3709aca228edc8c3b18743af47758d4a4eea3b8c4190c3a53b23b5c28d1e79104635184108dd70a7c34d469384d6196a33fc76707ea5aa233ec047090258d404e465b8dfe5532328c271111e202caa5464d81ce1bccb0e464383ea088a320c5f90e121baa31cc57f09ea35bc2c840e18c0e039c3548411144a092402b830101c118ce32494b08c3b1d9c22d84592bf21d722f7c473094117b61a092308bd314f42cb84910bb75b542d645a18e2a1d7a2ced1d90ebd166642187850922030c03a457b8a7217a22b7c1211de9155e29c931a8a3703ac9a944e980b2015c0f6449b857e53c224ac8670dc21872243c3f705a25bbc014941688ab04ac0dd445380aa02da222c6a51ae5101e30a80e687ab0f9c6c5427f8062007c13f43d1a58a18a21e0c6a705a20fdc18c43b5911e202c7c1861e87671bfc81f43b197c62afc5a08e9d17c90eae38f835522910e86370902c87271c1465b43918bc21cf21c5c3ff03d10cee2f0886685f33f047c283d31db10bb6aa486d4858335641f542b38e0a1c0c65d406b812a01ac1a19430854b02542a6933c853f1cfc3a1845885330fd422d4295842654e2149c3732bb90a46ad1869a851336d425d8dbc84a30ff41fa81b8847f0bb40d4d1c90701069e35986d283471aac31541678d62342a0acc26b176904d6733962082472034a5d411b86aa3a92082c6a705a21a7a073c4f52485038605a80d9021a422416d40d58e7e033e2918529019b043405a407f815e14a203bc6ad2b2d01b637a86ed077501a629982051115019e1fe845c80570844aed40278a3a4b840119420804b040c927400f89de001e352927e800b003c1c4802b1bb601a46e98005004e001c85e8dd93036604a003c067000e00140128026801f019c0038005004e003c012cddf02360c94091400f8056376c00280691ba6009c03b8de3001e3774c0d8dd9048e0a22007c0771bc600ac6ed800f00d2374c0338d3f000e009c0788025049e01b46ea9119007200fc6ec82f704f501de01381191bd600ac6ed800f00d2374c0338d3f000a033c06580f106625c3c6f980730f065d646ba406da68a4bdc97c402b9bc201a46e980671a7e001c01380f10056376401f8005065a378c1908ddf08820c9c6ee800f004a0d8417c8df100da0e2488c8dd503de4d12036c3cd0e56065a015c005065a378c1908ddf08820c9cbec400f800a019c69f800f1bb60c8419683270562377c6f18ddd1bb2378422097d6801f0014067802701a6019c69f8251001e378c19198151bbe37ac32680d4801f0014067806c800f001401381151bbe0c8c6f1831f1bba0c946f983212fca376a002c027000a001cad3931c800f0014033802b004e046c0038de9001e0412003c0691ba6019c29d8539000d00ae002800f1bce009c06d80d904a20464bb68deb1be614bc6f4846f240e37c2007c0691ba6009c03385310a7e14f46f5931d000f37cc0158dee800b003c0038ddb000a01b6bc080691ba6009c07880d900ce34fc15282ab217e376415a8ddf1be2046408a864f1bd6375c6f38159119100160348dd3000a04d400280691ba6080c6f7800f000e376c036807f1bbe009cbd9931c800b003c0038ddb00da01a46e9802701e2019c69f805f21c6001401f90e91bb20e24066406d80d2374c01380f101b2019c69f802504a2022c04480c5000600346ee8dd500e6093c1f393450f064be4882826d0d4e057c97b8e8b2421001e00780691ba6009c07880e10866001c3c480e70fa23cd46eb400780da009c07880671a7e01cc03b8003000d039e2218de081c303846ef806d001e039c003802700d2374c0fa8dd7263a080c6f797b3001d01de01380691ba607d46eb80772639001e0708ddf00da01a46e9802701e2036c0338d3f00be222c42290e31a8e1e0c3ee800700f60a54255848b0c5e129c6f340e780d2374c01380f100ce34fc0458089018a37746ea8d7d0fc10386036800f00d2374c01380f100ce34fc08a8dd703ea1f846f08389088201fc04580892eed01fe0348dd3004e04546eb81f501e2019c69f805f2f72438a036c00f00d2374c01380f100ce34fc02f82b31bbe378408c8115088237ac6eb81f500da222c3c1807e80db01a46e98027022a375c0fa808b01125de4036407f804e01de07880670bd9003e0348dd3004e03c40338d3f00be378c100800f1bbe04646f5807f1bb60e4403b407f801e377c03f8de301ab019c69f802700d2374c08c8deb040203c402f962f1bba5f143c3973c801f) (ReplayFast.packedGroup 6 0x100c39d91bb0b5232746b88833086e10e41ef8d2903f204048d6842b084e327c33f9427257e4b0c0b692fb20be33f468a8d2523860c7c29e801087bf34ec201873b1ae220cc21b8c9f235a1cd43a887591a5a1b44693856b07be326a8e1cd292586168c82f8d24a37732745e58c9f0dca1b648cb90a6a08f1b9436c8d4c9a7719fc63349f38d8227ca1efc4f50d4a1a741ef8744993f1cdc6484bcf88521b243ae4b7588f654bca87467f8e6e32448dd91ad0be246f433f83cb16e919fe00d84192e1a1dc433f93e10de24cfc16a8fe696eb1b941e28b750b52429c09e904696eb006c1e291ad07ea1064b8691bb0be217cc8de87670e7634ec22e83472c1a2dd46b88813181a2dc45e594bb15f92dd637286e1179e2c145ba94d504c6203c44987fd0efa3b74a7c86d5193e059e15e81669a77006c3b38239032203bc69d96050ced46f639a8c9aa37746b43b384190ec20fd475187350e6e4aa43458c9321ce4b0a8dcc6c1235d161e27a86a5259a175c81c85870371352e20e8d4aa36f1a9c3a251ad8e7230f25a9c3f907fe2d4a8d5c2cd016646ac23a926ea357006c1fc8d75006e0f9caf04efd80363bf496582cd213d469e30686c10d361cfc8d751a58d5214aa8d1c01b011e4fe28d0c3e70379442e08a910aa33b0a8494e4f0d8bfe3c328ccc36b232f04f46a651958d4e1a6a8c9c737271d4646383932084570d449904225845602fc112518f8d461d128c6c6b32a1d3aa61fc8ea8a3171aac81d51838d4e40ea8bcc4052baa406a8bbc13d29b9459e3819166a2e71acc5f751718b6a162a8b7c88f10165b5c76e51678d6623628b1c7372c1538e61b58e38a2bf1cdc831515587fe02cc356831aa2a302fc03a514b8bf2559430f4f2b81f603f48aa4f259e4a18dc79551498bbe4dd28a2c60d22871b049674445888a1bcc9665141846e528a89dc2d707e144de35382d125a20fbc37a87450e9e3aba898c6fd24ed44962bf9020a2471be41f496588ee30fd420c94c50ee1447e2f892be99ef57dc30e446d88da372467b9002a2331c0c3838ad4a22b1a6434f833f2cb1377e19e8dde88db11b4b978dc0a2230dc41b68ba6a20f4d8c76f4d1f9a3e4b8a881cf130e563c7a87fc6c113a535a63548d688e631c4c39848b3aa7e22cc36a455d8d6a15743694feb9fd61b4a3bfc609217618aa313c60b048e189a1cbc405072e1dfca1d50fd843246ba723c05101053826a3b94a4800b00140e581c71c8d001600281c51c11424e0d09092a1f702448a850f99c5a073c77d50f18ffe575a875c515008e12b423283a92d9a120a874c5f50ec50046b9d801121f1380e043808d1c05437e2e5854d2b79437614990d18582205a24bc49702c143161fb83ea9fff43147ff50cf8a5e14342b2913b013d43360458087011a385a863d01f0b2143163688faca187019429f9102a17f37742c750bd8096121284fc5870b0a00da84ec705271d425e0fa815ea0f72ac41a98af4a0d3014c14050658e861cfc21394bd28821d72287c735111e228c4538ebb0a1e26ca82ec70322614156082854f1d5d412e02b8280a08f2f2c64e9027a6b63532161c245064e0b0a806c6a70c2a0b3c34d500987ee0b448b542c185820fca4d1c54f13453bae0498eea9ff30224892415d8a5e040c0ae91989fdf08441f297329fdb184c30a8ddc9fd714243404fe788323f961fa83ea9cef07e41018e769fc301840318e889f9f3f7c9f58f588d1b1bcc34685d89f9b166c7df4fc9807a03ec0394fb781160c7c4224fb5823215ca7d9cd5123263efa7d7c7670832019a7c1c2d11a153df605986ad242d276e13594a713b53d9612d91269e0317e45154ef58bde1992755c58b0de65852752c3ff15213a4e39c86ff114d3a2e167861504b139e633b8daa9ce31cdc39c8bb29cd71bf49ba4e69880a4904b3b4e61842606f272ed397213e379272ac4051c870d54a2e4e398e0e353271bca731c2b177c6484e078df63d92700c6c124fd37fe08791b49be719a46e64df18c0a068a6f7c54f09f91b16362927e9bdb130c3124deb8342545440c41a583960692402c10106b220141144de981e6483a6f3c0f5013d3796202963c9bc70db46aec26b130d231e7638ead1d7e39c44638d5c9bc30cb41948f3a9bbf1bc437b9226826704ccc0c4ddd8296054c01b4cf183e633c23ebc60d0fad251e3ba89469bb707cc92343af82060eba0b2c1f502c9376627896fe9baf0fdcb42496b8bba25aa6aac08b2d1935160188d5483fb03a46a241a583fa06926a8c5371aa13756284980a91db16d44764dd38a625d0a32cc659301136f6047918a9b771834b474db781e658fa6dac03b2cfd36ce2a192ea9b5f165c8dc4dad838a3eca20dc3c5083536ae351923e9b0f021cb1c41c1841e07026bec4292bf935d61fc95d89ae71bfc9ea4d718df64ab26b1c7052895356638891ea9aab007cad84d4782a2562a439c6ff10e5351620f952a9a830fd484b4d3f8be6513a67cc37529392fa637d86ff17d123d608488f4852b173c14a482b80b220aa678c0f52e2133be0fd965e960308c422b4aef85ce5982574c33f0d2a4a8a54fc5eb11021f2a4ebc6ef1c710a261448db5096e12cc2578db285130a244eb84bd097236ea4ebcfeb097e36ba144c2891fd9269e4d38fcc938b05540a68d6686830d0415549bd8d0a)) (q (ReplayFast.packedGroup 6 0x1784608533da8da2c2a996c059006d4cae2f08a8ca6471c143838c1aa63f177466652118426484298ec1a12d8929ee54385dd14f532a62ef8ca8a637098ca055317857e1c82988c1850316116a986c0e9296916962bc85a4a6071c143818bdca6035cfc90f875aa5df10bcbc252eb9a16486c36384fc866b4d8c19a43bb8e2e0f141dd52e180ae01640f752dba39607ba1e8c14d02aa0f42965c6290de6162a19ac2a7066a0c4a8fdc0d901da15c221ec43d23f50a469b18290a58b2a342f08cb0a55b0cd4b31529d81b603ac11d4c898e72322294cc3fd28b54a5e7ae869ca52b407c37c528b87fa07ba93fd485157d49f611b81e8a4ef15fc37c52658342408a927d01f23d50efe0c8817b077d480e21680eea14302c490b504b8b163d262c08ddd0b253aa630886f30c1e42fa72ac31320960c5a70ac5450bdd37ae10c80ee9ae337f42aa8e9e9a970f146a544158bbe37aa14cc415053134ce2138ea8992f15549014c938d9a1b2c0774a77883a29da644c73518c12f368de86f894e30fdc7a44a6f991229bc5384a419482177c5b74bc989f61a62581c3ff15ff02cc0f541c9839244d257dc6c3278e152c93f4af99ae249fa16fd35d05bd167e1b982170426167c1e14ac9a5560f0a55cc5f3276e084495f4aa38bea1672406c5f90e061bec4064a31946236fc6994a778e2e0f1430e4a75acf61d72531c88d1132554252bc7150ee128c6633927d249e34cc246867314c6325c3b28731050628c42ef927715f62f241aa948d04d629d46494a31949e295c5188355291a09ac53b8a75932a1b04a904a63a4fa34cc24686730eca1cc4531801115921bf453a873d10fe219c409877d15fe2ae49cb9437027a2a8c4f98b030bf6163c9328af895ff0d54ab190a0959300445e68aff0dfe0d54a5b90a094c7298c63345c58af21712531d24f24fa4a2c3b2873114c630f464b90ad1c2a1bf400888dd221e29d42028de52142068457d4a7580222e7c3498ac894c7298c53a8a4f14ae3954518528b993a49f49278a73251230f42ef8c8f19221c14853813d2c822f2a944c011271e1c146474c898bbe17846444a6f8bba29ba940c7151ace1be293ec5b71a6538863608e20a4ef295c2ef8c0a991729cc2f08c8a9c430edc25096a09b37366c9b68e20a0cb1d043ae4fc58e2a1b043b14faf9f5e1064b868fc52cb63f4e0d591dc9f8f1c5c8324fc588320c2c1828faf03b25c2a714d0a70b1a160cacc4e239c523f1428685091c453f167e285151c4d38a67148fd30a223f1a93ac41d2e264762938c75f29121d72933c6ef0b2149962bb8872a4bb06cc92e911f19fa3c0a931c4f524b9496e8aa877d133b26746ad5259a86a4e5c12d9257827a48fa787d4d91e1d493ea618d32a48f0afc35994f1263e543a699cc971a663272694c4f51a5149068de83bea47f4bcca1f9154a47b3824794523b93c640ac5f7523787fe02ccacc5235859e1a7a692c3ff1a4948ce1a18762805757342ce802b0ebd47068e08312a45b5c142f74ef58de61bdc77a522b88321d9ca7695250eb948467b181bb06f653ba907c10b0175431e44b87eb2025006e00d90c69dd7006c77550fb803643ea67bc01b19ed1dc600d8770a17f006c85f4fed80363fb2415c01b1055377600d8ddc938b006c4e2461d803618721e8c01b07a10a9600d82a49acf006c6b350f5803643d2072c01b01c9208e00d8822a407006ca6d51f980365bd28f5c01b2b2147a600d92c4a3cf006cb3851e5803653ca8eec01b2c19476600d95f6a3af006cb0050f3803643ca8eac01b2bf135d600d8d74a397006c98651c38036566a8dec01b2b4146ee00d9342a35b006ca0951538036532a513c01b144d44de00d933ea1e3006c99650c380364a5284fc01b2511416e00d905a81df006c0774037803600da80fc01b203d4116451889a9d5f02f47574eff84b6503a6b8d05f0cc934f635690749a77006c05992f31ab6586487981ec9a672f2cb4f8afc9a6309ac2fc836b288e495a697c2e12cf20cf43ae4d2d8c1a57ca20dc0e901ae0d8c20d4d2b8d4a5aca694c6a51c01345668a938c9a4b1ab4059831881c71df407186d49a330afc80a4d15a1e2225a689d6a11b76410c3eb4cff8c1a1b043504cfd87ee44da67dc2d128fe041264fd3a30b212286ae491528fc71f8c1f3961c8fc71a9427a87590d390f869668eff0de60f8239dcedd06aa559233fc8b52a1d0f8627a80e72cae175a1efc01b213e228401b42e987f24b6a156c0bd0df1004600892d9193d004664f8011050716dc85640bd8036472a008cc9f0afe46f41418011017a1762141c01b193e4e148de8fed0afe46b43a182830bb20f8434f4283803646b464f93850cfe46f47f681530afe13ec6ee94132e021be438b8677079a34aa05ec01b193e4e148de8fed02a646b40da81b30afe1cd400892c3020a17c41ef86f906f20dcc1f283e9244a1f8c35080e7243615ac5e786c1017a0a0c33780ef055a33fc69c8d071a3233ec6978d3301e23f84100852f04820ca417487c487bf006c64f8011258617c49c28fed02a646b40da81b70e761bc438b87150eae1d4c91284a707d61a647b482d505ae406428c904501de00dc69e8d131a5e33fc69880f108c60cc410086372185004600d8c9f270a054c8d684fb1bba504c16b83eb0022062c85640119a76) (ReplayFast.packedGroup 6 0x1c7c466880b17de4e5c09e92d929fe4e42640c0190e0e320438f88cd11ae202c4198cc124b22fba660cc810032330435587070e3e235c41988cd1036233c1ff815117de4e2412d942919661bec8b18c5b24ba333a660c019196600640a8903125b23302818c1510e0e1c7c466888f27221b8489a8a2b206144d6644925d19a940c6a6f8a30990300646404f2b93d25b9c787c27900353a9e7b38d7a995f096c9c44b3784664bda4f6c40520f911a69c289ec80331c1c00c84690b521cd4a3a858b179615fca6f8ab5a9164e3a234c0190b521c1c38f88cd101621ac9cb42758e3619da00cc27500321c1c234871f11a6227c65786a92e322ad4b70948b126a15fc96c8bcb0296054c8f4961517b23c345f6871510562b04a2e8fa4956b32bc35487070e3e235c41988cd10361fe40a889e92ba64b6412d92171efa025c43c8ab506aa10dc17a8405166d32be39a94470e0e1cd49c787ada3be524a1ccd0310ebd09d600c827526c21c1c38f88cd10164e5c09e938904b627a437d83992e06177c96c8ca687331c1c38f88cd10164e5c09e938904b627a446786fb14f2458c96c8a8484eb006423487070e3e23344059397027a4e2412d89e90c32070c13a9361073221e42aed1df2ba10e66383871f119a202c9cb813d2712096c7b54275a7121c1c38f88cd10164e5c024836b1196205440d9317080a379439094530732049c12082750f5a051200cc55d0b521c1c38f88cd1016233c39a86fb2652006449a8593027a4e5c634d48b10cd186e0a883f72b9e31a46ee455d88d21cd42ae93910c3632bc5f587070e3e235c41988cd10164e5c5458f0f171d32be30d84690aba21e49a4461ba26a1576234855d17d611a42ae87350c361c1c38f88cd10164e5c09e941d1516177c96c8cca8c371c1c38f88cd10164e5c09e88d710661cd492c92d9195d1576383871f11a61df446688a310161cd438d947b2ade4a8430d804d04b64f7c1e6957128d2522c356893525b242b47538a3102ea06240c28efb1b4a3a542ae84bb1e5607d4a949321069a438a9efc7072ade096c39a871f119a202ca3d861b0bf6228c44793eb29be512a89ac7071c1255ba130c4051bca071489a40198b522d9400c93e504c12d965b28cbca693315c98b8b8ea6875c64b73904aa3db58ac26a517987ee31a2637c7350bf6534c3bb4469a2f211a48f68bc10e0e31bc38e88cd10161cd437d9397286a04f412d89e928de229a8f6d17918de2f049f48c7ca2f311a43838735126a32de536938e98d30de416683f12e6a11525b2c5ab14612d6e753862c9183096c4ce446988d2537c637446988d21c1c38e8151118227a412d9342918331a446786fb22c64b646394773868e5a522bec57f2b664afa234c7070e3a2334451880b111e537c6338c7d0bf64e34a48825b18d24fac5b2439b90d6381a130c7070e6a4e3a092ca7f0bbe32da00cc7070e3e2334405939727120124465881506d60e6c45187350df617ec950932f04c204949c888c1027e167c2ef84690ee600642be883f0b561202092c0490e3e233445187350df617ec950932f04c22304092846923da4c62572d01f0dee4f7c166828726924312557d435155e514ca5d8b5a955f2abc8bc8ae4a8ef1aa47d2546d84d650d2a2dcba7184e516c568545d8ab254a2a2dc5fb04d655eaa2ac25b027a27a2a29c707286a1dec15794f696c30d445b053a5a2aa442c6924da386324e9418d4ab59536368c55a545182aa05348f4544f93d258540aa814d2e3247a2a25cbcb29222f4a59cc73529d12a86550973104ce2ce24cec99d22a9511ea34939096cb2f04a1b8b648a1726cc28581a6a88b12c46d25441814e03ba9efd01f059a4f7aa1fd84509493c3e0e8847a8c37502c30d8f0ea8631294238858a90931acc42481a6a84f23c4b7b4fab81e63eaa2cfc6ff2e051096212859e91f31bfc47c527d87fa49f293ac41924e93bf64898efca2830fec8a043978e060e5a577c0f315dd0e8636c83a08f3b15343ce44778de611da9fac10327e9089e0818226a33b18448ce51a18422468267dc3f719f5508e39a8bee9a8b00cc6a24e038c125a6a6efc0891c050eb61f18dde82670eb409946618dfe1982a10c6ff2da1505e1f396b8a6ef1cd49bb44958dfa1252871c05f21c535f60748d7c9f57011c7d5541383fe5632320c6fd0c8115ee0fc857aa81f0404be5402583f200923cec4752d55004e196801289d70ac43ce447788ee13aa9fcc6a72dd54fde37f9446a7eb14c4b11422783f2089a953c08d254d26b639c89aca3f3444c8fc51e5a98a4792786c7091e194fae69294232c312d6e2028b5aa7d31c8c466880b0e6a17ec78753e5a15a522a9f1c6ef1de94f7682f8522a52b1c5494a53d98d9633da9eac9ed29d14f3e057805aa52b359c94a53c991ae20cc469877d06a65a9ca8753c7a722309a878c42b085243c29e2c42b2b9616829d9ca8f0bc232ca9d8c7672753106453a535982a20e2a5fec7390e6a2ff2657cbeb195e4d646654ca98e2a4ea20cdc19b02526062566c707159929ee53d85e119514ea6366865ca7471d9c20c85a0a6c31c1cb70535b9516177c6654c198e0a1c1c60c4129833a04a40cd5353a03e45c2617c7070e0630ba9a8c7390e6a2b92991c70326454d2e379945323d11366a0c84d8a687502c5e0533f94b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c69c86770c5e2b048bd8d7329d255ecb70804920161b4c67686d701fa01cc3f687831a2e436cb1793d71a2134e62b5933d29d255ec8058d389a4f15ac99e94e92af6402c6934a5197ae06845285591994e30446159390a657233c8b188cd2e062a12642ccab190a229a285c50b2655563611882392a95562e39c8a66900b0c8c21a8804ab032f642d58bca9ccf09d4733557b8022322ca745501842603ba8a1c6072a02450aabac6d9270d55be2088018aab74d8c14e91c0aa03191c8218f6895932b249e154f786aa459a314c6770c51135eb788c4288db11b426b8a30a8a75404acc805728a5174692985d100ed41eea7b907aaab346ec295555181a6037c1b2972484b3096437c54298126023c06980df2e1143a604994289ebb1bcc3608d13234e19e479890e9093e4b3c169873f20863d7212cc259203d469e8d390df19fd55363608d0aaa975bb48f75203885e480aaa4c5490a8e1d82a97ca3b161e02645584af98c1a2be2a7bc35529ed54ae27780eeaa430bbcaba94f494c7298c9c65515ae6a06ea16ac2d501dd54062749500a3df1b2436380ee86e30dc4b614a07a3de31621ebc3d7140e4dda8f7d44d18b5127e38a86c123721d7424f91eea6bb183435387150d8251fc70090430cc934be9ae8d2eaa231d9c20f9604a9ef0d445b5547f8d8258bcb60947ea437137c90d4acd8e0a2b3245cc6fb1171127e360860d093d4c4e33493129dc304f4522449f893e15343eb92ce893b1274770504593664114a9f544da3b65134a9f4a45a5b22912313c6a305524f7c31354f38e6e1ce45aa54ef86a22362a6dc0eb0371502e0fe93369b271b043538bc89b07364ca058d82a9af1acc9bb52ef8e2e4bbaa69d3af0a51532eaad8866a96f008405a54b5a1ca1b3aa53cd6f09fe542407592ed0ba9529639b87391869528e34f86990d924cdaa3dc7390e6a3192142d033050a1d72874c2d9211e03a407686c921d11a2e345947aa93b06f410882130ebd06b62f981aca9131b1c34c5475a7f201541e047df8fc21f7a4fbc5ab13ed2f264f28093017a2f2401b499b8bea266a2f1c09d0bc61e6285bd38528e939d636d940c834f069c85b8e74a3db47b4291547f8c1a1b0438a8f31234e1a6c2f694d68c9b3794326901aa8f7593c3ae537386e210149b9464d857a067c3265475817a49daa2ec3f128b61152646cca1191a138464a545b87d608441f848e38412238a362c60d0d8a4cdc34f5405a80a14a2a29d5990172035c40b544b8366161427d85d8a8535ba41895011a0223272a06c6fd2819507625484d49fd31cdc39c8c509f2313cc9214ee1893e183472f4e6d86220c6c35392269c8346147da41a59f7a3b847c88fe91cda069472052e9a5d24f347b4540b897612d47d14dcf9b9e502c25e84b91b91502e6dc84bf1fed402e2af8b0a9ff715142b94dcf9ff6402c25d8dcea7d31a9429453e5a0be4cec7b453dfac5e18cc685534ba69635ea9dec2bf20b94dee2c59719203d4d867ec8fcb0a2a38b29a5cf4f096a3d4a989d05f0c8e3da2899c1152be1368619f82d893cb1a6c34e809501792766899931308b92556b3a8da12f4124164f289d9136a2554482972913b94d267ca8f930962363298fc64b0bdd352617b8d489b43192c2394d839b1e12b46c849a781f608a2396c9a70e5a360c6d0458f8dee163a98bcda51fb212d47e847a9a43a4ceca1e472d8e5a1ea292ec0950a49496608b8570a26b0ce436750a182aa4b62818d7192695405ea26871e948b29144f44cb1a63e32c2660ccc11acf17742f08a84998329e4642c5df194d31167868ca2948b5c6435495d3242e015c00d96e7016a036c08685052115290e52185e10bba2912521ca430bbe2dda532ca650bc217745334a659882177c5324a6b988a17845354911a70a24442ef8a049857177c2ee8a7896d32a342ef8ccc90a728dc2ef8b1c87374c246b391ea80330064615839b00322da44294c8194b6177c60f485399020e6c42980190e4623344058c8519823c3c12d8ba714b6492c2ef813d25b2307a787d71913d258540a5815323d133060a8887913d2096c5d3912717f13216b8c88cd10165b9c5578ddd027a1824b0a825b070e2e9a640c39b0032516c5b4c5a916d2296c2ef90ad183d2da6a6f901695e7096c4f14ae5a6464e3a557cf0f1ed52a56a6f901729d1214e00c839b267e054496c94c887371cd437d8867119e1c7ca748ba30b520e6a00cca950032214c5f787070e3e233440588d71066232c40a881b155e2da4a5d8af2952b00644298bef0e0e1c7c466880b286a096c1b58d4d027a2a5443c8ae513d24eca572c70700321c7c466880b17de214c9c88b9329761cdc591801917de0dac3838a0f1a992a5600c885317de3384547d6a51725125638f88cd119e223c24a49bd8126023c9bd4853951e00645f7885306d61c1c9a185a91a9a5154a054853803232045478853190907366f281cd26e9214e3838bef06d6353409e94dd152a2fbc1b587070e3e233440d8d4d137a28c49de885318b526f63838bef06d635344de813d25b25b924ded39100224ef49c4825b256a5c8c1b587071a9a04f4ae9871f1196205435689bd0afe42845724a958e0e1c7c466880b152a51b451c4c8597de3214383871f119a202ca368af2951f320400c8cb3198217845474cc18e0e) (q (ReplayFast.packedGroup 6 0x2e9c383932f176e2f4a609c1f10be92ede8ed88d30efa233445185fb08321d9c7f586b10eba1c5468f4baf80da51ac5d7957919124f1a5d7c3fb0ece106459f946b19c21cd49e34b59a6ea2eba5a7c19314f12cfe1688dd71d45257e036895f167e5a7cb528aaa967f51a470483a095a70afc5da4ac784ce427459f4a6b84ce0e8252ec36b06da2b1a4fbd6a5271e1cdc554495f80da297474f8ad3164e01b4358946b13ee257c36c8b591c1226b24afc06d0e3651ac35889f712be19c43608c89271d257e036946b12be29aa4fbcb45176e0d444fb4ad39bfa3a7c38b83f525ea505ca174a5d80da29724c7cae3131e2b4a52ec6fb1cea1b643838c1315a629745a78b3506a21f6a73acb2717d63c745c74e678322429a535c06d14d6399c5714b5996b20d4445c4e6796b2098c683938e9c171c148c94dcd919a19844654d3985a24fe4a3a801f00464b6469386f52a2a4b42693c10520aa13f214cc3c50531345e1688cfb2e1629c42a78fd287430e8473a938e988f1b7c45a880b29a927369cd89cc988b0d4417a4a79830e164a482c3412e6d1fb611a87ed2ce63614af68187251523a611a80668fdb58bc15494b10682008401880670e7e27921a2c34508b90b7eb8293ae80db01b46f8822b80da08ac69c84110c0a1fb42d490ad11d20b7c314858b0b02164c0a889051bb923a603685a9045618141b993070c561cfc3a1941f0b2653040a88f628fdb10443f688e92e8e1c8c466880b119e29e2474c22b00da181469c8723119a202c38c857f24ee42b42c8949f06d204f40c58d270706345a3f6c06d04561c643028373084e49dc315873f0e86507c9e2952527810f461fc94bc80db0f44a6f806c87a301b43f6871b0cee0f442d492ca87a31c6c33b8e6700da21e447483d095cb41e47754a798df653a4ae8949315ca56acab04335aab60cd2285c0f9219d01b628585a9215a1044a7f806d14f251bc9d98cb129ee4cf253cd38f0e0a1c0c65f450b8e46234c3be889f119a228c20886fb1b9a142c53c90ad188e1cd4a748c450b6a322a622cc452589311e9d99375188d142e28593b329d21ce462d4dcd8e461044115871728be373453c88cf0df64cac8b18cce9b9b0dcc2bf927729c618246424a798df61c8c53c88cc8a171cd428594e8990b377496c4a79990a29e26b0c71707ee109c88394bc91f315e447c4a9582ea062caf449f78e7222e2495c69921be1d8a14fc6f328a21642036c22b083a2a5469c822b078a16d4965829f12561aac03681a2853f0a7cadd858a925735c46fe916d125524164fb890499db007c0aa959897fb0ff422084512cb607bc0a690dc952b2ff430281a3152a08ac38d936b27561d0c53b4bfd952a10445fe822a80db58940364bfd8ece107438b8e9f067259ea5c9c23508c12a561158b93083a3a7c54a8457053e373432483b92b2a05ec0b7858c91d34e14b9593d48c530dd447442df8e32358416e903305be03b477a43d18c521bcc1e8859097272a54208822b0ece107438b8e9f14ea0a7c1a1806d0c552a561e2822a94b7107438b861c8457104400c8eb504551fb63558a5a845708ac20887ed10f22ff45c994c915292e4e8ef87ec96571cdc39c8bf694b740ecb918b2a8457296c11587ed08222e4c38388792e8e55849c74b9384561c1c38f88cd10164b6409e93971581264e15e8d0a845708ac208801913263ad438386fb0e3e2334467880b29762b92595c1a328a23daa4c9c22b0e0e264c2d49199214d264e3f68411003208ac75a931b10f22d5c383857f0d0a264a572cb8522c62de2115c41100323ad438387ed29be2f4c9eb822b168525fe3b3903891c32e8c9c747ed97261fb420888e11a7216a48568c23267e2b92470c70716562e4c2d490ad08221c7c466880b11c225fc383871f119a202ca5d8a432a9e4e3a470c7070b5242b4208946911c12cae3f68d390822446438f8b2b119925fe0d186f312fd2e4e3f6956f17260fec35581a30de618243058cec9a3f51345f64ced91da43a469a4b938fda10445c987070e3a2334676880b1a3e402c2da90ad1486553ca744d398cd2540a5c9c723119a2e4c5684d358b6a42fa68fd46916732ce45f74b9390161bec68f900b1726291c2cf8b789a3f294c5e9970317dd33b64058707267a2b049cb938f182304f439b873519d92cae5608a371616167c59547ed8fda296e35590752add1fb62b587ed1a6a347c90783471a7242bc5a68c1114b63034131855f0132382a857c5a90e0e1c7c466880b297652e269ccbd3174e4f5c8c84d359a721fb4857917b1a6934e68578d390fd942be68b87ec9e3b1c7c466880b2976535499f86e5271d34e639190af2015347e3f68d391a3e34d478e94b9948e2d345bc85e10e0e36c49c8813d0e6e429c5c24f1d8ad60d441318f131e3a3414a5c8c0d19164e42a5ccd050abe12fcac88d6b030e429a69ac56b0e462334405900b148e2d345b88b790bc252e42af8d349a3f15ac37d946917a64f5c68f835116854f5e2af8bca9a731fb42d48723119a202c69c900b22f716a439188cd0df6291c5bc970308222e4a805c26329764cfc6b94d398b52345eabd8b4317a6157ca8c4ceda5b22c8a3f6c7ed267a2b0456687370db21b946a6813d214e2c72566d39115a11fb62d48d27159a064c39188d30efa15ac99e956f0866) (ReplayFast.packedGroup 6 0x28d655a96a5146a1c1c5a64a35951e2ad4b528a3516ad2ad6547873515a62e8c55a8adb88320fd43b392d9262242b2569cba3151e2b4c39a938f0e3e522c466857f1146164494d84df1add2b4e5698b42951f2aec69e8a8e95ab1cdcac54a8f95aa2a3cb528abb0ece1a94954863929e6291c5194ad595762fbc352876725522aec5d1871f119a18e4a4586fd114e4d9c738827129e50cbe27a810519f61bcc1974a47970a177c5234acb8d620af498a4ac7806606ea55dcabb15e6073255dd469039a096c1d04ab3a8d24e3a516c5ab2151073603681cd28d62acc382938f0e6e332c03681cd28d628b45f54ab380da073465e47c386f21f0a54ec6b90c791b7615e9208839b0734559969f0dba4cf4b4f898f027a4b646558a9c8dbb073455996a50dba34e45bc4ab3839a2f4a552c6fb105a20bcaba88a68dbb073436e4a9da71e1c1458346dd97a65a7c36e8739267a28ca36ec4d70dba28b6507898e8dbb29945198737188112561c690ab1aa507360e685e128d25a7c51b41cd945a073424a898f027a4b6455296a52d3e109c1b986fb29fe2a749c793c30dba1c141c9947316312a9624a898f027a4b64b528a2d1a722a765be8e0b1709125624a8a5197de1cd49c788e18e0a2f6224ac06d092a11f451883a1145a34e449a8be10e6e4e3c56388e0945b294451684d71ace42b42d48a0f122928d638f85fb1b9928b65288a2d0df65a7c4c7813d25b25d1c9c786dd0e0a2c6456e8a3524ca2c42528ca2d17de2ee4a3486fb271e53a436e87050b5242b45d88bd714a2408a516ca2d2d3e4cf4516898f027a2a9439c8a9c954b263c09e92d92d3e28cc39b8ade953b3c2ca744a6b8c1a47aa516d469145a1a9c37d8bb50e724e3c39e94e90dbe1c1440f85a9215a4c0cb5a82bd14a20f6a516ca2d2d3e2ed439c94692d3e2b1c1d04a2d95825a945168739146617845234a33931e3dc4a744a2dad4a2d5a470c705157907360e688e12d3e51a2470ca2d11c20734185801914661c1c38f88cd11ae202c419946d153a29ac1e08d5302160d1c8b48bb7086d29ae5358b3c953b1bec5ac4a33ad3e2e82516c8e1039a0c2c6018707177a4d94a3648e1839a5a7ca3481cd092a11f41d0969f00da28c44708baf27212386185801900da2cd469c8b9d0e7223820e6ca2d15961c1c1858aeb1466006437d871f119a206c55d96a51b622a9469c81cd15b528b699e8a2d131e04f454e93910e6e4b6458e4a9d827a5a941858019153a4b6469c935d17262b52516c06d156617845164ab3892a11f45598a3127221cdc49a8abe976f100c5384baf8e6e24d45f04b93827a5a94185801928421ce439b8b4d1a722b3224ac6fb092a1b6c36c937c95c742b45f04acda5b2313a555c8cd11a6228c3be8fea94bb34e45f7498fa08e381a3e1c6150f85249e1ff8d3a8c5300a4ac446118c2218a23f6c60d1a551e76379879c88ef153c23b47e38c263e4232bc6ff2561110649392da883f01548d143bb883a0eea1f0c09323550f7e37f8d3087b3244c1ef432f8fc60f82185c6571a961d9c036865707fa0f643f68419131e4cd438d832f061611041ae87590eaa10841fe81c3086616ecabc8913083e03949ec852d0ce23f7477d8fd903f22a7c11349f78a9e4b0a197c65707fa0f643f68419065e263c99a87670615107e20c842107fa4764048808f2d164832185d03b0616107c0f5498f8cae0f643f6841908420ff43b38b93088605449ac8905abc6164220fc1ef0256571a197c7ed083210841ec806d0cae0ff43b3871b2af235140b6841f06ba4cd419791af0be24e0c8ec432fa66a110417181c30ce20d0448f8fe11df63ca47ac8fdf1d2a477481c832f03ea14b417e830b1f0a38b4045804501ea45d220fc6570fda106420f83d907fa1d9c9cf89050e2a46bc2f891d92282029c6c58e6c920b01b432b83fd07b21c6c9cf87ed0832100c3388341264615fc48291d9223e067c4c7871f119a206c57089611581263eb398d8503264ae2482c0a725311fb632b83d90ece23a481d830b25311a2e17e897e87b301b432b8baf00da195c345871b0d8e1b04364898f0806106493a87ed22322b0452e871f1a9a233409e881b24fa2aac0cf865107b22b8a3f6c6710fda1104482498f8d921d9c474836302164a62345c06d0cae2ebc38d806d0cae2b345db8c110eae106421087670bea46142a6868b264633fcab08ac113ee263a345cf5d0d1533fe33883411b0a57b494c4c11a6161bbc6084905868219c448290b92ce53046a4f8656976f1d9c474876122da46142fa4baf8d5e25fa345ce010d1633fa482c67112092b368ef865692bf50b498546578ece257c1fd8acd0cae4cf456b8bb7175d2b5e1fd971514ed195e56b969f159a257c32b83fb0ece51a48db8bb9175f3a7c35883fb175d2b5e5668e9f0d62257c1fd806d28d6195c56b86d9175f22e41a3939f14ed2b5e9c7873918ad195e6b88dfd1d3e1c5c20e83fb0ece5b3cb8a92f506e650bc21291dd05923bac7b1845d2cf6043c31f86571b092b364af83fb0ece2ebc99e8ad7159a2ede8db935095af2b0499e83fb0ece106459f8bb715ae1cd45664bb7a67a1c1c6d88c1127212ebe4af8baf2d3e2eda68fc26b27112ede5d38d1f176e2ee4a234d1faaf2257a5dbc95f175e5a7c3b3895f07f6106459f8baf17de))) (q (ReplayFast.packedGroup 6 0x1aa48f4862a925b1cf4a2c938e8e5f1c4439743438c0a199c38894d1125a03b41a184a124d548b61fb922d14e948f638783c70ee1381ead58e07101d48b60148b3ea443096c8e8806ca25b0d44146912d2975483e00c94bf20b948363b2903aa413186451851eb9112349a33fc6510cfd311ea778c472a3547261a88feaa38709aca7c87fb212a2244a6a86e71db9419637c82cd1e913fae13195d7239256aa5b3d4bd084e4192578cfeb15e20d445b351b38cce53928d7c27904ee00da8d5c0fb00f52f0e032808d0a6e2112550caa12e622f0c1318b66a347199cb4b46338c6643725d7d717175d27164e28590a33f22b400c4edfaa6e467a535d2c714d5336e66d8c25051a2c92516c3f70ece10645168b3e9bcb498c27a96191dbd2b2e6f28acb20512cf613b86a9167a46666ee8f2a81c71acc071519187ee0cbc3038f8305a2585c3f191e5235a4b44b9a90212afd45f61338ad88f671b4c3d98680a2f748b425048f78dfe23da824c51520920ea28bac0d901ae10c28b0c6472675450612d911fac2a01b288cc52f0a1223aa885c3e5261d441e13688410b4614f4b9c87969ddb010403a96c901f63bb2105c20b041a4eda239c473260128fe1aa8a3e96c30d545b050e9869e548257cc6c115f143767a085ed2879433e076917ca17f58bc74c8310a1734ebc27e50b5866e4312857c34129623d02855d21d26761d6a844c155279d41562c484d4a08f15548d9500b9e9e14f47ab472f8cce1cba7f5c35506a62ab27f0c2cd0c213f4e35985ff24e53ace18c910b063539162d990a49c0b52d4a1e4005800a3acc0028e051c893e469b195b907d50c36186926e9ee319b42474f6b8d5609e49d54f5d8d56182c13b862a9e931bcc8c0901e9e3b1d9481e4d83a7ba360a77ad62b2cea148a76fc6a90c0e104427a94a29ceb1c74469877d034d172e2e585f49ce313d4b7e4d699ad2182cb4d4d699c0637746b44e299e1e01b2705c57f28ce531a703c77d2a3537969b4951a8523091c1484dcd80a605fc9204db18ce23c8a6b3c3f7298134ee2f0957c9a630d8433c8f229a5b1de48f64d2b926a525268bc6c11a59296e1fd8a5a99ff49fca428267168133b6a02856a996f35c42fa8dfc8f67156426f87b2995713ccb0c4c97a8c2470c0aa859298ff1564a2149e786e62ef41fb89e7084e29d2608c0570199300e82f8528966b1c5c59a4bbd86e6109c1c64bb984e229625dbc3750e2e42d41dd4a598dfa29625d8c0db0ad250725bcc57f16f24b64a0d8cf91bb92ebe1b9839a954318645504ba3859e0f6218bc093011e0c5a5d0cf67236a044c2954b9d859a5a2257dcafb1c412e4e0568cec96fb0244049808f2d160c6259bc151166d2de62bf8dd919f22d666ee8590967b1f8c27983010a512cd62138ede9633054471447e19016206c3f04b07859e3492579c1af07e12bae05986a51a4a455416592530a552b760e48507115a070c38d8619079a2b5417183ff01660544a6f81ed25fe19e474a8e2d1cb64ccc08f916101452b5630c827d115a1c6c1e681c929be19e491e4ab58322062c97943d99df20f62536c665098e197252cc86729425032526c57f149505260d7814903d1292e2f895fa948f4f4c40b48ad915a34f4523437da0c220ac1be93ae855b407c1564a47839208d40e488ad0ece251c1fe8a4708ba45b44824a47915a07243b38947084224161fe8151120a07a251ac76707fa10644fc89e729da325c3ae4a338aa2154c3b04a2d9a2e40224bdc3b7262a0b5c01b4979829e5572464c6a5262a1a6497e952a915b072430c830b0d7e1d9c1879298911300d4910480da3de29c23f0c81911922582371cab51ae91afe13e830a888b5ad4b178dba874316d47a4917085ab09c452341c9957628d400c8a3303920e84383871f2d4a4e2412d8a5f05aa291cb5293910e6e2e121d0c3a1039228cc3838a3500322aec38f8e39119a206c22286bf04c25be471c87070e3e233440d826127221cdc62746bf8e0e28d4a528cb6888b1c1c38f88cd103638e409e86a50b7613d4700844504c22b32222cc37101a31fa1d0c1c914661c1c51a80190cf62aec38f9389119a232c40d88150c722b549c783a12df210140ad901b101a5d9c3bd43a1946a29b20e4ca330e0e28d438f8abb0032072416a948b0e0e1c7c46b8833119621a4469877d119a19ec28386fd0742229c12d87370dc6297c5df897b12f22d04992950f203a11ec204840b0a6a040cb3e8865111222b42b285eb0d7e28b45eb42d591a61df427a86a521122894af78559021a1b4c35884450fc21a742f882d4947b040c8f941c9946a28cc00c8abb147a1c1c38f88cd1036292c738938f0bbe2ecc5df840503923792525c7070e3e233440d8bb50c9a2f0251eca330e0e28d400c8abb149a292c38f8739119a4e4440d864d291528ce51a8ba72d4a006455d8add147a278c12d8a5914be2d2c2ef8a3294bf1a941fb82d1078202c405587e3011e46b48f2945b21e247bc277869c94675a945a5873714652966b528a3500322aec1978b4c947b28d455d8019147a27cc1978a5f14b21c0c39b8c81271d2b7656e8c8115ba2cac5198ba695bb28d45d38abb00321a9427a8e0117f220346144ad38782125405891ac956b0b5c8f24a8f85ae517251acabb1a7a2ad451a8a8f0e6a5a945198adb148d) (q (ReplayFast.packedGroup 6 0x139c17182eb05ce19ec78492a31e75321e02f8d7b0102417a57bc69701363d4c0788aef90ba23562b288558a2a3d323ccce4d058a3d4234bcf590d2e12ac8b08f5b0f323d32403c1cf21aa58423ccc09b1ea612ec6bd81110da23cf234bc09b0adf3d4c7a784ad1e990d668ab81f5025305fc741410d9f120624726409b81e204340898e0d1af600ec09480751356026c7ad81191e7a044c6bd810d1c1a04a46f4959d007603c403a84ab22c104a604d8f5b022604a44d584ab22c23d62094c09b1eb6045c774856f02510b160e181c71d8204ac46a412982323cf40868e0d022635ec04d8f5b0f0a1e4434b8799058a0d643c3805f022e3ba40788129100e3cec7db8aef2016070c0e38f8b1d81201e283809b1eb6036c34a90ad0a011e669b68e4f05c60b9c78484d995d23cea162c35920be11bc3c287910f06446c04d8f5b022635ec08b8ee9021a383408c8f3d01ae130c2b484d9134619ec79d831f15de0b9c0e181c7058a3b041e7812903711a5e7a887890fa21e143c881131af6045c774810d1c1a046479e89a706a649ec7a6435981363d6c08981171dd20434706811901e2034c2b786971c9a0d6426087991ea23d348b094cf1fc61444acf802314624a2c57b479981e2043470681171dd2026c7ad856f0d2e3934c2083588d2f1e243e881cf044515be0fc81f71eae14ee3ac8f4a86b33d3c3c487d101363d6c0898d7b00be045c774810d1c1a046479e80f106b214dc8058f510eb20a547a58ec1086a49421acc783010e503c7a587591eae441c0bac1751d05026e0898d7b021a383401d80f1013626ac03a809b1e9e14fc2b78f5702323cf419281131af6017c0868e0d010e045c77480f10f060d6444581f31d81026e04d8f550ade3d5c7a681191e7a0c940898d7b00be0434706803b022e3ba406d80d709821284ab6905f08c616ec7a8853b0a223a1c2728ec110aa0d643cc8de906a249ea2b7c1171dd207e40868e0d022635ec2a080f102323cf4192809b1eaa3d3402f90010f0e3d64266821f1356321cbd0905f1ea249e417190ba843f36dc6bd409b9e9a046479e8325022635ec02f810d1c1a00ec04381171dd203c425e93410f06026c7ab854103f2222a04dc0f10232044c0868e0d022e3ba47a68d7b007612f49a0821f0f121f443c287910f0e017c79e80db01b20d6476081c703e63eac577809d013608842b790011ea23cec28382e3086a393429f90df266e4a8c7a580591e9e0f8c34b868f1af211bc6f6906b0c490d663c287910f063d3408c8f3d064a044c6bd805f021a383401d8087022e3ba40788359281e222c7a581f51d0604c43c585111ea2173c78281c103862bbc1f38f3a8f17027c04e82e703864d1479d43598a763d442e79078843f1e2c40387850f221e1c79e83251af6017c6b68f09081a393c86b82eb1c9a14440e181c706b23d44760821f025640047c585411ead321e0438d7b007635b48714ba38dfa2372583c7650e1e50f4918875c95ff1d944a346dd8ff21b7434d4629869e098c466862911ad25064a08e9c9393575c75b87fa84cf0d441338d1480ef0a9484f8076922b07b415e936e91bf5a7c570480186da1c8c48a928724ae235a392c8191012443c1b683ff1a4a455415e834707b649240cf821d15fd19b63958fac8c631c4cac243158d4e0ffc18d8315015a2e8a314c7f9101620cc17a94d5070e451c1b789c88ba31acc643442d8bfe535a119d54b0d9d05be81e816f25e60ffc57f812b012234f405982331a4a26348d7913f100218a440b4233846605bc97983ff15fe04ac2168091016617448d788012c324ebc1f492c9261d17460b792f307fe2bfc095842d01221744a7d91e9034517468aa833307fe05bc57f92f3025608cc2168d3d0366174491342338dda068c119816f25e60ffc57f812b085a024405991af1002586431892c9102d18c60b792f307fe2bfc0958091235e380c39282330dda585c37886ef059206ac98a92810ced08ce378816f25e60ffc57f812b012234f40598d25131a46bc89f8d5b1002494c85a881682df05bc119814d085b32ac30396172dda46bc5838036846705bcb768f2a82df05bc6ad422dae3235a20b7cd3d2e3205bc9d280b307fe46bcaef8f7c82df1564119822d1a7a02cc1ff81c30a0e1aac171802f1c0618244009619034641fc87a854321ee4744676866d095653340b782c9131a0f448c49169079a0064672842d0c62237c71286371c1910b66d388df1c5d05be26f80332b3205bc0c19057085a1c5c3a580191b3633947e98c878032321c619840518c910b69d79705085a48cc1dc466d8cda4a3c6ad4cfd836633f292bc25b1066495a738c7fd0efa0bd480e80970ab246926ebc57f1ce133ee67d8dd721cd4c568dd8d5aa623096c20853038af221ca622d4bb04c6203c3fe8c44a4370af490d85c8a5b7098ca7c52cb8dfe1cd49bb86e720c54b1607d91f296f72c3c5ea826316f54ae67ec93331faa142c7164deb8a8e37aa958cbc106a62d0a945d1e92d3549fe2df9412a4fb071c7164df784fa0c2c1fa8df697532ea4b34527387ea0dccb8f8a76a4df055480f526ba93249aa5d4d26b175252645a3429984720a62909d16d242549ae5988ba9173124b637d892c929f0ff44a741a7834e2fba932c3f9298234cc0d79241a482498e20894faa483) (ReplayFast.packedGroup 6 0x4bc706810b1e7a1b441148f5b086a14ea097cf4d0d2e026c01282b51af63bb43c18835043e3ba40008f5301ae071c0978ec11ea204dc0dd85bb1ac90ad610f80251dd2000406b81071c1a0ad40e381cf1d82393409b81bb031242b210fcf4d00020094774813101363d4c07881c3043e070c7a68001004a3ba40988697013603c46bd91171dd90ad67a68001004a3ba4098809b1ea603c410fc111020e3cf47068fd70f2a1f443688f5b0eb246a47a5413183ee07d47a581331d0504be0e7821e8197376c76040259e9a034c06d80d9226e3cf406b90c31c1a043c6bd80010de21bdc34b809b1ea603c428a80251d823e7c9b681cb05c60bac7268f09025a016441591e108c618644b6402581ae036406d90c31c1a026c7a9851501a644dc79e810f1af61a5c9b6800b80021bd437886f701b20b8c17391231e7500067a6800b019635ec0978e0d0212026c7a9810b1e7a000434b80251dda1e3443286d122323d6c7a8846f20be487c32384dc825f3d3409780d301b6000406c82b51dd244dc79e80cb1af61a5c04d8f531b6e4db43c182e305d60b9c41a8f091e761b449518f5b0cf61a546ea8f50825f034c06d800101b20ad477491371e7a026c7a9812f0a0e000404d8f530a1a3d4486f8130856b3d340658d7b00761a5c9a0878d10ca1e143c8809b1ea6000406b85151fae44647c48798843f0b1472640cb81363d4c0658f4f02223cf43688f5b1eb2132c8b040cb80163d540658f4c823b166c0b88e82821b115476040cb821e3ba40838e0d0d2e026c7a98515008e4fd4430883d1d19002e000800b1e9e032c706811d1e9a026c7a981111e7a04bc032809b1ea614c428a853b021e3ba40888f3d010e503c3c7810c82bb4824241411d8196002c08e8f4e82634e64bf5411d9c1a35ec04d8f530d2e3d346db8785107600ec28a8e8c8197002c0008f4d004b0424774810b1e7a041c6bd809b1ea63d3c29880650d2e03c406d80d90082250c03a862f0f061e1c41a86d11eb61d643678f4b0cf607dcbe28dd51e761a547a8400b8002036c7ac84c7263e4872000c09b1ea63d5c299869700023d3c0658e0d004a3ba408781151af63cf401d811d1ea21434005850b0692421a08ec10f1af600ec08a8f3d023a026c7a985330d2e03c40508565210e217c6b6879111760b8c17384d88143026c42a8f52804b021c032809b1ea614cc34b80f10142009457740a1823a026c7a985330d2e05746bd81111e7a0c8c18f8f4b1e7604c4430885f2202213c3c880a11ea211ac2868fbf0aae13942d18ec10b763a0c1f381c08143026c7a980f101b21a5442a8e4f1e1209249518a1f05c60f9c65580a082631a5c04d8f5301e21594283850d1eb204c47a8415d81363d4c299869701e205b443088d4823b3d6c08e8f3d02220454032815d01363d4c299869701e21aec8248f4c82db1a5c3c38db682bb3ba4043809b1ea61a5c0128783043d047604d86d11ea5032e0008f4f1eae026c7a9810b1e7a032c08e812f8da23d6a08ecf5108d60424774810b1e7a041c6bd806501363d4c7ab86970d623d34299804122321424843886110be057415a883d109e0c7c2418a631ba9032e0848ee903f2042c79e806501363d4c299869701e2032c3c1878d0f0e21044328fb7023a15943688f3b08c6141c4d18f5a8197042477481f902163cf4032809b1ea614cc34b80f10196159436885071eb23d6c0988f3b1f6e04bc880811c8263268c70d8645275d04be0848ee9020e35ec34b80092681047634b809b1ea6042c79e86d11eb614cc07885650a0e4e640848ee903f2041c6bd80db01ae124445f85a30c5e3a0c70d8f3b1aaa22142f585bb2b7a13f437c80330e2e05b2065c1091dd2041c6bd809b1ea61a5c078800302163cf406d8323064a0c7c7a58f5b1e761a5406584ff0eaa4eba065c10b1e7a0c7c79d83251eb6041c6bd809b023a3d4a000cf5700022bdc7a880cb1c1a042c0988f3c823b02ac5748f4d1ada0472065cf5700022bdc7a8869701961e4c3c381311e7a044410f40cb9eae000457b8f5108de034c0658d7b0222043c79e8ee9064a0c7c7ad8f3b13461a54283907f1c9e3e247848e4d025e092499640cb95ee3d44065809b1ea614cc34b80f1190e1e0c3c6888110ca15942839655208532ae0e38ec0990f1a5c6db4af781363d4c299869715ee218442f8787107a213c3c88c871e7a042c088821f1c19321e04d8f5306460c9418f8f4b1e76321c7068f4d1aca3f5c2dd85bf038646847604c87820e35ec34b809b1ea63d340208509023a119c6ea8483056a298a57bc69701363d4c07885650f1714247a6400181363d4c7ab80011c1a041c08581091af63cf43c581311ea244647a6478b9af63ba404d8f530d2e03c4001c05f10c221743c38025000601d2098c09b1ea61b447ad962d1eb1000604d8f531eae14cc34b80f1010e000474180610406222c5774001810e026c7a98f570a6603c406d80d901a60004774810f301a35ec02f8af71ff201a47608f4b026235ec01d8f3d0d2e026c7a980f11b6e1e143c888550f15002e6bd803b00be3cf4043809b1ea614cc34b80f101b214342858565210e0b8c173885d1ada3cec7fc8069266e3b041f38f4a8003021c04d8f531eae14cc34b80d915ee20d4012805f0002002c6bd81111e7a321c7a8850d0a16)))) (q (q (ReplayFast.packedGroup 6 0x21c231809b1c9a05ec741811f14323d5c101817521e60c740988f4f2016168c87680f3031e35ea0bac46302f63a0c50c8f570406026c726811f00c2021c7a6804b00023d4c09480f90386155c2998f4f0a96417c87d84ab0992131c18e90e102e9155e25685310a171e5c2d187b9109648a226cc121038a39948e64491a3de3aba23fc4af0bd1118e04d8592869347d48378dae8413080c1a440cb81363934104820f01963ba2098c46f0261114eb69807482533d4c04d8e4d00863d347cf8fd71af61e4c3d5845309723d54094814488a73d4c7a6809b00163932094c09b1c9a047c094400b9fae1e4c3d580f92632005400540a18136393476081cb1af600047a68f9f01423d4a20ac09b1c9a047c0e780430f5e58421f4c51d07d238343c987950f22021c07a90ef0fa233c476097c1082a084c2e7956c8897584474144159e9e019404d8e4d00023d5c80581f905b2455cae1831d1d06083c87a43e981363934283851d1f1238321a4c11f08950bf66d7951726310b9e08f879685b3165c2d181291ea90b1604d8e4d042e08341098e831dd23b040e28642856b417cb159763098e36ea113c4c31eb1087e020934083ff36dc0799244838f1f2c1a5822882eb35ec03c8db72b3e5cdc8848e0c826f1554077407b908209b4248801502c1000e0fc810310c2218c00187870fa236dc03d9667134e38341a58f0922123cf208ec46b1786590c273831d0d7619ec7ad87592cf5026e0ba8d7b01363d4c08e81371e9e3d34b64878d10ca44640e34175823a00047234137826e3d5404d8f530966047409e8c8f0b2e166c2ca8f571d06054410b9225179629cc8568c91166a105461e411d826e3d5404d8f531eb23d3485681ff1e9e135408e817483ff132c6bd96c90f1a219488c8f512c56410c32385071eb614d44754175826e3d347ac84ab1eaa026c7a981ff1e9e132c6bd81752d9107fe7a684ab026e3d5404d8f530bb6374a0bac78910de16b209bc5b502ea141c09b417581363d4c7a68175031235ec02096c90f0a20ec74684811e9e119c0e3d05f1ea105d625d81891af504de7a6809b1ea604dc7a7818920be35ec7a8816d8976010409dd6c90a12119c79041379e9a026c7a98001095a11940a8818908a635ec70680412d921454790409b8002026c7a68137240256947a78f57027606244d58c8f0b4605d209dcf571e9e3d5425788e4826f3d3409b8f5108ce026c00084ab0b6a3d540a884531c1a011c2888481107220fc420878d1b6e35ec26281711e9e3f347414137813604ce00080a18a8615c204dc09b01423d3ca308131af423d62050c09b28c23d542838f4d215a12bc23285e901423d5c2b385f503e20864109821707723b0474181270b3605843d887b9107621c423f8add0b5d04b625b810dada636da04dc507030a026c77440a1a4163d3c2578c8f0b36165c7418f57042e55b204fc59b191d026e00081891af63d3407d809b013e3fec4d5409f81f6026c02080750f0a20ec74684811e9e118c905409b808212ac26080751cfa3d3a034c6bb1eb500ee17e8744804b05ec741400b8a2a19f2000c03b1c1a041c6bd805f02163cf40128f5700163ba40fc809b1ea601a429980010d2e03c406b80a11e76027c17183011ada46ac40287830f123d2c3e8910b04523b041a68ff88143017c0fc85331aaa3edc3e8878704520d548d5409f807638340838d7b00be042c79e80251eae002c77481f901363d4c29980010dea1bc437b80f101b2095416c912307c63b047a5808921a500ee0128f5700163ba40fc809b1ea614cc34b80f10142159443187d1044600ec726800b1dd201a406b81c3038e043201dc09b1ea600947ab800b1dd214cc34b80f1039e04ca005c0251eae000406d80d701b2430c08a8e0d1e7a00ec726809f0f7e04b417182e700163cec76081ff04aa0b640e5812123c504b604f879301ae036406d90c31c1a026c7a992691e99027e06b80d901b6430c706810f02da35ea01dc0d701b2036c8618e0d021e35ec01d80010de21bdc34b809b1ea6034c0968131013e092c4158463050209ec30c82e31e9a145493496350905027e06b80d901b6430c706810f1af600ec08a8f3d01363d4c34b80f11ada3c246da82eb0f0a1e4442a809e8263045479e80d701b2036c8618e0d021e35ec34b809b1ea601646b68f091e9a36d4175914f24d101a601285bb257e01a40e1809b1ea600947ab85330002035c09b8fef03723d2c1f482051e7604c47068107021604246bd8f3d1dd2355421a87d1134d04c6000806903863fbc7a5813701ae06e41f48f3b004a3d5c102809b1ea614cc07881311e7a04446bd805f02da5f12098c00100d2070c09b80d703720fa479d8fef1e9637840128f57040a03c4173821f1af6043c77481310275087e04d8f53004a3d5c29980f100be00ec42a87d880d303c404d8f530d2e00947ab853300d23834099cf4d0a2a55cc7eb4131804a3d5c0fc809b1ea614cc54f412f910217aa034c09b1ea600947ab800101e2041c08581091af63cf4774805f025e04cc7a58457086a0c8c11387cb13a201a2097c09b02123ba40838d7b0d2e03c474186430f9e1e1c7768f4c804b000434b809b01e2009477481311e9a0ad46bd8eed0f121f441118f4d0d2e026c01282b51af63bb43c487d100023ba40988f5301e2) (q (ReplayFast.packedGroup 6 0x142449e4007804a07e40018f51013639347a6804b000e00bc03484ab099e13046bd8f4f01f601d43c38bc2814314442714069805e001c0018f511e9a119c04d8e4d0096009429c81f9011a00042b585730a0e15147a7806502622114877883d090226ac0bf82d9089500be7aa8f4d00063d4404d8e4d004a00bc760808d0a7207e400380a11af604cc03485bb255607047ac83f9043a36240f7406980063d440468f4d004a14e40fc80071eaa02846bd80c110da032425580690b5903267aa80c110da026c72680031ea200947a6802f1d8214e42338001026603242bd85ad110612bc4278f4f09ca15148cd40c9841e1794001859725fe3d3c2a2920b094e11c498485d3052503060018f51011a3d34012853903f2001c0508d7b08ce00044208835110236bc272857b1e9e141c0349200805f04840e285bf2632398c6d64007804a000401780071af601a4060966f1e9d030616c802480d313142678f4f0b2e3d52003c02f004a001c1138f4f0b2e04747aa400780de000c000806913563d642a284a70c8e44a43258f5b000e17bc198832b1e960eb479d406981363d3401280691e9e611490540698136393402580c100ea1e0c18e80031ea214e40008943220e18bc74180c900d215241198a308193000c7a8820f28f2032a017c0c1013639347a6804b00063d440ae8e83019235ec072802f1e9e26ac229402f863a00042a2920b094e00bc9268f591e96191c1988f5a81cb026c7268f4d0096000c7a880250a7212ac03a87830f12210443792291e9e13042d68f548193000c7a88f4d08ce009406484ab098a133c7a785e91ea903260ae8e8302ea3cf418e8f4d0136393406481211d82024410788d11e9e323c25781f28193057474181751e7a413478480c901823d3401281f900063d4404d8e4d0002039479d8de1065609047a58f5b254e474c3e88091011e37e411140e582ba3a0c0ba8f3d063a3d34012809b1c9a024c0728f5b06623d2c10a88d11e9e066417e81f382fe3d520ccc09b1c9a070c0e796df1c1903960018f51004a14e404d8e4d01ca083c76081c524fd05d60008323063e0c947a58f3b1eb6024c8e9415d9e9a026c72680252c2205746bd84151c1a3d9c04d8e4d023e000c7a88539095613142858f4e82bb41b43c490ef0f9e030418e809b1c9a00940fc8fc9045210cc1a592531e7904ce04d821d033104be02f90e12681009601284628143017c25e80fb21c2087a012cf57004a0284097815d025204cc9a5415d9eae0284000905082673d9c706412f825e3d5a094c09b1c9a073c094413181ea03ec7538e0c825f00040978547014215ca097c0031ea200947a7853708d602847a6812f0f0a04c42498065043a02347a98eed020614246bd83590c5e026c726804b00063d4418e86bb1eb61554367867b146218649e841318142000c7a880251e9e11ac421812f9076026c726804b00063d44000812f1ea6151c2b6850702b904be41d850902b90286050811d899a3d62050cf4d0956000c7a880251e9e11ac29b8f53020614247ac84d31af65b244a187830f0e18bc42088351aca139c2dd86b31eb61d4c3a6855518260472012c1310aa21284238809b0b21000e04d8e4d08c6009477480031c1a073c0949841000638340128ee9013639340e781291e9a012c099850707d235ec4d581fe8007009477482531eae07e4097851d1ea6094c0f981c3025e14747a980251dd2094c7ab853302ea3d3c081850708c6028482f85650992000c6bd425382ea3d3c0128ee908c6026c726905f056a12ac26484c72c563b046bd8ddb0b7636ec83f41f3804a3ba40818253044505d60128ee9025e14747a9809b1c9a13b4760808903e607142ab859502ea0b1404a8001063a03bc10c8f4b066237841918f5b1e7a1a5417d94b705b5165604d8e4d004a3ba42768ec1038a07cc0448175058a04bc28e8f53012a00046ad81e907f2155c18e80ef04323d2c1988de11eb61a5481945578a62019451e44ed852a05d6097851d1ea63d342568531004a3ba408185071eae094c0fc82230aca070c4308003220205d46bd42c5825e14747a98f4d095a14c40128ee90206141c04d8e4d0a9a13b47ab825303f2088c2b281c3038a2174760910725563a0a097c0251dd23d3404d8e4d000204cc7a98103058a03ac296854d1eae094c0fc8223038607146bf80b71d8235ec00f96c903761e0c2dd812e858b155c0998f53004a3ba4231809b1c9a02841628f4f2086417c9d685bb09923b046ed8d7a858b0b146bd95ed1afe155c012809b052a0e2a162c1331ea63d34b6487890fa214c40328557004a3ba408180950136393400082c501de0c742ca82951d81165604481f3038a4b122abc0251dd204cc7a9810300023d5c0fc82530446070c05b802309fa026c96c42539e9a118c3e787872d9235ec2ab82531e9d155e7a687cf0f0e5b246bd91011eae05d616c8dd281433d3425584ad20be3d3a012c0010142383401285430a3a15c2012c4631ea600947a7905f0263131c7ac40f38b761412012c463004a14c423181311e9a03cc6bd96c90f0609b43c380ff00be00043cb8f57052a0a94760831d011207ec42241318136393408f802481e7063c23140a188c6063c05084ab20be26aa050c09b08c639340798ec10396063c6bd8f4d009607fc28380a081e7) (ReplayFast.packedGroup 6 0x1cc6cc818702fa395c747811f11b61ec48658b150e0a4e3c03cc1d1028901ce10e83891f3601bc07d807900e6065c7478783027a07d4136816502be1c141b78d4c80930d845788f9b079a0e2413e8f231542013c21d8ef7105e20c40c18179031a233c3be8e571d1e366438f8049023e1c140b1906d0f120304556807301fe4072060c36115e23e6c77b81791d1e0f34027806904fa3c8c550809b0c5e0e240c68d99087620bc467871f0e0a060c72b811f02c61edc86482971e8e0e8c7d0820121de0184418877d16fe098c5ba901d131203fcb36409b84fa3c8c04d843b105e233c38f8703172e554c5f9409b8712348c7cd809b1b32061c0be8e571d1e236c0fa90ef0f9e03045978703271e4c840e89630818309f479180c1172e098c5f940c19f3636640c38e5702fa3a3c46d87b12196047c13e8f231a461c0c04e92851c3e53747b3409da4aa07449c7409b843a3e6c13e8f230b5201bc02f803f01f601e40cb8e8f027a07d404d828707464d8c7d08f8101160ca404e80c117e61c0c46c93210d7212fc09740c18482098c5cb87032876459c6a688d30f8a1b9c44f8a9c813b2cbc83887030d72236204dc06f1b0a3d1c59781e30e061dea03cc389074e0e947a394111f4101a6578804f06c21c8c46b883300d22a8421d80790ce23e6c6918fbd079a062c0c081930712026a03ccaf106c201e47cd8f990b6a19e203ccaf1009e1c8c46b883300d22a8421d8361079a0e2403c86791a463ef40c581810326026e72b8e8f1b32236c07d90ef0f9e53a40e8864280f318bc39188d7106610ec469877d00f2348c6908e590daa131c0c985350206346c68e894319d501e6255872311ae20cc21d88ef03ee234c3be87e9119a1fe472c86d50a6a0cc404d92dd00f2018c4c295ad127501e608180788137040c4b2896700f31e948f98865051e1592034caf104fa0d8469885b51e3d013e13e907b175234c4034804f19c501a6a6f8d2a809f0d8413e907b1752341432d8bf0804b15fc012404b85561c5489c402f916a546a012c1ad0ece251c11a8904800f1d9c75040039ee6403c31b900280033d3400084ab013639340038d7b007a00940018f510276089c7a9400180963d4c01780010ae5012e0018f511e9a119c0038d7b01fe12ec284920912d900be7a680071af600940018f510a8a05b47a9400788c6001c0c78ee8804b001c774802502ee001c77480251e9e35ec01784b702f63d52017c09b1c9a00f4027804b038600bc0018f511e9e11ac03280071dd202340868fbf0b32383442590cb03b21e34760807927da048407e876d02863cf412e844f1e12015c290404f8ade001c7748f53004a01a407f804e80d3000c7a8802f1e9e3efc425878d000e3ba4012809b1c9a4fb4027404b805e001c774802500063d447a7846b0136393400081771af605ec01e8f55025a12dc7068fbf0b32211c41d8f4d10de365c28385af28560732017c0071dd23d3c04d804b1eaa165c7ab802f1ea6429c82c402f9e9e012c7aa8025000e3ba40bb8d7b0b2e00bc7ab404f82ee35ea025c0071dd205ec012402f805e3d32012cf4f000e3ba4741804b004a166c0c78f54804b012c7418f4f004a3d5c0038ee9013639340c78f5506923d32012cf4f00063d447418025009e1ec44278d510b761edc22f87910f7a001c7748001041a01a47758f3b013a03243ac8f4b01823b040dd8e61003e00cc1fa91e481830ca421981fb247102760e1809d01823b0204ec1c3000e3ba404d8e4d012207648ea8e0d1e7a010c07b809c8183001c774820d00023bac79d809b1c9a047c917853a80d33d3c0018f5108d614dc741802500d2126402787b1109e139c2ff8d510f6e117c7df84ab0096026c726811f00ca02340008d0d1a1e3d6c4a486bd0c6a46d478480490eda090c06085c11d8103260038ee9041a000411d40c180ca000c7a8808d0136393408f846b00921db411e80071dd2083429b884f09ce19ec6a885bb000203047a58201019208ec04d8e4d0092432c3c880071dd2070c0ec81431c1a097c05140c98866103c1e78235037903061f395c0809f000c7a88f4f1d0600940348fbf095611ac29b804b0136393408f8065000e3ba404680012b865b643cb8cef2d9607c41c48f571d823d2c8da8f090092013c27388510ede08f41208f3b07aa4bec513833d07ce4be4223843f089217c43ab81bd1cda0c140a3404f8002024482d80071dd2000c33d804e80d3026c726811f00063d442358537000e3ba40008843108e213c83684e72db21e5c67796cb0cf60e247ab8ec11e96024482d804f92920f5497d83e708921d5c697404b813639346bd803d004a3a0c08f80031ea23d3c2358537000e3ba47a689ab0a16012c7ab859b1eaa00bc7a990590b763544428883d090618647ac84cd146100be0038ee9041a000c7a885372d9203fc3c18943106a37546b286b30b7654947ad402581363934741811f00063d447a785370002141c0128f531e9a1444706802f1356142c7ab85470ae1012e0259229108e212c836878d22a2570a017c09b1c9a047c0018f510a6e001c774804f1afe23d40c781c31d823d540fd84af0b364c6403d87a6804b000c3c58f50800f3d340128007025238347a980031ea205b47534025804a001c7a9810300063d4429c809b1c9a12ac7a6804b08ce))) (q (ReplayFast.packedGroup 6 0xe041c386e70dd21c0c1c489bf1892122c85481e31ac507c60f881630d562b8483a8355186d07c65da81d918ba30f4570816502ba05b462c8b5706a21c0c38e88cd10162d5ca6a86e90dce0e1c465886911a6227c3f48389137e0adc15d828b00e2312424590a90c76078e2d3854104065c820b6c1d918ba059439188cd10162ed40ec8c5d02ca1c8c46687f903b231740b18605223e096c0ae87190df6233c0b683810dca0da493b96f910cd05b646781d918ba058c302911f04b6057438c8ae102ca0e041b49277189e1bec8b18c430d5205bc5ab835118fe39620aec1d918ba05940b18bf90e0e1c74466880b02da057462c416d82da07660ec8dbf186d07663cf843302c61d940ec85b70b2605449a1840123a107665708bf902c646cc62c828d06aa30f40b28c430ad6157c36b88b7113a54fc62d86270b6e3dba0cccd8d0e5636620b2c16518ba1e7c5da816518ba058c2d48ae1236631645fc912d16ae4d0c0cc84d72ad657420ccc16518ba058c8d98bf915c2310c37f8163187a31642b5912d16ae06644d88c368333157c5708bf918b20a341aa957d215e34420b2c165187905b65da819915c1058e61e81d918ba058c0b2c5ab1891058e0ec8c5d0e4623340b28c5702c62ed20b2cc5703b231740b68165176a078c534813d159a1cdc2ef957083c7078c09e8d4b186e5a943918b57119a235c979888f1066087491f843b04b60d1c9c6898d18b60b2c493416382c6198a0f1c163249507660ec89070b6e0f2c37786f10dda413c39941d998ae1e7c0ac8ae082cb30f462b8c43176a05945fc8ae108fa09ac7dd946c82cb05943cf8c5c82cb2ed446f8c5682b305640b2415d8c0a057488f41c18e36066462c8bf90c0a0676657911e833331740ce88ad0332315a0cecc5d17f20a3431783cd00324e24000826b0c4e315a0cccc5d17f218bc5038caf082105d60b28ae082db2ed437e8bf90e0e2b746218e390e3e04f44679163159905668d98c5717f230dc0ac86b11e82100c0ba4159a366315c61b816d18b605646d4416d8d8205b4353860d0d3605f61658b0682eb390c5da416d96ae46cc62b8c3717f22ed433f95232965059662c8bb52b06284a0b1c26b15c1057612d94351769055e1e68000828b162c2c986f70b022a3c6ee41438be227da09dd505185904ce3a7869a8197032c5a8413187f646da097ce7917dd04b63b393f2825319a46d54123ab9246fa016c02d003a4e7c13d41219942122c664411d8b46201a086ced924fa3bea082c373159103fe304862a81fb105c9f840f799ca2c6c2458b0481cb2ea479440cba2fa30c2064c2c92629030e35192a881835a6cb8c829e80df544403740bf8c0e041413b82792dde13ec01b409d9bca038204dd32f17dd01e690b80b52802033a03ac42706e60b02039c28d000101be30286a32a9a4cdc315406987f64e9c53b405f87fe02cc48a8d24809f1c0c80b863c809b44ac3338e03068501261aa86932aca1b8476e4045897a12fcaa340418d4e522201fc6ff024500f61a982bf0e6a1bec45c88dd0e7a40a49c78aa525c61ad435b910f11321ffc36d86df08f61a1c17883db008a571200bc26b0d261b9474d40158d660d54459401386c209f4704803d009e004cb52803f1a6236c478b96a5007e00542fe902d0c3e1c1444b87eb0ffe2af415b824529f1005678983cd07123c8c00b86db0e0a187c44b888f0fd622d436a86d7002a010200bcf13079a0e24791871f11b24c844698017002a1fa4020c2bb157900fe1a98351156d00f67048013009e00f4b4f8b42807b278c54d40178e3e23344478f131e46188481683cd0bfa0e2400a8d6b0326132c0be8f1f1e32166c73d40158c5e14d407f89432d923c643c1864f21b623ec7834013809e09f41b08af100d2004c33886790c5e005401f83cd0712005c771818302f206347248e7b1ad600f4382871f11ae20cc21d8c7c807b047c01e84ab2db241b43c48075017e030c9a3849709863c6200bc04f00d200545788016807f2bc413e83611e26005e550843b105a20bc40588cf0e3e1b7c3828f0b027a0e0c5ed4015802619e425586710c5e01a4578804f04fa0d84024803f009a0f347048d6b00824d043c1878521b620ec00a8e7b074e05cc1d28f071c923c54196829b002e42f478b401589564d043c2883b0f0609b484b8015090a3c5a020c0411e2d0136317827d1e26363407d84eb000219243278f9d1f2a14fc4a18f92807f08742d4827d07121c1c1e6871f1e2606746c688d311ae2a8409e805f007e03ec9a0877d106638e43c3843715862d144c481f729de59b480e4049802619e425586710c5e2bc413e836109a2132c0248f131f263e5c7ca804d21d60ea42328e19108647dcaf6404980d216a453c401380d22bc4027827d06c23c8c7cd8d2315420f341c4809b009201cc0378e8f00f2061c0098e5680f309f47cd806f1d1e3c8c132821d0b5236646c28197073e0a8403c81511222412a03cc0fb0712348c03c80750f0609b484e816480f31c6425584bf096e3ee470a8fb080df0e9c0be8d848027099410e862f0b524efc0ab811f11b6065c3d887b700de432c864807900261c7c04e88d3168a1fa412e877b05720cb414d40138c5e1c1439e903f25c622e43f585350206004c15c40738712348c7cd827d1e4616a45568ac304de) (q (ReplayFast.packedGroup 6 0x42bc5d3828d1e7d099611e8bed17b2122c01e8bf10eca12ac38790ab256216dc1b08fac82372b0411e802f04ca2f2c08d826726c609bc74c834129621baa137c267050e08f45f68b4306a200f45f88f7117d638244a04267807a2fc41338e45174d099e08d823d00e62fb2132c02f04ce09942088e0884cf12ac11e802f04fa42ec35192e90522099c720904d02361cb2133c03d17e20f2c255823d005e09f485d92e916860d445f6803d17e2260c133876b174d099e38990a51b9a4d22132c4ab047a2d0c1a8802f007a2fc41378f2304ce19cc13293de84df12ac11e802f007a2fc4145826f091d0a2e255823d17da00bc5d38e99051a3c44137c4110ce5099e5a18351047a2fb401e8bf11e0e0a345d38265878e3c4a11ec02f0d8200f45f890ff0c1a099c3358bcb04ca08f2133c03d17e200bc87f89990796099a11ecbeb25622f04017803d17e22d0c56083611c1209f413391031e26011439482bb047a1f943a186dc84cf4ac41b08e0904fa3c8a132c03d17e21c44483423d958200bc5a18beb1c120aec3f2888f134208f208dc03d07962fc2017c26710f209945e083f5005e00f45f8876902362d0c560835117de1cd436a88b5111e5ab45f5953123a2199c5e58bd30ad651a42af8d372af9099e017803d17e209945e0876916862b045f7817504ce2fac1e5872e805f046c5a18ac117de2fb413781750936228c017426f95822fb401e8bf104ca2f0408d8bef168648f45d3826daa7e227445b951a84cb046c5a18ac117de09945f685ff231a22dc44e953d04762e9a132cbef1686046c5608c0717d600f45f8866708660d841a8969d2a622f4c2b58bcb0abe3ee208dcac117de00f45f88b430d621acc5f687150eca274c3ae8beb0806099c0ba96ad0832225c08d8bc0847700f4115c79f17e1083e5a18ac1069e18645a18ac11c12431c74e403d968600f45f6822b17d6083c5f7905d22ce0b94a24420f841e08ac5f581c90e2e2d0c01e8bed0e061c6c37d823b0e3e51245e092b1119e096c9e4932104ca073439f85590ae908ae115820f14a600f45f687030df62d0c38f88cd119e1fe4132809d17a601b404c825b29d60bd2132cbe129161cdc433422b807a2fb43818b4317de08ac5e0871f11a61df48c6422b84561aa43b38b4317de00f45f6905d057e4aa40ba422b97de1cd4107803d17da1c0c559420f807a2fb4107803d17da1c0c5a1822b0c0e1a8c88f897f04b62f0412ec71f119a234c3fc877d046740540b3950e845700f45f68b4317de21e49de8174841f08cc5f5403d807a2fac10788ad17822b745e9919f0cf62e9c3838b430c5e25f44c092b1264a4c8446c84090816156c2b09606841f1c6c01e8beb16862b04009820f0ece07c45f7826702e9083e5f5823b002500f601e806f041e2e9c12e86a32d6a0af45a182652722096c39b822b1a522f82037c6c10e2a001c0374265974e1c1c5e09015295a1c7a107c25d007a1a8cb5a82bd0d8238045a186fb2d322f049588ac1154a41f42018fc527821d04107826504b64a4c8148f8b0e7253040ba4265915608aa107c6fb041e4c44814425d807a1a8cb5a82bd0e2a18145a18265223e04a44bf825b2b022f0480a92830ff500f638a860516862fbca11826d10f205d415f803d223e096c12e8bc1202a1fec4678242807b0afc37d897d271e00f436d86df17821d9c1eb426d8e2a2944132c6052916382c88f425d929e382ca4942538d820eda121c8e10e3d09064c186050df6233446988a70efa1b5c5059181223e15645e582770abe493c5e9947702de522a11ed18717a508ee30c823b2d322fb211dcbeb17e208ce7049448845315fc96c8a250c720774b0e42278d823d04b048ac0841f1cdc39c8be11a6605d204dcbd301362f4c35886b317da089c1078f41112e100c08d8ac0844f17ec5e98bf1044e537c1114227a8d23bfc0e64223979656046a78a2a8137088c5f888e10bf619ec38f8aab0135088e2fd8e73179616cc56083550daa22d4451868109c22b8a10ac6050cce58ca107c7650c3217ec51590b31461080e3b28bc115820d545d3956525c61b5c45b88bd29ca1f9c44e883320fa27b420181751e821ac41018bed0d8242cc3338bef17962fac2fd938d1456382495a8bd284070d54809953f110e54f412d8bef17d617dcb0a86a3277651a2100ce6902e907fe30386a3004646049758411266e528c07684fc83e70a943eb904683e30fd420c94c50e2a1d749d186c11a82084c14c8c9283c740bc4b541d99ec65b8a05fc0bf0821070685694ab25b10566570816d03b2315c0e0815918b905d657081d902ea315a0ecc07102ca54c462e416582da05945da417582da01c40e08c5d02ea53840ac41c182da2fe468f8bb482db01c40b68c5d038204f4b8341c182da317403881c12a62315a0e0c16d18ba01c40e08e45186d07065da816d18ba01c44e085b311e22b84627826b06aa1cdc1da865b0f6a22d4b7c8c590daa325c33586b1233905b65da8071038205b462487050e3e2334469880b0efa0e1c12d8f0f18ae5a945ab898f133a24d4b7c416d83822ed40b6898f02a2135a0e0c13d02db5374038416583822b82038c16303b23174038815d84b638a2038cc3d15c2076462e816502ba05b462c87030e3a234c3f481f1057601c415b828b176a232c43488cd1016) (ReplayFast.packedGroup 6 0x4944c7811a85ab1c5c1fb94c1084e52f4a0f821315ca1d72092d3290b520dbc66096e5024a5184382811b0b2604f471c8c810e3e353446686e706da202c4518175070e3f1c12d92170582107c9ad917905a90dbe2d490ac86b320640ba434b8c8e4864a1e4349a1e243121a1cafd06a2547a196c70f0eca2a8a195d12702e90ca6a6f81c886474e345f74133835e1f8c3ba80bd0d4a04cc8f2431f84e2452a17ed17f09fd0bb6383938685cb1acc39a8d01114e44c49c591ff0af2226c786900485b3181c88f42c5a12a233c514838085833aac03642bfa12a536215cc25b027a27a403642b58c0e5a6a155c73f1d66573214dc00f1c4102feb7680be85333a1485f429787fe2e4a0a4c3f90291087e25e821e852718148d141fb83f65972145c71716cd0a0eb8c8f2a84df0ffc5be42678fda469a132c2112215003e361800e84a7484473042438dde24aa120d5ef2ab108f68a18dba84773d74557422b9ed2004a114c3c51fb5089e647836d0e0a465c79542238dfe219c131925e842b0de472a42039d2e06ea100c5b7214d06d6a938c2c825f17fc4e3411b823600bc04d83fb130629da08dc11b17d600bc75a809a8237026c4568dbf17e1026e08d8bef009a2f04097809b17d504be09780e317da0854017412f81c62fb438a811b17de01345e98bc117e2026c5f5860500da090c560825b11a60d543f4877d056e1b5c36a828727ae1ac4a85411b809a046ca34812f02ea06d45f886fb26ea233412141b5825e05d4026811b28d22f040718bed21fe089c5f58e6b105904be0718bed13e600ba08dc02f0d4e01345e98bc101c62fb481d811b17d604a40148bcb158205d41aa96950e7222f441989ed174e1d941148bf0823700bc353903b29be046c3b2804d17a62f2c23e93d7005e0ffc5f895810446396436d83472a5a4cc208dc04d17a6537c5e5847d27ae00bc35380e317da025c08d8bf12b02380439184df119a215c28b411b805e1a9c906404d825e08ac09782010b521c8c467811b009a2fac37e80e317da00bc4c1820310ce522c694857f247633e412d92d9036a37646ee41b5949a0fdc6b394bd036a0b24b7d80ee84071c8c469877d04062fbc460902a840734a41ff86c104a627cc535900d1726407a100c04d17d61bf40718bed005e260c10086db0bf61c7c5f788cd0d8234a44f9900d17c205d48a48c9714a50806097811b009a2fac01790ad17b21c149c7871f205a522c469825b24b504be0268beb025e2b745f8412f805e1ab43b292b3009a2fac01780e317da1ab40be8bc1174e05d4202820104061ac409742038dfa038c5f6871521ba2c1c0768203091a197432f860f0b661282101cf41160e0cdc07691750eca038c5f690fd287a2e9c5e08175080a508c38a866b1582080c5e5905106aa0bb425c84ad22f617d496c8fff03163e52100c02f01c62fb4356817d17de2f045d3804d17d63aec44b8ac1106627b20bec6c12d6a27cc0be404d805e1ab40718bed299a080411d8019009a2fc211dc20128462f040718bed005e2b041aa86ad045237445f842298482090a100c0e317da00bc30296170e2a260c3608253201a00dcac78f2a825f564c17640e38c5e00bc4c180e304522fac355823d17a608045f887032dce3d242c585a91cea04ba100c23b17822b041aa820104c908f611d817501c62f2c5e0855f047a2fc456083551796157c36b88bd106610dc20282658f3e2e9a11ecbc10e06580c5604229847605d439c80e3179600bc2fc822917a63c04739884d11261acca3488d317de0ffc8db876504c908a637e823b02ea1ce40718bcb178208a44468893221e20a4469887f047a0996a1d8bf0847b05d40178f1d29162f643cf8f0d174e19345f742298bf208ec0ba80e3179608a45ec870905062f640178f1d0dfa1ce45f0948b0af22e8c3cf91110eed08a673792f104b605d439c802f17e21c0c9c7943b11a6227c3be8849133a2fbc114948a8477038c5e5802f07ee08f45f5826517a6099c5f790250eca08ea133c6fd005e297c197825b17c24bc439b88931122234ca1d8bf11e3a31a2132c5f90abe11f47808e73112a223c35886b310b622d45f786d70d4e0b441a3869d2012137c04b8516847b00bc1fb823d17e21d94973423ba41e2fc20d3c16f2321038e11d8bf1034e038c5f5823d8e062f040178ac106aa459c46c8bef0d623e0a071c02f034e08ec5f8943b2892234c12d80e329be0732071c3f70d5a297c0718bee834f08ec5f88703005e05d439c823d0f8e50eca24938f119a234c12d877d04ca2f4c356899d291642b411485a9034d099637d8507039a144c28794930da62fbc96c90a10d621a9c806814d179108f65f5823b17e22f040178f5d158250ec1aa88cf22ce2fbc20882790b6a08f49bd8bd2847b1bec8b18ae2847709bc5e085b920a60f245608ba706aa08040178ac106aa1bf4317956525e2096c1fb87650e1e409449a94df292634e45f38d7d207e100c53a420184022f02107c7650e1e279a08dc02f0e72508c5de8174805f08ec5d3823d17da00bc08d860717d61bb43798ac1041e4a7c704827d051a2f0478882670ce5046e08d8bc104ca2f2c9588b43047a2fb401e8bf11582559474e826faa622faa132c11b007a2fc43b2870f09564ac411e8bed17b242ac24582650b52414c1e48ac106c2))))) (q (q (q (ReplayFast.packedGroup 6 0x202c3fc8087011607644d78a2312d22fbc9cb82b905e5076601388ad03b2259c4a68607223e2334405825b03b750d44a541d9804e22b446687f9010e022c17882f306a2096c208893e80572744466802b103649cc08d80271de25a7c492402b919a07643fc80870116076c48e8eb50056252a0edc8cd03b2206c77888d30efa49cc74f86b1124a546c75a895083b3206c4c48ef124e6270a0eacf49260d06c60138147824a1c8a015c35105e1009e01584c7125200ac2638975028e265c0138953010e31120a3c79f143500ae0138963126e00ac131811a8057076c08d86ff06a6021c04592b70ffa20c421d87fb212a08fc1c386e503a200aa013c0271216051c4fe85df0a32131c50d811b0eca022404689f50af2172443e881f1de24acc0ac41478236286c3b281d903b606c4044808702ea0fdc0ef88110f92051c8128f2f03a9077e0a3939683b306c450d80270e1e1d940ba89a507ee5304a5e842706e62ef4a0f85cd03b20b2423586310ca629d20edc027121506c650d811b0992051e09e8200820f1bf439e4027804e286a015c0870116272a013c4c7005627f40138aff0eca27ac2ee8519277500ae01381b304ca21e4a2583f9010a1c3c3b287450d1a15fc2539276804f0994387876504aa45fc0158027276e50f48728477020e051c16f81b1280e23ca0d8cd870112022c34488a11d8e27441a98962828f10bc05c41078d2a0a1205cc08501de0e24044808b1b0e3b24861810702160e941d188c6804f00ac12a82650eca1c3c044808b0362009c7a0814701720f247644147811602247658d870d121a440a388a11d5a3b1c21a89d081730b7c6c3978711ce1d140f28590804f0224045802b04ca09540d88d870172009c76987591daa08648bf870f010a17d40ed95e5015203bc19b86d11d8d076e3ce808901161be40ed839d1d91076e04580891daa5c142f68ebf1ab22844b1586371d9d02e612a8265005606c43ac879d0116022476a82191b0e45fc38780850bea587427d81db0df24b1c05c91bd22e9076e044808b0c1a1854508962b1d9e18dcadc8ebe836345fc3b2870f050a1a547a082190b96593a015c2550eca1c3c132802b050a1a54a1e8f4107aa593a015c1b104aa07843b2870f0e8a077c0ed829509a600aa0d8c25503c20a548bf8085010e022c9db943d21ca084434484311abe291c0d88e13073a4b1c1cd86ce83c345fc3b281e103ba1d1428f8f030d120a54a1e425585d2095410895e32aa90956174826504aa1d943878089011a022c7688285211e593c19e802104ae50f494b86a5017215fc83c4257811a02240458ed104ca0ba484782491d7a095c7988ec30eca1c3c1428255206a228476b82af126d0ba613282550eca1c3c044808d01163d041748ed11db63cc41428da1206a3d847618249028e228475e8eb11dae0abc21a892885d34edc6c5955484ab1d94387808d010e022c70b8ddf050a09549db8f411b1640d47b0911484ab1d943878087011a022c70b82851bbe423cb27825507aa38f4b498e2708e6355c71a83611bea168c70e8b611261099604680870116132c17484d105fa135c70b8ddf276e50f487295c704ca00c409c97b105c1135e8bf82fd05d2132c26b8d870e1e3c749db82652171135e17e84d105d24b54a1e42fd89a20ba42658089010e022c17e82130432377c6fd92d51e810bf617484d1099654e43878ddf102e4c3c6c580310df217d4043808d0116385c07685550aa21f4c17e8a1089a32bfc26844d3810e022c1e48e1289a30ba426584d10e1e45fc8f890b905a2134c1f28d8689a70f040148a71273247aa268c4cb010e0ba4046808b1c2e377c1f3956685fb38fc1538e0e85d3132c1ff80850112021c04582fd03660ba467e8ddf03d637ec16682c915fe35148e5814f09ee419a17ecf1d09960ffc2bf808701161c3c3b28ab9236e34bc6c390cd052a0bf43af859d275e0e7470944cb87fe0224046808b0166132c3b284d10e8a46dc182851913023b446d9917f1da63c0c766813d0a2613244db44d1810a132c3b284d1014e02b41ff8d3f27763bf418285f107de10a407744d1810a0ffc05680a7099e1d940598089011a022c8f88ed1060a40ea267d2d105a20dec1f7842b0921132e3b281dd01660ffc8c18745060a132c267859125b2160428144cf8ad602340458f8d13d6157c4f044cb8b66146485389eb0bba27f2264d2d31de1131e6df8a1a898b467c56a81c915ba0ffc9ca84c3a93e120637985830afe16042408d27052e00da25fc6190e36004a1ecd01b02b627b4458431587fe0c5497083d8894f4b1c8d6449bad4a046a1acc359023504ee09d811a893302cc6768d5a892f479456383ee8927457418d4481806a1a9c30a8480890b024c22744838d4e0a041268481859e113a23ec037235a5a8a207c40f006d11c6a32828088d734bc213875c88c719e42364453a26e07aa227c69b1bde1a7a225c3810235111ea7486e5088d112604d912702c9111e1c08b38882f2e7443c4415845e019a09bc20d026d103e12582492a2a42121f4d62f1d320c4a1ebc70f08e50f1e4e6943680c7018cb2243b5a962406472f43ad8c1a191c821869881fb45b407e43a9a98a24320cdc43f03350e9e27f96fc873f0d0474c845886df45b45804079a8c229143548153215a01e2092cf0b027a) (q (ReplayFast.packedGroup 6 0x51c22d80b9005e0a345d58b5104c605a413e8f2720ae1d4c5198f2482d31c3c0a387170ece116c22c8715073e02e45a8821d018e000466d8579022a474460a814d14c202ec04c8e2b03a6415c3a9854d033e06847b48d4117fd05363b39039045e1a8c8c2913511fd051e3b3845b0e2a1c5c1cf80b9005e051c000828d115a307c08d8b4d184e1cdc13191d1299224b20a3c71715a2046c3b38717115a2c9c58e87370df61bb48e8911f2ac2096c96f402f8e2e1c54614802f16521c543878ce50e024e4c5c840c7873e031c6728b1717022f7460d82632711031e0008b13051a305a05cc717018e22b43b387151d6a02e466f40c78ece1c3c38a8ce51d6a02e638787150ce202e47ee8a3320ad02f637681a281731c3c38a86711fba1d4c7e740b5ae1a247a046d4ed24560fd4ae5408b8a8e5402044c1bd0376007c24b40878e6a1bfcb96408588320ff43b38a2d05a23a8c53880a707de084c8f7407f827a017a02bc3511595013e5ea8a5501322d1a015d1ef0eaa086a013d457019a02d4948810b08b90036013800d119a1c7c38289f4801b013c0068057177a00ac01381db0e3d015e015881b004e1c7c38289771de226ea027c02b0ff2009c0a3871f0e0a2562015c11b10361fe4015808701163bc40278057256e254202bc057009e206c006808504b601fc20881d880ff013c02b808510363bc403f40858a0e206c778802710160e1c1c0813d0dce1b7c0f0902d03b1015e027881b1de2009c405800d010a015c4a88089070250d41b4899113c60764303806d230209dc80f87170df1022640d8ef1009e009c12d806d03b201fe135892480af206c3fc800d004e021c04589f103be076412d82d8809f21d440587f9010e022c0d8804f00ae096c1c38381027a1ba496c82f3011202344ab80c712b9015e02781b1004e233c43a880b0ff21bec043808b00da0734a6c805702d227c44ab916312b9015e1fc800d010a4b640d9944b02aa05348d6913b006d013e405802b009e096c1c3813d07021ba40d887f9010e022c96c805700fe2574ad7893280ff21d43fc8089011a021c04585c90bbe0bcc47e40578b22160c37985932ba60034352808507f24eec13e80c100fe015ca7e8979022e1334676407f92f61d3c371404f801a06c44058085009e008420894d900fe13d405c83f9192e25e40c79088817321d43fc8089011a021c04580b880ff202ca6c800d0d4a21d43fc8089011a021c045807f27d2015496c80b9817a27c44ae80b911f902f6044808d1406243c05cc5df0b91013e042880b04020034352804f006a00cc2c09461076e13cc3098479055a148c32a84c11de9013e042880b040206c40068211009e0b5c00d8201009e021400682d71bb9013e1b586e7004e0034042823f04aa02e46c3812b017a00dc88f804f043109560068085011202340458ed1248604ac05e40b9801a021427784110432013c01b814d025602d486083f301b202e210cc219004d08fe1b586e7004e02144f4801b009e086656e89a8809f009c006808500621f0c30a861112f60a1c50886b1009d08460d8802b004e202c219871b070604f44f48012836300ac46b88331016003404282d103621f8c569800d07ee0cbc015815f05a2096c1c38381027a0da4968838d28b6100c21c821d25e6080a0d8c00d1016009c1fb86a7010a06c467e8745039a096ca33838106d24b440db90b70e8e3aba0d8c02b11ae20cc405800d0362096c24a82018dee0da49a641b1801a202c013815f10ea0e0437386e90dbe40b40b4c089011a27bc0638a0282bf104412d8387070204f41b48283017f02fc2434147a5ba00aa063c5dd0b9100360068027142a4a8445288cf028d00360068a11004e022c82e8a14818b0dcca5e83d107e61d047b185a080eb181438b80ed0d9a0a8c65492cf0cd217ba006c1b1119a228c40d87f9004e00ac2198019010a0494006842703b208049838e290b06031a006c201004e00ac2198019024a06c446b8833119a228c40d87f9119e0214006816902d6031403a93071c52031e2c0825b235e009c015808d010e022c95b894b12d24fec9434075804e00ac219871b0df6021450181d9002624fc03a82cd27b60fdc4c59163252a4aac10e897913dd03160d888cd1146009c015843300321c5c046808b0afe49dc98385f70d0e288a006c027005610cc00c80852d8e0a84151800d0afe4c24642400d804e00ac21980190e2e0ef400693af2a6e5f8a006c027024a00ac219808d011600347c790cd1f0e06448df8ef3086a3dfa006c027005610cc00c8389001a0314063808d010e44141e782111c6637d420991c502bd0846013915b1c522832100c027024a06c4466881b005610cc00c808901160da41b981d91c52096c94383db12e1079639a88a683b70794013402b804e076c01581e58e0e1c144cf402b804e00ac38f41db804e00ac4e881472d321c7c3818a1083b3262477889c2805723344e88027005622b40ec81db0ece0b8c3fb907283c30a0c4db41db91460234045868729e24aec3738a110d62206c044808b0ece1c543ae840308320f740ba41d9804e22b446688a31036022404581d929e24aec50886b103b626a44b383710ece1c5475089c283b7228c045808d0d0e17dc013914110161fe40ef81db1299077e043808b05e5076601388ad119a) (ReplayFast.packedGroup 6 0x418a03dc765216633342d989210eca42cca988ccb142650941b6836b2aca019661a820f1809018e3b28bd7191e54c42d990b31972248465d85f918da1cec5884051876255945df4047963e2c8418f8aec807316e4490401d83323652005c06d24c640c488f40099ece38b400580d701e2044c088810f1fb23e6c00e807d00a205c401c800d1df63a540fa80611c5a011c0e1810d08aa417c2dd8fd50a5e143400487cd22ae0d3479a4009909e1e4427280091bcd011e0fa9081008e3f2a028c00b00fa00740878efb0222044c7b38e2d2666396c02890f91f521e4c3d58063072a3a52031cfd902fe3f6c82f8fcb09724ae200ecfd10016044c7ec8531021e3bec0888f9b01e23d9c03e801d1fb612cc57e806302e23a542cd83af03ea01ec0e340639df63e6c7168e5b00a243e47d487950fa20d54112401d801a002c03e81131fb214c4032810f1df604447cd80f11ece38b40bf81891d2a396c0fa801d1fba014404f8fa9086a1e3c7e0888b0eb20c947ef40519f3638b401cc2e305d624248ac8f28803b07d408e400b801a3d9c7168083236a01447948fcb1cb6002c7ee801d1fa214f407c87930f9e00e47ed817f031e3a5473b8efb21f2047c2d180f5081a3ea411090ed1f360b8c219831d06bd00e6232847e803b002c7ee808300a2007c7b38039003a3f2c72d8fdb1c5a018c0bb8e9523ea1ec442790cb1d223b6410381bb20be16ec7ea851108ce14e427240639f96396c7168efb03f2138c05085071faa4b64821403980163f7404180511cb63f2c01180211ece38b40c790f90942417c82080631faa3f643dd8ed8803b020c011801d0941002e7b38083003e008c028800b1cb63f2c71681c321f2072c0c78177041a3b647ed8e9503763e2c2dd8fd50a2248647e884af0b363eca005c083004600e400584a11fa1002e0058fd90ae600e62a885471fa2002c7ec401d810601447b3801d03ce063c2c9401d838603b404180511cb63f2c8da8f29007200740108f671c5a018c7e8800b1fb2022c2a18fdd1faa144407c87931f12028c7278efb05c63e6c11a835e81f344048778daf1fb605fc1738e9480173f2c04180511cb63d9c71684ad0015018e006852d01da3f2c716854b0aa615442a28fd51fbe3f747ec936108ce03e47eb878f104220d4273867b1b960b841f383cf1f8208149da8063071258bc00040b7892641a204fcf67031238b49998d431cb5012e0dd8251016900ee38a870f19ca0a341fd804b016a00bc37893c3071a3f9404f87532b96048401d845508a20bec52a91731dde38440e78e52813f1bc47f282c90e2e4f0c97f838d0e1e0fec017804b016a1d9c38a87610d9e03ac29695491466115405b845d031a06440bd88a91eee136c744809f1ed902de38787151a9205a47bc8e891eda0824728403b816e0fec3b387150e1e33941468121016a00bc025845100761d9c3b085e506d61c543878ce50dda1bc47f291951cc2284c0d2889b2a7e3ad467441a5851a202c43a88a3286a4e5c13481a50d6653c47af8eef1d8a0f4c26c41a599ba2a6463285c5199104863b383fb016a1c3c0178761261a012c38a8ce50dda11740c68191047208c482c88ff054a28cc020817b1ef63db426d86b3024105ee26a867682d302f4338404b8e2e02d43b387150dde3a6402594b108ba03b482b8760816f1c543878ce50e2e1bb437886ef079a01cc1a0962f05323a1402594b1055243148ca80d9004202dc0b48fc10ba23f7a0b4d6150ce102ee5308a3b225a292205ccc25164a44b45c640b58ece02ec09880bb0e2e00bc38a80b50ece1bbc0a380b9029b1d9c1ad835d0d9e03bc2f98760828f17c4b6e8760826b046cac1844a822b02ec69e830b0e1e00bc3b387150de21bbc3a28eb5236e0c3c18183090ce23a5c44481251fca23a422e94a703224abc0d240bb81761c3c01787670e2a1c043778115024a04d418591d10ce23824006871f11a61df47968f39032206040c5819308ba3b9c73f8e4b1aee0d1c95681f7023e03ec46c86d71e220cc429a89d4826b04543b386ef04b609f48e88135293e0704a3441358e021c7c466880b088d04563b391870616463c13e40bb8e1e1d9c38a8ce50176461c8c793bf04fa2ea43388d07022a532c67141158e1e1bbca4f947081771c543878ce50e2e045459680bb026a2eac1368b46826b2e548968c2c822b339408a86b3017504563598b32817730cc5f7912d173502e622e80338306399a017c0b9005e1d9c38a8717073e116c22c81150e1e1bc43778eb50e8a0d8c8c2916d06660ce47f282350d5247ec35180bb018e0c2c0a38033037204d449a8676828f339435186a9000212a427f8f251c462dea063d0bb25260e9a05cc0b90ece1c5438b839f08b61c3c33896bd02f6238a05cc7670e2a1c5c1cf800108b21c3c05c8c3115b22eac13587450ce2599479440b98e2e1c5445680b8805f1d9c38a8717073e000422c83470e1e1c0401785e50ec21ac446c81b48173337c593828d184d00be387814702d22b1438b8ad90ece116c22c8715073e02e4558821d018e00bc0008cdb036250dc5988579022a47440a6952f017628ec71581d30342415c3a9854d033e2b9c7b48d4083631c3c562871715b20dac2bc87370dda202440993f70c8217fc5988b330d4644ca0b4c7150e2e1c3c3b3839f0002))) (q (ReplayFast.packedGroup 6 0xb608d86050e32041c466880b223e096c016803707020e1c1b4813d24ee06940de8a44834b041c466880b04b6449c0d240378236041c466880b0c0a447c12d9127005a00dcb7697192e5626e44818125051d00de302911f04ee096c08d8107119a202c0d8402d833200dc1ff816f0c0a447c13b811b020e2334405825b224e234c3be802d03633d24302871903521be2016c9b513721dcc0164037837a06c4b8c8036837b0664302911f0e321a8c362905f1a2d00de0cc811b020e23344058605223e096c38c81b12176382c94981a929f600dc48c82a10d521c6470590bb242e02a4302969b0b223b7c8458955290615242b941b1824a046c08388cd1016181488f825b224e1c640d895d11ae506c693b81a98dee0da4a3e41998236181438c8107119a202ca66819929be447c12d912707020da493b81a594ca05da0ccca210e861cfc30281291416447c1b993072106537c9e2912482ff1b04351860506e6109c1219306820f1c7c3818705197e041c38f8705197a1c8c09286c12a9a4f2c2d482c10492412a083c11b2d3e1c8c092817f0d824f2cb5285a90e3e1c1436f86d9154e4034083886b0705041e2d48813020e164c856858b24de214a0bfc71f0e061c14b4f8b1682fb09e4b0b806c823f117c08f417984fa0732045cc47058a1ac43fd808a82ef24b436c86e5221905a68b68cb6801b00348f9415d801a4362068c00d01a1048600687a0823f00343d1408b8116342a08ecfcb288a3f42089c5df221e426c0d0921b2549044674283e8821b4de413740398ce200e433940fda51e115a07acf490b15028e14683551e7d01263368fb0808b186402384ab0b6e123433980450236028c07a8b1d0092530c66040f58b6e123438789070eca1cc402384ab0d5a4ad4a30937102fa18cc1a58ea928061b2c19685051c62148a051c70f120e31ca022c70f120e0d849ff8cff0e1e241c03d85b70c3209f478f8047008a164c0c38d6a814340942b5409fa4e203f2031d6bb0259011e0318047013e028405180f5021a3242087c17302f207ba086c06d0d560fdc4de827904ee4d4a07ac0a307ee1aac04f816f192253344de81a700321c5c21394bd26c60412051c11b01ea05bc05189dd044e30ea07ac11b013e3244036825b01ea03e638f88cd101603c6893815881471aac05180f1056653343348d128147049439188cd1016028c36f82b30702096c6f940f594160aca051c15d0e3e233440583871dc2028a078c71f119a202c20896ed0173096c1c3813d0475028e38f88cd1016449c5338c530b3e3102050c0471996046cb4f8b1c813f046c75a83fb0ece028412d83fb013d02869c489e3140a29dc610409fa04a0c2a042c419010a33ea023c04719a1017e02f8781247d018e023806319a101960d4901480c7018c0328b848107003438383532d4a28041e793890ef638e438f88d92642097c198840b027a233446b85350ff220cc23d821d02061e8c3fa82c7256e025c0e7975d150d019608d8065008e01ec0418afd04c6311c16293890d621fec60582ef057a0a2a041c01300f6020c03690bb072601b412d871f11b2233435887f905de0af4975828b0031020ea66808304b6098c20880a081075334283938905661c7c46c8083119a1ac45768c050ff20a2c045c2bd25b5020e12e871f0c520282032c04702360194009808b013e01b4208807b299a02840418b8b22ce2e22041c26301060562050cb2322ce2c8204fc08b171a315463d83532a0e27242088cdc8117096c0458b8d18aa31ec8938353101e27243fe877d04663372045c15904b6020a032cc3b0236011c64a808b1461018e08d804700c6325451880651876022e0ae808386da0e0440988d707261c7a032ca31008e3254008876717d20fd49398c0b05da219c3a286a90d4621e4537406380c62fa4032807d0106028c4a7808b013e098c58e409f813e4e244098c810141028e185825b013e4e2440994c901432cac39e409fa24e4e245fb408380ca01f41fa87670106022c1319389183d022e5a591771c71020e5679221271101f620d8cb680cb2e3459280651d3e1ac49398e0718a901965928b8d06a2309405c8c4519ca01bca668cdd195a3fac04c8c5510f22a22031c063171a2c9466b835123860af432887e52b5a0a1c0328c2519b6523466e86c1093a4512032d1c3057a4bd462a836d2392284c66e969919c9018e0318cff13c5018e58f8b8704c6311c9c486b11d3e3082028cd711bfa0f1452d841b0be9011e0318c910eca16cc8598921008e2efc5f28abf06aa01445d98e690e622e92028c76521662f94a988be30b662afc4908bbf06aa0144ab292f104b60fdc1079025174a530c00a8a5c808f1bfc2d989210eca42cca988047068e01ec0328b1f16421c243cf8acf06d63a6c12d827300fa0fdc6a9902516465584172407d8b661d948598b212a622c7c2fc8adf00fa558439c92d729ce24ba032c35518ee31d4509836d06d6019203dd51d2a262d8a023c5b312421d94859953100f6011c0418c7716c644b43988c04810754c43b290b30b66248403d80470e1e55940418b8919a619fcb5691c31dba1ac466c82bd0bee1d6c350879d0b15020e2d995652a621d94859892100f6011ca128b87225a1cc46104047808e2aa203dc07b163901f61b687390eca5c1c81e813d10a6) (q (ReplayFast.packedGroup 6 0x253ca4940278e2e1c5400f87370e6a508caa78c2319b244b459140258ece00941fe8027115a019c07480eb084208bc02e80690e2a461c09286cf01521d8409e821303d101a601388ad004a019c117876700ba0ff407580d701ba479c10981e9027a461c063405d8ece00940338421082a1afc02e929880cf009411a8025003e0ff4033806910f24e8407e81e9102e04e4a4740fd827a009c4568069018f0494054cc271e8a2faa034c02507fa1d9c8c386bf00cf009411a8069004a0ff43b3972700ce116c8ee80a10dde40f402e8d4681431d7c2aa875c80d301a411a802480d310642018027115a00941fe876723063064092871d119a046c3f0817480bb0c1c18540279d3e107438b8025003e1d9c4bf802700ba49cc81a92711d3e10741fe87672706019c8b6882302162ff202ecdfd083a1c5c1fe801f0ece40f465b92710616084c18781ea804f009420e871707fa007c3b3927108b5009602e8027004a1a9420e801f196e0f14034836e804b041c466801f004a12ac02387371982022637d88a6804f22b43b3801f004a009c02e849f185e4d6c2559193008d018e704832b0235017600f80250956011c39b86fb020e233444788a72916214cb72926d26b5009e013841907ea007c02e8d4100c602240dd803103fa0b6a031c02700ba350420c83f50ece484a02ecdf7004f1d9c20c801f004e1c54915875d05aa018c35888ad1832077a013c76707ea106459f801f01421d9c1fa9024804b1d9c01383fb204a017400f8025004e0fec3b38419167e028605086f11eea3f9c0e68d4900c6080a050c7671afa4ea202ec01f01423a7c4568767004e0fec02e8025185e3fa49c740a1804a5934050810d039a02a46ff8889279a11b2054c549104d028601383fb0ece40943b3801f004e0fec063802501fa1b3c6b888ad00ba154c050964d1462073408a904d115216a405440fd81fa009c363810d039a04549bc91dc822b009c1fd801f0ece117420e88ad00ba3fa49e3410d9a7a009a07ec0a10ece009c1fd80252c9a035c99d9025039a46d423640c786720d12054cfe929d1028601383fb0ece0282013c025004e22b45b288ad185e046c5c78c270e3a23344059568804f02a4013841d1ae20f1407e4027883a59343b386bf021a008c063846f004e1492063c0c714610436518964d004a35c425180c7878a002498b40a9803e05a202ed02514f5009600f8025115a017420c8fe926b64f1a02ec7670e2a0094456801f26b61d743608cd5278d009620e8e9f2d32009402e8659078a0ee202ec7150ece007cb2680a9293a0094b4c841d00ba44141e282f902d902a63b38ad703e100966fe8d7120ee007e3b380a907f640940548025003e04540638767039a3a5c444963b026215f2054c0c7022a043445680a9027a537460c8b650e3a2334405817522223824225410d804a045406386bf1bb24e142bf8bb716b102a660c811b26ca4ff2012c01f0be617c406382350152043401286be821b04348ee40a98ece007c0638d4b046a0ff42f8811500ce118448691d9166e1afc0549298803f04543b3801f0286053406b8587018e007c0a18147029a1afc11b80d712260ff435391dd014e124c18a414d828e244c3b391d923ce1d8437781ad23dd051e27c92bd0fb9050e0638767003e04540a1875f0842161c0e688370ece04c400f41438286051c1fd80b4828f007c06386ef259a05e20a1c01f0dde4b340e686ed022a031c2108755028650b48ca81b882871d9c00f87550fbe1bbc96681cd05fe1a3c3a2401f9246046c08a801f1a7a031c6fe88ad1912050c37787010e2a049438e88cd028e51aca4041479146206c69e87671226076c2e984df03a625842018147029a3c0c0eb80668287046c08a801f1a7a37f445680c70ece1d7c985840303c2050c4898403022a476411b92f7027a5d340ba41e1a8d6079a00fc0c70ece007c0f086af2071079e64486fb0e7a207c9c8896117f50786012801e83b71d9c2ea895f0bae1bbc2c2854f0ebe13fc84891d8803f04546fe88ad018e15fc2ea819f0ba6137c0ed86b1003e544499181250e3a23346138ce118ae206c45183712a821a020edcdfd115a031c08a87670ec2306409284030e3a309c4808c56803f15fc3b3801f03b506e613f81b8803f04542108dfd0baa4bb40dc8031003e045440e801a83b716843af86cf0dde051a08ac4190ece0fd408a875d0d62031c84c8a77115a30640ed812d03bf0d1c46c41db87ea106484c81db122e06440c1858c83b7045430e41d9a7be19dc38a8af8830b003c33b40c7a70a15fc38d89351c52477c56d81d925b242b40c58185029635bc0638421083a371495f875706f9031e96c86231d6a15fc3b3814708ae3ed4a4b9339234a19dcb5a80c683b33ad41168e2923be36ac2bf90bb2526031ca6d857c83a7317c4d98c6081e303c408d41cf97560a3456241cb824a53a20e3c25b1e1d06f614f911e83630dac383938904b601b48cb89e8834b1bfc216419984b60a4a0bfc263135903169c28c8480b30164a6340758b02473a016c3f9036613a43ea400f805a181438c83730df2003cb8a80371e91003e0168605223e05fc0cc802d0c0a1c641b986f924ee447c2138075018a456c95191a5001e3f1471885f482ff181438c83730df205fc21380752546031201bc2771fc1) (ReplayFast.packedGroup 6 0x649c4825b039a1a9471c813d0e361c54a6e867915f505361c4814783922faa08ac71b0229027e2bf814706e6027caf281b723d223b47b541478b225b9c0a186091bb9050e1fb83730e2e4194a5e40af884e0dcc1e89265139e45640578878827319dcb4d41378aa6481a08ac2e3002503eea318ad881c30b2cae4916a80bf04f402f40a3827a249a026d4d31ef900460268a31026e374464c80110f3e0132008c11518ce28c408a804d0eca00443178afd0e1e0d5460680151cd2046c0848403193605645e7922c802304540708011027203ec09c8115009a0384317801115fa42bc1a1836129ca0a340008d090e563d0caa28b3b0212100c0a18e81191e1ea42cd80a282874edc0b98217214e557a09cc115009a03840088b9f18022d2437f9327114e100c45a8f410d62051a07dcbbb02722d72070c04d1b7e038409b804d14621d948c592b3191603ec6ec97192dce466207dc04d0eca28c48c58e3681c32dc45e580e118ce013457e87130286053445a80fb10160da4a6a414d84c601343b28a312a364634358875d080656d48748993187d050e0268afd06e6109c07d8f410d62546a07dc263069e22dc45e87e7106653d4201814281c3303457e8137009a28c43b28745068603ec8968b5d002a39a45b98b531916038452040fb809a04dc3b2874514622eec00a8e6917de2eb41fc8c8b149e03842ef8046801b03ec0064143809a050c15b4147aa362bf20a1c2870c6104de08d811518ce013437f8011026e0d4caa1874314621aa439f92e70d46322c64d8879187a472457e4139807e2bf209bc74314621cfc9738b70822b36fc026cbcb146204540268137193a04e40b7806d08d2049412d827724963d243424139993a013451881371916291409e8125038e492a08ac04d146204dc64e8107119a202c08d813919162dc4522813d022a0e1a09cc87902725c6414f96151eca059209cc06d1eca30f209bd289193901360268a3082670544220404d993a013408388d30efa23343fc82d904b62bf4096d51b02ce53e2045c2630115013609b8607009a04cc64e8107119a202c46786fb0e2e447c12d838106d249dc0078b6f22c619dc0964137993a013435186072dda04c2099cc9d009a1a8c30396ed167604c60be8717223e003c13b8677203e57ac5e6412dad362db2026cc0d193a0134036825b0e0e04b412e8130809b3274096843315fa476c466880b026252ec0264131825a2bf464e91db11ae20cc4f688cf0c0e1bec88f825b27122cec0988bac825b32740968607026606745dd4133803e3272098d6ed002200a40d38a4f06762f1a096c01f180104561318afc821b19dc060410b857a10b2084c70b20fa428c46140278d46181c38d802681fb417cb5740938126025492140e986f244ea057c0af0d4a06ac0d781b301220fe4a7e92e10a5242c487991ef25fa10a446486f521a103961fc80570cf6070c00f871b05c61a9c0148cfd05a227cc06b900906324d7c33883cd137a222474b8f851c5a0004193824522ca36940298483026611f206bc3f9011e029c05684cf035e06ac24840c782363a4c0ba40bf823648540ba40b5801e2e22054c1930011027e0d380be80cb339431381cf02ad01661b5806480af007c00c4039804a04b2019c02527c100be56c805716a10096012802f00661dc2017c419004a0fd405a402588325c341fa8a77047208d4b5d8dbf004a007c3b380390de21c547f38ce503fa03bc5199549005e06440c680591152136c6508afd191a411460740598e2a05ea01cc4192e1a0fd43b394ed0eba35f409b4025804a08e438a87670d821d74221843f08324f2c8dc860d2a2207cc67b402b983a2e0ca9a8cc4804b0094015803900b2007c3b3813100d309f4072405980560094338403980560094338844d088600943b380390eba1d8405a818d0322416426e8dcf146100e62268443078a08c411c83a923dd00ae387802b07961dc2015c025005600e4247402b8056082c48f823923dd00ae49080251e82110c4b78998804b1d9c012958d1e8210fc8c74025804a39e2013c6770c49000e67290110ad619dc00140258472563475a89351ed2342c0fe82a521ce502c208401f804a3ad4012802b1e1e007c012802b129e009c52280590b1201e200fc025004e01bc00f8e9f0d9210449aa83bb0dee012e02c8590803f012c20c8027003e1d9c04f922a80970094025841080cf1cdcaff404b804a01bc12d932326ca04d2015c01f00560094036940b21764bacba3804b1982072a02ec6fb225e041a025c01f00560094036929307fa0544a29402b8ece009c0158879179e1064a76801f11d241e41b1402b804a01b4013876708321d74a76970d07ea007c38d82531eea350484286f700de36ac85d8d350ced009e377858b004a009c208804b003e502c685875521764bac02e802b2a961a8c377806703161642033c4570232042c295405d804a009c208802b003e012ca058d0b2a9642ec97586c92dda04248eb91a480570094013801f0822012ca058d0b2b1a009c012801f00961044a058d0b22da035c3a9875500ba4a4c0df96ed08ae00ac0c081731b01012e02e8025004e1bc43b383f508323dd420892932426012a02ec0250ece009c3519038804f0494380805d004e520202ec1250dda009400f9267223e04f412d924b2916)))) (q (q (ReplayFast.packedGroup 6 0x52bc28e923480a3014402386a529ba052c0a985b50b161bcc04986ef0dee0ab412489e5048e159c2b491ef02d6480c1e14051808e4fa42b494dd029616d42c586f30126054c37786f7055a1a9449a961500a20b4c167824f2376106c0b580130792275a028c2ad13ca096414e806b00a2494c97783110792004a023c5b529ba054c49a94df00f2011c034940901aa1cc403e801280d316d4a6f8079008e09f42c586f70de61bbca6e8153126a01a403d82a10c223b7c29280d5295e430485980d92042004ca1782dc80f751846ee841f24b901a602385b529be01e403d873f0e62004c33883c500d20494114407b8b6a518449a94df1a5a485a023c0470b6a518449a94df29ba162c37b861b00f204f403d85b5123501ee0068737277e34ac433804da12a0d62023c5b528c224d4a6e858b0dee186c09e8107119a202c1ac404386e621e405987171a660132004c04700f6014c02b800904f6010cb768053203e03d40c485908013015c02382490086182c01a807b0d46342c0048ba1089d002603d804704961c6c2bf80090c7e19da03dc0430e3601ec354822d03b2015a03cd34300f1022e601854523f901ee2b5801f00861c6c0088019079a36ac3968061a6264f92023c04300da22ac13a862c8087131400ac01f18fa309c00f80190cf60044041870703860054021840516ca1c7439093732772233446588d700c207d440d8815106658f40ad8437024e0c8412282c302021fc43f987c521de1f040fd816101a212242d24043802a007c041815901ca2e3a00ac01f0229002600f871b079a0022006c00d29860052006c07b19a20054021814707fe1aac4de800d0032011c255829f026101ee03d804319a2003408388cd1146223c00a804717de03e45f1825b0bf652449f58bd080f700346678ccb19a2010c00a8047020e234c3be88cd111e278cb4f949104b626745844043828e004c045800d028e0424023807b002a33440a38019020e23344059127023e234c3be86fb03861b5c8b3855f0ac602d440587f905ea07941c380430bc5047e66881470032041c46b8833119a1fe400a8c791716314c8a6901507f20dcc1b3410999a2047c00a408b99a20054045825b0016053466840f986462f8a045c08b19a2051c0068107119a1fe45df8bef168234645d9408b99a2051c0068019020e235c41988cd0ff200541fc8373177e2d0480a836722990036668800d011603e456781b1157d03e6668808b001a051c0848c0523b62334405814719a200545df94bb16c605bc014806d04b603e2084ccd10116003400a800b04b6307c383938904ba0eac5a08287051a05bc11e8be48117334400684c5001a051c58f8013184233448ed88d71066232c40a88cd10361c1c0a38c750cf60b8c0458c51072e0f62045c01501ca3342006c165199600540068cd1020e2334405816f005201b412d808b01f3051c5df91271869022e6688107119a202c00a816f00da096c07c8355011503e655f912715bd022e6688107002a05bc469877d011604245e8408b99a201b412d8107119a202c0a383810dbe03e2006ccd1020e235c41988cd1016051c03d801301162d8c554898b086e100c0069311002a08745a096ed0702449c1b48b5507f20fac16b8979029209ec920400d99a2041c46b8833028e2d8c21b898b03ee256c469877d0fd200540e1806d16ee096c36b86d50576156c198800c811733440a38167028e004c6688bbf01162bb20b3c013020e234c3be88cd0ff24c441194165828e1864009816504b6051c00a8aeb07fe554426141658c32334408388d30efa1fa40a3801500261a9c0b28167177e2f9455f87190c1a0d54aab86d7056e1ac42ac82870d3219946ad904282cf278c6684165a89233420a3c01f19a1047e12d800a82135a54023405f80be1c92074c55f0021011616093e713d1005600a80e90236056439c8109199601146688393028e4e3a084c11b01d200540ac873918e61bfc5428109183e011c255811f199a05945c2840106a6491c69d8ccf194e181c8c3969b0eca19da0b2c4ab163a0d543cf86ab13fe334409891670c0e333a08fc62f01d231cc08d801502b2042460f8619023e0594668411f8eca0f24397410986da10140d88cd1163a0d540848ff5132a33340cc8b84802b059c08f8b1d002a0114665401581d231cc08d8169286a52ec12d8b8508220a4c6678015199905a60748c7306aa203c405877d105a558c83e411f823e307a0b3c11f183e334407480830362046a01bc03703a9047e08f879f19a1047e37d80e9020e233408f8bbd07ee046c0b38ccf241e05940ab8852823f0f3c0748b8518e6011c08388d71066234c3be8389203a543c23d914d0a6a158c19881f7082627ec08f416783ca333a0b2cccd001e332a0abc26b22dd05365a0849b17c5051eb4f885281d3007c6df8cd081cf50d4409839081070e240e4808318f900c630a803105ae0de407480e72829038e30a8031004240344bd840081070534317871b0ce20e240a387070712072400c80e30e3e233440d867b0df64e2471c825b027a055c54082611896297c96c8b7f00ce020a0abce39027a537438d8389029a38e409e95d30c5e0044252848b079a3f42071c1cd04b605349c480e2829b0e240e487070df61c7c466814d1c7204f40ab8a9325b2019c66941578712) (q (ReplayFast.packedGroup 6 0x26c0d88ad0808f2c9c00cc6fb0032041c46780470afe019a04fc57f0b021bcc3538485090101c6353831302460c62033d1630019011e2c88067008e05440e64067820e2334447825b0c3e1b9c405844a8033007c02380191575010627c8040803302d41ff804700324e542618cb28033006402385fb020e233437d81e50aba1eb446588cd19461c14330405ba5b2003200cc04700ce006408388cd111e01c49c6825b039a34cc05a804700ce0fdc0838071119a223c9c6825b0df6079402d920f1961016e0e680192e2a0dcc38c805b138a1be202dcfe1039a5c541fb926f203e164c056805b031e07ba038c04700ce041c4668bef02ae2c32033c0b5177a131202ec07122a9011e05a8047005e2b7404f8047019e041c46680b500ba45544c6825b0592028c331405d816a011c1fb8add2e2a019c0678107119a1ab402e825b0cc604f4ae992d90b22485c2c180b1081d017605a86ad008e0fdc56e83732e2a00bc30c871b0636471c05882cd203e03542c581891bba0044984818b1dea017204fc6ad07ee027c17d94bc813f14a429585431f6901c63568d5b0232126202ec66f0239011e08388cd1016033c02e8819027a4b64023405d805e01c2023c04700ce5d1c02e4047819e041c466880b0176449c135881b016a011c00680671196177c065809f020e2334067881b101602d40238a7e819700342ef85fb147102ee06780cb04d602d408388cd00ce02ecba3805d001a177c51740cb93c6033a05dc6ad016602ecae99216817702cc1ff86ad027a198c12d8da3006a485a033cadd0176186405a80cf01a2041c466825b01963a5c331813d246e019a065c0cb144a02c41404067801a041c46680cf01a2096c405912700cd0356af7801a81a302d452f80d525b2033c0688107119a202c006873700ce449c13588532c1d019e0678107119a1bec0ab8067145d035606780d1020e233440586fb027a052c33188191bae09ac51780670019034605a801f15d503260d580c91319033e00f809a819b4de4a1440cb859e101a05dcbbd016b007c25f409f8e0a23e2049c6ff11b9023606b83c080ff32f439a867b02da046c671836d024a1c14a408d4d141e521a03ec3f700fa4efc38b8427297a0b3403f804326b60794466810719c5010e356804280ff5c541b990ad13be49dc54a8b792ba6185a03ec3f70d5a0e3a03dd7150e2e050c213829f020901aeb8a809f028500deb8a8373006d01a637f958680ab0a2426a8010809b06141164047a24e206412d807e805f00bc2d991210b021bdc37986ef0aee5c1c09e88f1001a54c402390530eca061c85983d729be2ec485784d500d2159c03583a100f61a948c3805525663a2c12d830d09be01342f293b70806046c09a8175101e22bc44981a115164bc4546404d8b86013443b407b8eca38149868deb14e901ae06e80df0126266a034c00d0e6e3204a45935b10a60f7c5b44055805e16cc49091210b021bccb8388f12a62011c13e8401295e509c1da87c2805f537c0178935001a011c2da94dd027a01a435486ad0d4a0154a4a93bf0e6e2374887806b023629645dc807b01961c345c1407b91ba29645dc80cb17360dac637406b99d22fd454b8c63263a2e6202ac00d0e6e0152034d4dd027a00bc02380690236560c8134069823601ec035893529be5254a6e815300d2033c26f85b50b161bbc2bb813d001a49ac03e808d2446170a046d4df29ba054c03480cf0b6a162c37b86ef126a011c2f2876726161d143af95370d8e066c040927480fb003421e83871012426c2e185e526fd01eea6f94dd00d200bc2da858b0de615dc09e8935001a011ca6680792c2a339412d80bb070e2024089817480d716d4a6f804700d6533403c8627079a06d4000406b802601a6af783a129ba04f4a6f802f126a00340238f5d20ea01a408d806b00fa01ec5ff870d189901f6530870d150501ee0d08c2d0e1a3974638406b926a003401794df29ba04f4af783a11eba41d4023806919c652542da858b0aee1cdc0358bff2d62195c63285f9059e5ad4672406b926a0034a6f94dd027a0e847ae804700d252541b6915e80d30ca4034406580ca1d12017d4df005d0156194812526b653a2017c047005e007c19480570d4a57bc02a81a700d3020c6134055808e00bc02b86a52bde01543a08031074101963a586f880ab011c01780570b6a1a942c586ef0dee2f3c02a93e9048210ac3ae875f0d2a3d8c1f940558b16160c37985930d4a57bc02a80cd0ef225ec36091ec805f01a449a800d0e6e011ca4a807b0d4a57bc2da94dd028a412c09e83f507ee038c360806b19ca537435295ef1fda24d40068737008e3c3c31383cd165a019412d8001051a1bfc017407b926a5254034800d0e6e011c2da94dd00f204f4035cbf52a0a30c2034c9350c3216d4a6e858b28c21bbc37b861b011a004a015c02b17bd0146354877e808f16d4a6f94dd0296162ca3081530dde1bcc37b80470d4a024c15680510a56148c277806922b61a54167824f2c2a1de48f68d592d32004a034c0470d4a014429594dd02a616d4a30858b0296537c4f280690ef2415409b84dc80d3011c35294dd00a2148c277852b0b6a162c37980930dde1bdc055826723da061c0b8920307790146a6e814b0b6a162c37980470126054c37786f7055a1a94a6f856900a2) (ReplayFast.packedGroup 6 0xfbc1f682bd05921bdc1b486f501de04e405384df283207b4b5781a3027a044c12d83850bfe4e0204ac1270276003c00680950de611d40b0412f8d661cd442c812e82c705bc03d816f02b6046c355873500d225fc05c41618d5646bc315413b824e04ea026c5772046002a020c009009a4e7402041438a9a050a0afc54724c1056e2ee80b681bb12ac06e4011895a00420acc4b10021053e25a8010829b12dc008414b897600420a4c4bd0021051e2578010828b122c00841438b761402006c5d5001904ee2eb800c82731764006413789ea003209ac4fb001904c62f9800c825b17c4006412783660032092c5850019032604880c880bb00bc02e41238cd60d2a090c3f70691041eb768b3c820b5c6c1d440f187f20482072cd830021031638a8d1681575c7c51a409da2262032032c6c10e2a001a022c02f0089008608380e5005e0044078857f0246044c01080090b2204f404e80191e1e034412d8f0d2d6e0e1a010c1230226041c07880e5024a008408289db0135008605586ad0afe292c1fb80c500420de416691f90692019412696fa824b048c089810701e20224138812525e1048e07280f1024604b40938008825b1c5470588aa824f048c04480e501e234a400c81070bf609c430f8125912e204c507838682470394078812502460412092c0ab0e2a15fc0628379293502ae356802f09e25bcc96180ab20a23e92091c0e501e20f3c6ec810706da34a400c87150136048c4558d5d0011048e2bf938520c23212090c37b15e5047e1fb8214823b4b0400640098012338a07dc00901f500ae004802a823300240da40038012000a027c009009d00ee004803a822b002409d40f7801203da089c00919c904260048ba8820f00245f8410580123172081c00920210406004947a81f3002483d40f580123a92078c00929290396004947081c7002450b40e18012287206ec0090b6103560048c4c81a3002466140cf801230e2065c0091905031e0048c148177002465240b9801231aa05bc009196902d60048a3a8163002453e40af80122a42054c0091491028e0048bc4813f0024604409b80122cb2044c0091729020e0048b6a80ff0024616407d80122d4203dc009161d01c60048b1a80cf00245a3404d80122ac2023c00914a901060048ac4807b002457a402d80122b62013c0091505007e0048a608033002467340158d564aca007cef90019002e2bf800c8013002c38d801f0012003c38b801500261a8c303911f009a42ec8ac8e0b089d0056004801f0e36004c0078019002a002c02690a103fd003e004801f00320054005871b008e003c85081ff0025003e023871b003e002400580130d46181c208825b2176456408d81c1089d002600a800f29be0022007c015001e1bcca4f400f802a0ffc00586a7004e0064007814f015a0a5c07080410881009ea548014801f002c00a801f07fe5544013803d001e1c6c33b87170d4e40ec01680a902a2019c90282910dee027c1df92f280cf0ffc3538071066a361417d82aa807b1a9c38d86070261006600c8027a9be005200cc00b003e003c38d8067004e004a00ac0190236002c00a8107119a202c0af8019023605d4051881311ae041a00cc019197a002c00a86a700f61c6c007807f005e19d408388cd1016046c00c802d003e2ef446b883302c620640088ef500fa00f45b2850718fa337c245898b06aa41f48038fb103ee138c054913f219e38ec6e08dbd05623db201ec019224e00f203ec07b020e2334405800b002a2ef400f807c80ff01ec08388cd1016002c00a8bbd003e073403ec25b01e101ee00f80830032309a036cf67209a02da01ecc5f1e66122c6254015801e002c38d801f0026104412d802d007a0b1445b87fb025a181c035801502ed01ae0178138802b290c2bf946522b2342c35886d5147e0d542f08b5e801f01ac03d800b0d4e003c00c806d002a183400f87150d8211144f9802f28fe451453690ad075901b6035806d06e601f408380c7119901f6036837706ea1bdc007800b003251aca43807b258e364a03dc00f0e361afc009406d8016003c035860d0e32041c466801924ee0034a438737011101ae017800f00161c6c02bc6790535003e00780090252002a023c02f0011002e023800b003e00b438d8013024a007c00c8057020e235c41988d30efa0e2438d809b19c231f45048355131654a483e86d503ee040c35a86b70242209420983cf100201fa023c00b00ae041c46b8833119a202c00f802d00321c6c37d801319c231f4545898b03ca51ac0e8807d06b1002e02b806d001e002c023825b020e2334405801f0e3601ac224406d80da002c023825b00ae1c5c00f8e0b001a026c615817680db013402b40478e36011c0e6400b80ae01ec036800b270a06f203dd45f053e050c43c406d84b6041c466880b003e03c2035c27706e60fdc0358f9100f5019e5de8008808f1aa40178b5a805b019c023802d009b00bc38d804c808b19dc116402d808a046c01681cd04b6041c466880b119e1bec1c086e506762c2a022ca37005b019c08388cd1016006408d8b271272007c058802d015e05d4078825b008900b6058801f00322c9c08d8107119a202c036825b01e20e1c0bb813d005a5582058c93900322c9c08d8107119a202c0b780b900d9028e893825b008a01b2033c01f008e))) (q (q (ReplayFast.packedGroup 6 0x78a026cad701250036001802102361bfc1fb8019001a024c6b394bd016e067c15e8091009a4b2c095808f02a62eba049c00300421cd408a400d8032024c068800302361bfc05b800d013215e481181c5015d026609e805a801b000c08d80210e6a1bfc46280b70e7a204c419887b027a038c06580af00fe10e421d8141027e1024205835700b61bfc006896b0c02180c2f3815c812704f405b809182361bfc00c8d67033e01342c8408f8d66044a000c6a702ea2ef41fb89f3022255e41e68119000101d60058607193e00d4af5813500ea4d4c03040238046000c43c408ba0be148c045856a811b02346ce814f1f850236008814b1b3d021609b8522805b01f4131802c80f74a4c455407791ee3ae42de8f1a80e702641b080f919ea1f6a036c7670eb61b2c8f3402380461a8c007405d8e2e2f32021c0e90dad008e021802280b301fc04d8c4502ae0d4445a83c70a2a1b5a021c05907f2000c939823502a24a640f495ed00864bfc2da819680b31d9c4a340438206010a029c0030d4a21e2021c6790ad6042413e8f368047000c009400f801e000c43c897f00465ad438a8e010d82010c09480fc8087046c00482bd005209c4065805900fd00a600180888047000c044811b001e044c00dc07f225a026a007c00307f20f4497e971724e621e416b94c1035e1c5c1b982ad13f2003c98282950455003e36391ef014a04ca001c3f900060f4416694c12e2e003c05681dd0035003e00183f907a2003c16697170086008c0b0400f801e000c1fc94c1024e067c38b83730156109c014800900da17ec39f8fc7283e1d7445185e50d6222d42e380b92aae01ea021c3f900065c5c21383d1059a35d400782bd2982049c1b989f900520234358930524c21544021815f00a6537c231404380061c5c1b980ab07f21d140aa82aa801f000c036867b0085000e036867b00061064214800f0d5a02cc81e874b00ba049c1f383e5131a534c867925301e6149a02ec00f07f202cc4b9400f80ba4d6400785e50052002403685fb0e6a046c37e819f024e056c00680bb01261384abb405d801e000c215806d023600a4004805d24c2049c039405d80ba04b2039c3f9272a10a43ab842b00da19ec08d8029001249840399137001604e4a8493af07c60c4412d938d273606a2039c08f2881003e014800900da17ec08d86fd001e047202ec5fb0dfa003e068800d82b61cd42bc886710e601fa001c06d0cf60fe40068767128a105c01c802513b2000c3458ea280071d9c4a2802500063ebc4bf4003814215542a886ef0e2a45c4001400da22601cc15e82c9001a0bdc17d805d00ee003c036811b005200241fc809d024e04b4229407780e6003417b805d07f200a4036811b0de20fb404f8126801f01cc00682f700ba1d7c0428762801b01cc0069155001e0b2488980a7012201dc10680db24c102460488d5a814f45541fc92e107c2527a048c6ad0592444c08b809101921262048c3f907da1bc43b191d7005e38c2007c6ad0592444c1fc8127160613a48588077001d003603982c9057a444c036811b005200241fc8091013e049c1f686f706d21bc400681390eba04b409884df0e7e03bc94d80a7114a0c6c0f6909506fd027e00482bd013b056c04ac5fb0e6a1bf4433908d09c20252048c073057a00a4004806d0bf61cd408d86fd0d621a0c45288990122049c04a85dd11b902560639303017502460428029001201b42fd8073057a1ac434188a5212a046c1fc83ed06d21d141829356810b00a4004806d0bf601cc15e86b10dfa0fe43a6808d07da1bdc042800c811b00a4004806d0bf61bf4093808582b64dda039c02907f20fbc1f581ab024e1bc403980850e7e047a042c75f01030284930407387f20fac37883ef024e067c014800900da17ec08d80730e7e1ab43af875d0bca1ac42e380c7291a01ea039c3f907d61bc437b83ef024e06ac078802900e60f348df91c11b8e44f494695cd07320652039c0ed067249843b1406d80520b8c1fc81c300321a9c4f9808d177a0b4406b81110ce24de48048085227e0f340008f851c5a0c9c12291651b4a01b46e3808108520272007c00f001a049423e40378d26026a014c6ab12fe00dc1fc80950d5605bc08d8029003201cc8678313057a37c4089815b034901ce01b83f90d5601cc04f831a80e71aac04a812f006e01cc1fc8091015a029c07781ab085603fc8a9409f806e0254097802902de046c00c834701a6100c05e809e81a7056c39a83b30195027e3b18df1226901ce1fc80d925fa10a4189812106721bc43b14037812a0fe40b780290032046c01b92fd0846027a01bc095023600a400c816f00e600dc04fc25b02b61cd4a31807e80e709dc12d809502de056c01480190e6a046c08982a701a60f3407d8073013e1acc03440d387f21c5c1b983d1084e35841e18301021d0246355809101a6037c18b93ef06c904be355897f005205bc0a1811b0032058c09d84e102b61aac06d85510a8e04bc0898df1144246d40818dc31fe605647fe413b9eba04ec04780ad02c3407ca4f413b82c600a40b7814302c204ea0b1c6ab02de056c08d86ff0052006439a816301721acc0898a2100f6040c88e416180520f3438b842524c104ee711851b02bd025608d8029003205bc1fc81271ace4b9c04a812d02621d443a687492226) (ReplayFast.packedGroup 6 0x2c28d8006800b008400940018026008c00f8005004a164c0c3800f0001009601e8005003e50c4013827d20be191c32780230b1600e42c9800b27c604f439b80eb001e046c704912500ed0016002800d969e004a002c013002e09f401e8025005e00c400f8023001e382478f8d6b01ba21bc3c48039000a3c5c10f8ee28013004c02a802100120032008c187002100060218045000205640204045828e05246c840439b1e3e8c0a68fa6801b00347fb403f8b1650c42c0803e801f003ca864007801e001a00ec00f0199000600e800080830124000403f8246000201ed4e5000100eea9d80008073530c0004037a1660002019c765000100c63938000805b1c3c000402b8b660002014c00f0861009e3338000804b19ac0004023801e0d82010c72b0001007e2db800080331e7c0004017aa620002009d3ff000100468298000801f36fc0004009801236e40088dc0801b400c0ac8dc88013052c0a78ff0800b060c2c78004800f167404091b124c100160008921253a4964a99805480070004a98856a8003002400186ab001a001401080e10196000408d802f2dce0a0c04586ff1e92162c78781071742062c04d8019011a1cd488e4005800600240b780008007003400780830146005c05c8005000e033c0018019239200f2001c00d001e002400b80b9000a0304003802f00060432002c00f001a002400b80b90d520014009800d001e005c05c8009148a04f400287370042020c051822300790016010800f001a002400b80b90d52028c002805b003204f40438f0e802f141c000400f8002003c005949f0042003c00486a9000a006439a800b0b2204f4787825b11ee046a009c009005e0ad40308411001a03e433b836103b22e8406286c101ca4c14718815e801f00040078737001a002401786a9000e0084009806725ca1df400f88ab01f20d845d086d70ab20392009c00f002e004a00fc0450011005e3be8009002e096c45584110226463400c4013800e008439b887f0dfe046a007c00f002605d200bc3531ce20022009c0210012000408d944f04b6449c40787fd0efa022400483530466575c00c400f8002046c0ba873706da0024831945513590026000802f0026044c004814501a1002600f8013000200bc337800f0d5a3bd47e8800901660ffc55a8b188013002400981130042046c011801700e1008e01280090236008400981130e120db439c85f90dfa008a012c01f02e9008e43382bf206d004e000802f0026003c01180570031008e000801f0012046c0ba800d06da261c12d805f0195004e0068013000200bc02b8001005e002438a801f02ea19e437e80210202219c84a887f0efa237444c811b005e00642fd86ad103204f42c8808b28661eca00fc11b003e002400c87350002001c0108036803f000400783f7000e297c168803108e2006e37b945b224a0fc2007c013001b003400087150ece34f4007801f003621e452b84191a824e8c05082131ec649842c5818b00b5007e69e8715129e01ec4558a4500a25c64415858900f1006e0078019000234f40848009271a225c4098062801f000469e802f001a0a6c0378678801b003400087670d5201ac01787ef0de61bb402593aa801b19c4000802f1a7a042413e800f001a046a007c113001217e4084827d01ee0104799813d287d003608980090bf2000469e861f112e204c017879b224e04f4ae984a51e660514015927301a9001e029800e800b04dc7b486070d3e0cfc31580850a524cdc0078c1080071a8c98980c48003001c0028eb50002046c00180190012378c04d40078236000400389ad0e72032c0028003003200dc12d8ee50efa02dc39c80090d56026c1aa804300d237cc0474007816e00842ee800b293d001600180190002046c04491c90135000e002802102a2000c02d40058002046c96b80990007000c00280010e72046c37f815b11ba443c96b813d135a096c0038113013600041b68a130012181c0d1400782b6000408d836d079e1a9c38a86c12d7e0af416580bf07b6424c201819f01ea02bc7e2875d07160834b4890c305550016abc80038002001408d836d016e022400180091006044cb4c80588007001408d80e10112181c351806f0226000c03a800b193e017400d4003823602240018000800b046c065801301120d4c00284108007056c00140058d46181c07080b700020f3c12d94a3135a331c2ee807f001604d464f805c800705fc04d4001800205d405b809b000a008c3b380030236001c3728735003201940898a1301860022003d273003e001c006401f8dfe098c3ed8021007e007a006c6ff005202a4073807c800f00b4131802900424b94a82877d027a537402140058046046c002808904c6026a002c003000e02241b08d051a060034010887f0ffa0bd404b8004801b019c3ed8046800f0d840019439000e019c023804f19e601ca003c089000b1bfc03980ae80070d1c01c80f8800300040ba80190236000c37f8021001a00e41ad803b000a044c9d886f102163f9a002c13d0236009c0018ad7006600e41ae8419020a00943b380210e2a01b400380a119264d3c10981312e160af417d8095000a00245058102807700340268018804f000c56b803300720d6c1ae8419020a1d9c058801f004e02d401d94ed000e02842f286b101de084c098970b057a)) (q (ReplayFast.packedGroup 2 0x24002803e800f000c01980150001000e01680190016001c00b917b007a0014007801100024d0c0018054801f00142c9400b803203b407580290075001e0078019005a00cc00f803d0b16164c01f800b002200247188006801f00b40198037005600bc0068001003a0e8401a9301003200b4019858b00aa) (ReplayFast.packedGroup 1 0xf40068039000600140048007000200741d082cd07ee006c2c540098002000c01992b50ad6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43659 : (runProg 6 (evenMask 217) (s43659,get4 s43659 0) p43659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h54 h56 h64 h76 h84 h90 h98 h106 h107 h110 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,Z7824,(R u1 Z3 1)⟩,⟨(R u7 Z722 7),Z4625,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1547 u90 90),Z5431,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2524 57),Z6925,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u76 Z185 76),Z3750,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5023 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1734 u42 42),(R (R Z5634 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2740 u54 54),Z7216,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z342 7),Z4064,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R Z5133 u84 84),Z1108,Z1108⟩,⟨Z1921,Z6245,Z1921,Z1921⟩,⟨Z3018,(R Z7463 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5280 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6813,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3341,(R Z7641 u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z779 u12 12),Z4676,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1589 127),Z5482,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6992 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z271,Z3801,Z271,Z271⟩,⟨Z958,(R Z5060 u84 84),Z958,Z958⟩,⟨(R Z1813 u107 107),Z5703,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2771 u125 125),Z7275,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4130 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R Z5167 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1966,Z6519,Z1966,Z1966⟩,⟨(R (R Z3094 u28 28) u64 64),Z7519,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z609,Z4340,Z609,Z609⟩,⟨Z1370,(R Z5316 u90 90),Z1370,Z1370⟩,⟨Z2206,(R Z6843 u28 28),Z2206,Z2206⟩,⟨Z3386,(R Z7703 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4925,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,Z5534,Z1637,Z1637⟩,⟨Z2642,(R Z7032 u52 52),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),Z3835,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z1044,Z1044⟩,⟨Z1849,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1849,Z1849⟩,⟨(R u127 Z2862 127),(R Z7322 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z457,(R Z4168 u84 84),Z457,Z457⟩,⟨(R u71 Z1172 71),(R Z5200 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z6723 u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),Z7583,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z651,(R (R Z4396 u48 48) u112 112),Z651,Z651⟩,⟨Z1392,(R (R (R Z5345 u48 48) u90 90) u112 112),Z1392,Z1392⟩,⟨Z2313,(R Z6867 u52 52),Z2313,Z2313⟩,⟨Z3446,(R (R Z7739 u28 28) u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3691,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z4964,Z873,Z873⟩,⟨Z1658,Z5573,Z1658,Z1658⟩,⟨Z2663,(R Z7148 u98 98),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,(R (R (R Z5108 u48 48) u84 84) u112 112),Z1075,Z1075⟩,⟨Z1879,(R (R Z5839 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u57 Z2942 57),(R Z7393 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4226 u48 48) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5238 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2046 56),Z6772,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7605 u98 98),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z686,(R (R Z4487 u48 48) u112 112),Z686,Z686⟩,⟨Z1481,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1481,Z1481⟩,⟨(R u62 Z2368 62),(R Z6891 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3505,Z7776,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z7843,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R (R Z4649 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,Z5441,Z1558,Z1558⟩,⟨(R u121 Z2541 121),Z6941,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3757,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z919,Z5034,Z919,Z919⟩,⟨Z1770,Z5655,Z1770,Z1770⟩,⟨Z2748,(R Z7225 u52 52),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z362 71),Z4092,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1115,(R Z5140 u84 84),Z1115,Z1115⟩,⟨Z1925,Z6405,Z1925,Z1925⟩,⟨(R u57 Z3032 57),(R Z7491 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4291 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1341,Z5287,Z1341,Z1341⟩,⟨(R u106 Z2166 106),Z6822,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3355,Z7667,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z783 u12 12) u48 48),Z4704,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u127 Z1594 127),(R (R Z5489 u48 48) u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6996 u28 28),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩⟩,⟨⟨Z288,Z3818,Z288,Z288⟩,⟨(R Z967 u84 84),(R Z5065 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1817 u107 107),Z5726,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),Z7287,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4139 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6559 u28 28),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z3115,(R (R Z7529 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨Z625,Z4347,Z625,Z625⟩,⟨Z1376,(R Z5321 u90 90),Z1376,Z1376⟩,⟨Z2242,(R Z6848 u98 98),Z2242,Z2242⟩,⟨Z3413,Z7712,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4935,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1642,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1642,Z1642⟩,⟨Z2646,Z7084,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z312 7),Z3854,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1051,(R Z5090 u84 84),Z1051,Z1051⟩,⟨Z1853,(R Z5812 u107 107),Z1853,Z1853⟩,⟨(R u127 Z2866 127),(R Z7333 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4184 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1183,Z5210,Z1183,Z1183⟩,⟨(R u71 Z2013 71),Z6741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3243 127),Z7587,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z656,Z4422,Z656,Z656⟩,⟨(R u76 Z1430 76),(R Z5355 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2320,(R Z6876 u52 52),Z2320,Z2320⟩,⟨Z3456,(R (R Z7744 u28 28) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z878,(R (R Z4972 u48 48) u112 112),Z878,Z878⟩,⟨(R u1 Z1668 1),(R (R Z5601 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2695,Z7158,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R Z5115 u84 84),Z1082,Z1082⟩,⟨Z1895,Z5858,Z1895,Z1895⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4239,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1235,Z5243,Z1235,Z1235⟩,⟨Z2069,Z6788,Z2069,Z2069⟩,⟨(R u126 Z3303 126),Z7614,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4526 u48 48) u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1490,(R Z5395 u90 90),Z1490,Z1490⟩,⟨(R Z2423 u48 48),Z6895,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3512,(R Z7792 u52 52),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R (R Z4655 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1578 u63 63),(R (R Z5457 u48 48) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2548 121),Z6970,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,(R (R Z5040 u48 48) u112 112),Z935,Z935⟩,⟨Z1787,(R (R Z5680 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2757,(R (R Z7249 u28 28) u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),Z4100,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1123,(R (R Z5157 u84 84) u107 107),Z1123,Z1123⟩,⟨Z1931,Z6431,Z1931,Z1931⟩,⟨(R u121 Z3046 121),(R Z7499 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4315,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1358,(R (R Z5293 u48 48) u112 112),Z1358,Z1358⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z6832,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3373,(R Z7683 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z790 76),(R Z4909 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1600,Z5497,Z1600,Z1600⟩,⟨Z2625,Z7002,Z2625,Z2625⟩⟩,⟨⟨Z292,Z3825,Z292,Z292⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1822,(R (R Z5733 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2825,Z7301,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4155 u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5181 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R Z6647 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3120 u122 122),Z7548,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z632,Z4356,Z632,Z632⟩,⟨Z1384,(R (R Z5331 u90 90) u107 107),Z1384,Z1384⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),(R Z6857 u98 98),(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨Z3424,(R Z7716 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R Z4943 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1649,Z5560,Z1649,Z1649⟩,⟨Z2651,(R Z7105 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,(R (R (R Z5095 u48 48) u84 84) u112 112),Z1058,Z1058⟩,⟨Z1863,(R (R Z5821 u48 48) u112 112),Z1863,Z1863⟩,⟨(R u56 Z2888 56),Z7337,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4199,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u56 Z1195 56),Z5220,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2021 71),Z6751,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3247 127),(R Z7591 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z665,(R (R Z4443 u48 48) u112 112),Z665,Z665⟩,⟨Z1458,(R Z5365 u90 90),Z1458,Z1458⟩,⟨Z2339,Z6880,Z2339,Z2339⟩,⟨Z3472,(R (R Z7752 u28 28) u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z160,Z3732,Z160,Z160⟩,⟨Z882,Z4994,Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5623 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7176,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z334,Z3915,Z334,Z334⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5121 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1902,Z6031,Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z7427,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4259 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1248 57),(R (R Z5251 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6799,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3322,Z7624,Z3322,Z3322⟩⟩,⟨⟨Z705,Z4539,Z705,Z705⟩,⟨(R Z1498 u125 125),(R (R (R Z5401 u48 48) u90 90) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2441 127),(R Z6899 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3521,(R (R Z7801 u52 52) u98 98),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R (R Z4666 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1583 127),(R Z5475 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2560,(R Z6982 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z267,Z3784,Z267,Z267⟩,⟨Z942,Z5052,Z942,Z942⟩,⟨Z1791,(R (R Z5688 u48 48) u112 112),Z1791,Z1791⟩,⟨(R Z2766 u125 125),(R Z7267 u98 98),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4123 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1127,(R (R Z5161 u84 84) u107 107),Z1127,Z1127⟩,⟨(R Z1948 u54 54),(R Z6487 u52 52),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u121 Z3059 121),Z7515,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4322,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1364 u28 28),Z5301,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,(R Z6837 u52 52),Z2196,Z2196⟩,⟨Z3380,(R Z7693 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R u76 Z801 76),(R Z4917 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z7018,Z2633,Z2633⟩⟩,⟨⟨Z296,Z3829,Z296,Z296⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5076 u84 84) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1829,(R Z5790 u107 107),Z1829,Z1829⟩,⟨(R u56 Z2831 56),Z7309,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4164 u48 48) u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5195 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R Z6683 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7562 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z646,Z4380,Z646,Z646⟩,⟨Z1388,(R Z5336 u90 90),Z1388,Z1388⟩,⟨(R u76 Z2288 76),(R (R Z6861 u52 52) u98 98),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3430,(R Z7725 u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,Z4958,Z859,Z859⟩,⟨Z1654,(R (R Z5567 u48 48) u112 112),Z1654,Z1654⟩,⟨Z2658,(R Z7130 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,(R Z5100 u84 84),Z1070,Z1070⟩,⟨(R Z1868 u98 98),Z5828,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u57 Z2938 57),(R (R Z7360 u28 28) u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z506,(R Z4219 u107 107),Z506,Z506⟩,⟨Z1203,Z5229,Z1203,Z1203⟩,⟨Z2030,Z6760,Z2030,Z2030⟩,⟨(R u127 Z3257 127),(R (R Z7595 u28 28) u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z680,Z4472,Z680,Z680⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6887,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3498,(R (R Z7761 u28 28) u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3738,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z909,(R (R Z5005 u48 48) u112 112),Z909,Z909⟩,⟨(R Z1706 u98 98),Z5628,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7202,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3947 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1104,(R (R Z5129 u84 84) u107 107),Z1104,Z1104⟩,⟨Z1911,Z6075,Z1911,Z1911⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7446 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4281 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1279 121),(R (R Z5261 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z6807,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,(R Z7630 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R Z4602 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),(R (R Z5424 u48 48) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),Z6919,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z7812 u98 98),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7825 u52 52),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4627,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u57 Z2525 57),Z6926,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R Z190 u84 84),Z3752,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z915 u90 90),(R Z5027 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1735,(R (R Z5636 u48 48) u112 112),Z1735,Z1735⟩,⟨(R Z2741 u54 54),(R Z7217 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4068,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1109,(R Z5134 u84 84),Z1109,Z1109⟩,⟨Z1922,Z6357,Z1922,Z1922⟩,⟨(R u57 Z3020 57),(R Z7472 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5283 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6814,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3351,(R Z7646 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3609,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z780 u12 12) u48 48),Z4679,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1590,Z5484,Z1590,Z1590⟩,⟨Z2599,(R (R Z6993 u28 28) u98 98),Z2599,Z2599⟩⟩,⟨⟨Z272,Z3803,Z272,Z272⟩,⟨Z961,(R Z5061 u84 84),Z961,Z961⟩,⟨Z1814,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1814,Z1814⟩,⟨(R u126 Z2803 126),(R Z7276 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4131 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1137 7),(R Z5168 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6527 u52 52),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7520 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4342 u48 48) u112 112),Z615,Z615⟩,⟨Z1372,(R (R Z5318 u90 90) u107 107),Z1372,Z1372⟩,⟨Z2207,(R Z6844 u28 28),Z2207,Z2207⟩,⟨Z3388,(R Z7705 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),Z4926,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1638,(R (R Z5535 u48 48) u112 112),Z1638,Z1638⟩,⟨Z2643,(R Z7045 u98 98),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),Z3837,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R (R Z5082 u84 84) u90 90),Z1046,Z1046⟩,⟨Z1850,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1850,Z1850⟩,⟨Z2863,Z7326,Z2863,Z2863⟩⟩,⟨⟨(R Z461 u12 12),(R Z4170 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1174 71),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z6724,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),Z7584,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z652,Z4399,Z652,Z652⟩,⟨Z1393,(R Z5346 u90 90),Z1393,Z1393⟩,⟨Z2316,Z6869,Z2316,Z2316⟩,⟨Z3447,(R (R Z7741 u28 28) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3692,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z4967,Z875,Z875⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨Z2664,(R (R Z7150 u52 52) u98 98),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z327 71),Z3876,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R Z5109 u84 84),Z1076,Z1076⟩,⟨Z1883,(R (R Z5841 u48 48) u112 112),Z1883,Z1883⟩,⟨(R u57 Z2943 57),Z7400,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4227 u48 48) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5239,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),Z6774,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7607 u98 98),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨Z1484,(R Z5391 u90 90),Z1484,Z1484⟩,⟨(R (R Z2370 u42 42) u48 48),Z6892,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3506,Z7777,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R Z7844 u52 52),(R u1 Z11 1)⟩,⟨(R u71 Z739 71),(R (R Z4650 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1559,Z5446,Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z6954,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z924,(R (R Z5036 u48 48) u112 112),Z924,Z924⟩,⟨Z1773,(R (R Z5656 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2749,Z7241,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4095 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,(R (R (R Z5141 u48 48) u84 84) u112 112),Z1118,Z1118⟩,⟨Z1926,Z6407,Z1926,Z1926⟩,⟨(R u57 Z3033 57),Z7494,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4294 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1352,Z5288,Z1352,Z1352⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z6824,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3357,Z7668,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z784 u12 12) u48 48),Z4716,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u127 Z1595 127),(R (R Z5490 u48 48) u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z6998 u28 28),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩⟩,⟨⟨Z289,Z3822,Z289,Z289⟩,⟨(R Z968 u84 84),(R (R (R Z5066 u48 48) u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1818,Z5728,Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z7290 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4142 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R Z6563 u28 28) u52 52),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z3117,(R Z7530 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z628,Z4348,Z628,Z628⟩,⟨Z1377,(R Z5325 u90 90),Z1377,Z1377⟩,⟨Z2250,Z6851,Z2250,Z2250⟩,⟨Z3415,Z7713,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R Z4938 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1643,(R Z5553 u107 107),Z1643,Z1643⟩,⟨Z2647,(R Z7093 u52 52),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,(R Z5091 u84 84),Z1053,Z1053⟩,⟨Z1854,(R (R Z5817 u48 48) u112 112),Z1854,Z1854⟩,⟨(R u127 Z2868 127),Z7334,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4191 u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1187,Z5214,Z1187,Z1187⟩,⟨(R u71 Z2016 71),Z6743,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3244 127),(R Z7588 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z657,Z4427,Z657,Z657⟩,⟨(R u76 Z1439 76),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2332,Z6877,Z2332,Z2332⟩,⟨Z3469,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z879,Z4973,Z879,Z879⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2700,Z7163,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R Z5116 u84 84),Z1088,Z1088⟩,⟨Z1897,Z5987,Z1897,Z1897⟩,⟨(R u57 Z2948 57),Z7416,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4248,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1239 57),Z5245,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6795,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4527 u48 48) u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1495 u125 125),(R (R (R Z5397 u48 48) u90 90) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6896,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3515,(R Z7798 u98 98),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R (R Z4658 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1579 u63 63),Z5458,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2550 121),(R Z6972 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z938,Z5042,Z938,Z938⟩,⟨Z1788,Z5683,Z1788,Z1788⟩,⟨Z2758,(R Z7250 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1124,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z1124,Z1124⟩,⟨Z1935,(R Z6443 u52 52),Z1935,Z1935⟩,⟨(R u121 Z3048 121),(R Z7512 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4316,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1359,(R (R Z5294 u48 48) u112 112),Z1359,Z1359⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z6834,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3375,(R (R Z7689 u28 28) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z795 76),(R Z4910 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨Z2629,Z7003,Z2629,Z2629⟩⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨Z976,(R (R Z5073 u84 84) u90 90),Z976,Z976⟩,⟨Z1823,(R (R Z5734 u48 48) u112 112),Z1823,Z1823⟩,⟨(R u56 Z2826 56),Z7302,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4159 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5188 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),(R Z6667 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3123 u122 122),(R Z7550 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z635,Z4364,Z635,Z635⟩,⟨Z1385,(R Z5332 u90 90),Z1385,Z1385⟩,⟨(R u106 Z2282 106),(R Z6858 u98 98),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3425,Z7717,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1650,Z5562,Z1650,Z1650⟩,⟨Z2652,Z7106,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1062,(R Z5096 u84 84),Z1062,Z1062⟩,⟨Z1864,Z5823,Z1864,Z1864⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7338,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4203,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u56 Z1197 56),Z5223,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2022 71),(R Z6756 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z3254 127),(R Z7592 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z676 u30 30),Z4447,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1461,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z6884,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3489,(R Z7754 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3733,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z884,(R (R Z4995 u48 48) u112 112),Z884,Z884⟩,⟨(R u65 Z1701 65),(R (R Z5625 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7178 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z3919,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5123 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1903,Z6057,Z1903,Z1903⟩,⟨(R u121 Z2961 121),Z7428,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4260 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1274 121),Z5254,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6801,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3323,(R Z7625 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),(R Z5403 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2443 127),Z6900,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3522,(R Z7803 u98 98),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,(R (R Z4667 u48 48) u112 112),Z754,Z754⟩,⟨Z1585,(R Z5476 u107 107),Z1585,Z1585⟩,⟨Z2570,Z6985,Z2570,Z2570⟩⟩,⟨⟨Z268,Z3786,Z268,Z268⟩,⟨Z943,(R (R Z5057 u84 84) u90 90),Z943,Z943⟩,⟨Z1792,(R (R Z5689 u48 48) u112 112),Z1792,Z1792⟩,⟨(R Z2767 u125 125),(R Z7269 u98 98),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z386,(R (R Z4126 u84 84) u90 90),Z386,Z386⟩,⟨Z1128,(R (R Z5163 u84 84) u107 107),Z1128,Z1128⟩,⟨Z1953,(R Z6503 u98 98),Z1953,Z1953⟩,⟨Z3071,Z7516,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z597 76),Z4328,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1365 u28 28),Z5308,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,(R Z6839 u28 28),Z2198,Z2198⟩,⟨Z3382,(R (R Z7695 u28 28) u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u112 112),(R Z4919 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5524,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7020 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z297,Z3830,Z297,Z297⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5077 u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1831,(R Z5791 u107 107),Z1831,Z1831⟩,⟨(R u56 Z2832 56),(R Z7310 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z436,(R Z4165 u84 84),Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z5196 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R Z6695 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3182 62),(R Z7568 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z647,(R Z4387 u107 107),Z647,Z647⟩,⟨Z1389,(R Z5340 u90 90),Z1389,Z1389⟩,⟨Z2295,Z6864,Z2295,Z2295⟩,⟨Z3441,Z7727,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3677,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z864,(R (R Z4959 u48 48) u112 112),Z864,Z864⟩,⟨Z1655,(R (R Z5568 u48 48) u112 112),Z1655,Z1655⟩,⟨Z2660,(R (R Z7135 u28 28) u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,(R Z5104 u84 84),Z1072,Z1072⟩,⟨Z1869,Z5830,Z1869,Z1869⟩,⟨(R u57 Z2939 57),Z7364,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z509,Z4221,Z509,Z509⟩,⟨Z1210,Z5231,Z1210,Z1210⟩,⟨(R u56 Z2033 56),Z6761,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7596 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z681,(R Z4478 u107 107),Z681,Z681⟩,⟨(R Z1472 u30 30),(R (R Z5384 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2347 u125 125),Z6888,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,(R (R Z7764 u28 28) u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3739,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z911 u84 84) u90 90),Z5006,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1713,Z5630,Z1713,Z1713⟩,⟨Z2719,Z7204,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z339 7),Z3967,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z5130 u84 84),Z1105,Z1105⟩,⟨Z1914,(R Z6095 u52 52),Z1914,Z1914⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7451 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4283 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1280 121),Z5266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),(R Z6808 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,(R Z7632 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4621 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),Z5425,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),Z6920,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,(R (R Z7813 u52 52) u98 98),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,Z7827,(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4628,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z5435,Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z6927,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z194,Z3754,Z194,Z194⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5029 u48 48) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1736 u42 42),Z5639,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2743 u54 54),Z7220,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z344 7),Z4076,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1112,(R Z5136 u84 84),Z1112,Z1112⟩,⟨Z1923,Z6359,Z1923,Z1923⟩,⟨(R u57 Z3021 57),Z7479,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4289 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1312 u28 28),(R (R Z5285 u48 48) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6816 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R (R Z7650 u28 28) u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z781 u12 12) u48 48),Z4688,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1591,Z5486,Z1591,Z1591⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6994 u28 28),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩⟩,⟨⟨Z284,Z3805,Z284,Z284⟩,⟨(R Z964 u84 84),(R Z5062 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1815 u107 107),(R Z5723 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2806 126),Z7283,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4135 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),(R Z5170 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6543 u28 28),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3102,(R Z7524 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z620,(R (R Z4343 u48 48) u112 112),Z620,Z620⟩,⟨Z1373,(R Z5319 u90 90),Z1373,Z1373⟩,⟨Z2210,(R (R Z6846 u28 28) u52 52),Z2210,Z2210⟩,⟨Z3390,(R Z7707 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4929,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1639,Z5536,Z1639,Z1639⟩,⟨Z2644,Z7063,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z308 7),Z3839,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1047,(R (R Z5086 u84 84) u90 90),Z1047,Z1047⟩,⟨Z1851,(R Z5805 u107 107),Z1851,Z1851⟩,⟨Z2864,Z7331,Z2864,Z2864⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4172 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1175 71),(R Z5202 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),Z6726,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7585,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z653,Z4408,Z653,Z653⟩,⟨(R u76 Z1426 76),(R Z5350 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,Z6874,Z2318,Z2318⟩,⟨Z3449,(R (R Z7742 u28 28) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z4968,Z876,Z876⟩,⟨(R u1 Z1663 1),Z5582,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z7153,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3877,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,(R Z5111 u84 84),Z1077,Z1077⟩,⟨Z1893,(R (R Z5845 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u57 Z2944 57),Z7404,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4229,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5240 u48 48) u112 112),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2052 u48 48),(R Z6785 u98 98),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7608 u98 98),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z695,Z4500,Z695,Z695⟩,⟨Z1485,(R Z5392 u90 90),Z1485,Z1485⟩,⟨Z2401,(R Z6893 u98 98),Z2401,Z2401⟩,⟨Z3509,Z7778,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7845,(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R (R Z4651 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1574,(R (R Z5447 u48 48) u112 112),Z1574,Z1574⟩,⟨(R u121 Z2544 121),(R Z6961 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,(R (R Z5037 u48 48) u112 112),Z926,Z926⟩,⟨Z1779,Z5661,Z1779,Z1779⟩,⟨Z2751,Z7245,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4096 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1119,(R Z5144 u84 84),Z1119,Z1119⟩,⟨Z1928,(R Z6409 u28 28),Z1928,Z1928⟩,⟨(R u57 Z3034 57),Z7496,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4296 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1353,Z5290,Z1353,Z1353⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6829 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3359,Z7673,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z785 76),(R (R Z4905 u84 84) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 Z1597 127),(R (R Z5492 u48 48) u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2612 u98 98) u122 122),(R (R Z6999 u28 28) u52 52),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,⟨Z969,(R Z5067 u84 84),Z969,Z969⟩,⟨Z1819,Z5730,Z1819,Z1819⟩,⟨(R u126 Z2818 126),Z7295,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4147 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R Z6567 u28 28),Z1977,Z1977⟩,⟨(R Z3118 u122 122),(R Z7537 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z629,Z4352,Z629,Z629⟩,⟨Z1379,(R Z5328 u90 90),Z1379,Z1379⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6852,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3417,Z7714,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R Z4939 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1644,(R Z5557 u107 107),Z1644,Z1644⟩,⟨Z2648,(R Z7097 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z315 7),Z3859,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,(R (R Z5093 u84 84) u107 107),Z1054,Z1054⟩,⟨Z1861,(R (R Z5818 u48 48) u112 112),Z1861,Z1861⟩,⟨(R u127 Z2869 127),(R Z7335 u98 98),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u106 Z473 106),Z4195,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u56 Z1191 56),(R (R Z5215 u48 48) u112 112),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2018 71),Z6744,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3245 127),(R (R Z7589 u28 28) u98 98),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z659,(R Z4434 u107 107),Z659,Z659⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5357 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2334,Z6878,Z2334,Z2334⟩,⟨Z3470,(R Z7749 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3725,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z880,(R (R Z4984 u48 48) u112 112),Z880,Z880⟩,⟨Z1680,(R Z5617 u107 107),Z1680,Z1680⟩,⟨Z2706,(R Z7168 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z332 71),(R Z3903 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1097 u30 30),(R Z5119 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1899,Z6011,Z1899,Z1899⟩,⟨(R u121 Z2955 121),Z7418,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4254 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1242 57),Z5247,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u112 112),(R Z6796 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3319,(R Z7616 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4528 u48 48) u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1496 u125 125),(R (R (R Z5398 u48 48) u90 90) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6897,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3517,(R Z7799 u98 98),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R (R Z4659 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,Z5462,Z1580,Z1580⟩,⟨(R u121 Z2551 121),Z6975,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z940,Z5043,Z940,Z940⟩,⟨Z1789,Z5685,Z1789,Z1789⟩,⟨Z2761,(R (R Z7255 u28 28) u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1125,(R (R Z5159 u84 84) u107 107),Z1125,Z1125⟩,⟨Z1937,(R Z6455 u28 28),Z1937,Z1937⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7513,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4318,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1361,(R (R Z5296 u48 48) u112 112),Z1361,Z1361⟩,⟨Z2191,Z6835,Z2191,Z2191⟩,⟨Z3376,(R Z7690 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z796 76),(R (R Z4912 u84 84) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1614,Z5513,Z1614,Z1614⟩,⟨Z2630,Z7016,Z2630,Z2630⟩⟩,⟨⟨Z294,Z3827,Z294,Z294⟩,⟨Z982,(R (R Z5074 u84 84) u90 90),Z982,Z982⟩,⟨Z1825,(R (R Z5736 u48 48) u112 112),Z1825,Z1825⟩,⟨(R u56 Z2828 56),Z7307,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R Z5193 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z6675,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7557,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z641,Z4376,Z641,Z641⟩,⟨Z1386,(R (R (R Z5333 u48 48) u90 90) u112 112),Z1386,Z1386⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z6859 u98 98),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3427,Z7723,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z4950 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1652,Z5564,Z1652,Z1652⟩,⟨Z2656,(R Z7120 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),Z3863,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,(R Z5097 u84 84),Z1064,Z1064⟩,⟨(R Z1866 u98 98),Z5824,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7342,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4208,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u56 Z1200 56),Z5227,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2023 71),Z6757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3255 127),(R Z7593 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z677 u30 30),Z4450,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1464,(R Z5371 u90 90),Z1464,Z1464⟩,⟨(R (R Z2344 u110 110) u125 125),Z6885,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3493,(R (R Z7757 u28 28) u52 52),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3735,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z887,Z4996,Z887,Z887⟩,⟨(R u65 Z1703 65),Z5626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2716 u84 84),Z7195,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z336 7),Z3923,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5125 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1905,Z6059,Z1905,Z1905⟩,⟨(R u121 Z2962 121),Z7437,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4263 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6802,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3326,Z7627,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1530 126),(R Z5406 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6911,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3524,(R Z7808 u98 98),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R (R Z4668 u48 48) u112 112),Z758,Z758⟩,⟨(R u127 Z1586 127),(R Z5479 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6986,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z269,Z3787,Z269,Z269⟩,⟨Z954,(R Z5058 u84 84),Z954,Z954⟩,⟨Z1794,(R (R Z5691 u48 48) u112 112),Z1794,Z1794⟩,⟨(R Z2769 u125 125),Z7273,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z387,(R (R Z4127 u84 84) u90 90),Z387,Z387⟩,⟨Z1129,(R (R (R Z5165 u48 48) u84 84) u112 112),Z1129,Z1129⟩,⟨Z1954,Z6507,Z1954,Z1954⟩,⟨(R (R Z3092 u52 52) u64 64),Z7517,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4334 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1368,(R Z5313 u90 90),Z1368,Z1368⟩,⟨Z2200,(R (R Z6840 u28 28) u98 98),Z2200,Z2200⟩,⟨Z3384,(R Z7696 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4922,Z811,Z811⟩,⟨Z1633,(R (R Z5525 u48 48) u112 112),Z1633,Z1633⟩,⟨(R Z2635 u52 52),Z7024,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z298,Z3832,Z298,Z298⟩,⟨Z1023,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1023,Z1023⟩,⟨Z1833,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1833,Z1833⟩,⟨Z2838,Z7314,Z2838,Z2838⟩⟩,⟨⟨Z440,(R Z4166 u84 84),Z440,Z440⟩,⟨(R u71 Z1169 71),(R Z5197 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z6711 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z7578 u28 28),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨Z649,(R (R Z4394 u48 48) u112 112),Z649,Z649⟩,⟨Z1390,(R Z5341 u90 90),Z1390,Z1390⟩,⟨Z2304,Z6865,Z2304,Z2304⟩,⟨Z3443,(R Z7728 u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z866,Z4960,Z866,Z866⟩,⟨Z1656,(R (R Z5570 u48 48) u112 112),Z1656,Z1656⟩,⟨Z2661,(R Z7145 u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z324 71),Z3873,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1073,(R (R Z5106 u84 84) u107 107),Z1073,Z1073⟩,⟨(R Z1870 u98 98),Z5833,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u57 Z2940 57),(R Z7370 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z512,Z4223,Z512,Z512⟩,⟨Z1222,Z5235,Z1222,Z1222⟩,⟨(R u56 Z2036 56),Z6767,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7603 u52 52),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z683,Z4484,Z683,Z683⟩,⟨Z1473,(R (R Z5385 u90 90) u107 107),Z1473,Z1473⟩,⟨(R u62 Z2356 62),Z6889,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3501,(R (R Z7766 u28 28) u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3741,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z912 u84 84) u90 90),Z5010,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1724,(R (R Z5632 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2735,Z7212,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1106,(R (R (R Z5131 u48 48) u84 84) u112 112),Z1106,Z1106⟩,⟨Z1919,(R Z6195 u28 28),Z1919,Z1919⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7454,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1282 u90 90),(R (R (R Z5278 u48 48) u107 107) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2105 u42 42),(R Z6810 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3335,Z7636,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4623 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1542 126),Z5427,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2516 57),Z6921,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3531,Z7818,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R Z7828 u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4644,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,(R (R Z5436 u48 48) u112 112),Z1556,Z1556⟩,⟨(R u121 Z2538 121),Z6939,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨(R Z2744 u54 54),Z7224,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z361 71),Z4080,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R (R Z5139 u84 84) u107 107),Z1114,Z1114⟩,⟨Z1924,(R Z6395 u52 52),Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z7490,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4290 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5286,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z6821 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,Z7654,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z782 u48 48),Z4696,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u127 Z1592 127),(R (R Z5488 u48 48) u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2608 u122 122),(R Z6995 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z287,Z3806,Z287,Z287⟩,⟨(R Z966 u84 84),(R (R Z5064 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1816 u107 107),(R (R Z5725 u48 48) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2807 126),Z7284,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u110 110),(R Z6551 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3106,(R Z7528 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z621,Z4346,Z621,Z621⟩,⟨Z1375,(R (R (R Z5320 u48 48) u90 90) u112 112),Z1375,Z1375⟩,⟨Z2213,(R Z6847 u28 28),Z2213,Z2213⟩,⟨Z3412,(R Z7708 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R (R Z4930 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1640,Z5538,Z1640,Z1640⟩,⟨Z2645,Z7077,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z309 7),Z3841,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z5088 u84 84),Z1049,Z1049⟩,⟨Z1852,(R Z5809 u107 107),Z1852,Z1852⟩,⟨(R u127 Z2865 127),Z7332,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4176 u84 84),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1182,(R Z5206 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2012 71),(R Z6740 u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z3242 127),(R Z7586 u52 52),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z654,Z4416,Z654,Z654⟩,⟨Z1427,(R Z5352 u90 90),Z1427,Z1427⟩,⟨Z2319,Z6875,Z2319,Z2319⟩,⟨Z3451,(R (R Z7743 u28 28) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3703,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z877,Z4971,Z877,Z877⟩,⟨(R u1 Z1666 1),(R (R Z5591 u48 48) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2694,Z7154,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z329 71),Z3878,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R Z5113 u84 84),Z1079,Z1079⟩,⟨Z1894,(R (R Z5848 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R Z7409 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4231,Z519,Z519⟩,⟨(R (R Z1234 u84 84) u120 120),Z5241,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2057,Z6786,Z2057,Z2057⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7613,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z700 u110 110),Z4524,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1487,(R Z5393 u90 90),Z1487,Z1487⟩,⟨Z2412,Z6894,Z2412,Z2412⟩,⟨Z3510,Z7787,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R Z7848 u52 52),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R (R Z4654 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1577 u63 63),Z5452,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2547 121),Z6965,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z932,(R (R Z5038 u48 48) u112 112),Z932,Z932⟩,⟨Z1782,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1782,Z1782⟩,⟨Z2755,(R Z7246 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z365 71),Z4099,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1121,(R Z5146 u84 84),Z1121,Z1121⟩,⟨Z1929,(R Z6411 u28 28),Z1929,Z1929⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7497,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4308 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1355,(R (R Z5292 u48 48) u112 112),Z1355,Z1355⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z6831 u98 98),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3372,Z7674,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z787,(R Z4907 u84 84),Z787,Z787⟩,⟨(R u127 Z1598 127),Z5494,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2613,(R Z7000 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z291,Z3824,Z291,Z291⟩,⟨Z971,(R Z5069 u84 84),Z971,Z971⟩,⟨Z1820,(R (R Z5732 u48 48) u112 112),Z1820,Z1820⟩,⟨(R Z2821 u120 120),Z7300,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4154 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5178 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R Z6595 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3119 u122 122),Z7547,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z631,Z4355,Z631,Z631⟩,⟨Z1381,(R Z5329 u90 90),Z1381,Z1381⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6856 u98 98),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3422,Z7715,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z4940 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1646,(R (R Z5559 u48 48) u112 112),Z1646,Z1646⟩,⟨Z2649,(R Z7099 u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,(R Z5094 u84 84),Z1056,Z1056⟩,⟨Z1862,(R (R Z5819 u48 48) u112 112),Z1862,Z1862⟩,⟨(R Z2874 u120 120),Z7336,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z477 76),Z4196,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨(R u71 Z2019 71),Z6745,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3246 127),(R Z7590 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z663,(R (R Z4442 u48 48) u112 112),Z663,Z663⟩,⟨Z1447,(R Z5361 u90 90),Z1447,Z1447⟩,⟨Z2336,(R Z6879 u52 52),Z2336,Z2336⟩,⟨Z3471,(R Z7750 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z881,Z4991,Z881,Z881⟩,⟨(R u65 Z1698 65),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2713 u120 120),Z7174,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3911 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5120 u48 48) u84 84) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1900,Z6029,Z1900,Z1900⟩,⟨(R u121 Z2956 121),Z7422,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4256 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1245 57),Z5250,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2079 u120 120),(R Z6798 u98 98),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,Z7623,Z3321,Z3321⟩⟩,⟨⟨(R Z704 u110 110),Z4531,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1497 u125 125),(R (R (R Z5399 u48 48) u90 90) u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2427 u63 63),Z6898,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3519,(R Z7800 u98 98),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R (R Z4665 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1582,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1582,Z1582⟩,⟨Z2556,Z6976,Z2556,Z2556⟩⟩,⟨⟨Z247,Z3783,Z247,Z247⟩,⟨Z941,Z5045,Z941,Z941⟩,⟨Z1790,(R (R Z5687 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2764,(R Z7265 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),(R Z4122 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1126,(R (R Z5160 u84 84) u107 107),Z1126,Z1126⟩,⟨(R Z1947 u54 54),Z6475,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7514 u98 98),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4319,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1363 u28 28),Z5298,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,Z6836,Z2194,Z2194⟩,⟨Z3378,(R Z7692 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3627,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z798,(R (R (R Z4914 u48 48) u84 84) u112 112),Z798,Z798⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5514 u48 48) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7017,Z2632,Z2632⟩⟩,⟨⟨Z295,Z3828,Z295,Z295⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5075 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1827,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1827,Z1827⟩,⟨(R u56 Z2829 56),Z7308,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R Z5194 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z6681 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7559 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z644,Z4379,Z644,Z644⟩,⟨Z1387,(R Z5334 u90 90),Z1387,Z1387⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6860 u98 98),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3428,Z7724,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z4954,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1653,(R (R Z5566 u48 48) u112 112),Z1653,Z1653⟩,⟨Z2657,(R Z7126 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,(R Z5098 u84 84),Z1067,Z1067⟩,⟨(R Z1867 u98 98),Z5826,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7347,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z493,Z4211,Z493,Z493⟩,⟨(R u56 Z1202 56),(R (R Z5228 u48 48) u112 112),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2024,Z6759,Z2024,Z2024⟩,⟨(R u127 Z3256 127),(R Z7594 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z679,Z4469,Z679,Z679⟩,⟨(R Z1469 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6886,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3495,(R Z7759 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3737,Z164,Z164⟩,⟨Z897,Z4998,Z897,Z897⟩,⟨(R u65 Z1704 65),Z5627,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7200 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3939 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z5127 u84 84),Z1103,Z1103⟩,⟨Z1908,Z6073,Z1908,Z1908⟩,⟨(R u121 Z2963 121),(R Z7442 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4279 u90 90) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1277 121),Z5260,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z6804 u52 52),Z2083,Z2083⟩,⟨Z3327,(R Z7628 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),Z5423,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,Z6918,Z2507,Z2507⟩,⟨Z3527,(R (R Z7810 u52 52) u98 98),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,Z4674,Z761,Z761⟩,⟨(R u127 Z1588 127),(R (R Z5481 u48 48) u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6990 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z270,Z3789,Z270,Z270⟩,⟨Z956,(R Z5059 u84 84),Z956,Z956⟩,⟨Z1797,Z5696,Z1797,Z1797⟩,⟨(R Z2770 u125 125),Z7274,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4128 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R Z5166 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,Z6515,Z1960,Z1960⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7518,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z599,(R Z4335 u107 107),Z599,Z599⟩,⟨Z1369,(R Z5315 u90 90),Z1369,Z1369⟩,⟨Z2204,(R Z6841 u28 28),Z2204,Z2204⟩,⟨Z3385,Z7698,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4924,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1635,Z5528,Z1635,Z1635⟩,⟨Z2640,Z7026,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R (R Z5080 u84 84) u90 90),Z1032,Z1032⟩,⟨Z1836,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1836,Z1836⟩,⟨(R Z2851 u63 63),Z7320,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z446,(R Z4167 u84 84),Z446,Z446⟩,⟨(R u71 Z1171 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3201 126),Z7581,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z650,(R (R Z4395 u48 48) u112 112),Z650,Z650⟩,⟨Z1391,(R Z5344 u90 90),Z1391,Z1391⟩,⟨Z2310,Z6866,Z2310,Z2310⟩,⟨Z3445,(R Z7732 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3690,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,Z4961,Z869,Z869⟩,⟨Z1657,Z5572,Z1657,Z1657⟩,⟨Z2662,(R Z7147 u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z325 71),Z3874,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1074,(R Z5107 u84 84),Z1074,Z1074⟩,⟨Z1871,(R (R Z5838 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z7378,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4224,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1229 u84 84),Z5236,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2042 56),(R Z6771 u98 98),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7604,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z684,(R (R Z4486 u48 48) u112 112),Z684,Z684⟩,⟨Z1475,(R (R Z5388 u90 90) u107 107),Z1475,Z1475⟩,⟨(R u62 Z2358 62),Z6890,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3503,(R (R Z7768 u28 28) u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3749,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z913 u84 84),(R (R (R Z5022 u48 48) u107 107) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1733 u42 42),(R (R Z5633 u48 48) u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2738,(R Z7213 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z341 7),Z4056,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1107,(R Z5132 u84 84),Z1107,Z1107⟩,⟨Z1920,(R Z6227 u52 52),Z1920,Z1920⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7461 u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5279 u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6811,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3339,Z7637,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4624 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),Z5429,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z6922 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7823,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43659 ok43659)
