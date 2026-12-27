import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s26520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 1144024264971305032) (lf 15100813469) (lf 15100813469)) (node (lf 114912455614661) (lf 7305676339897124077576) (lf 114912455614661) (lf 114912455614661)) (lf 2007253)) (node (node (lf 13490004101) (lf 123155772080156) (lf 13490004101) (lf 13490004101)) (node (lf 15771984035) (lf 9371981933915436531796) (lf 15771984035) (lf 15771984035)) (node (lf 6241820741) (lf 101164465848332) (lf 6241820741) (lf 6241820741)) (lf 3326223)) (node (node (lf 14026940557) (lf 1117018059967332392) (lf 14026940557) (lf 14026940557)) (node (lf 12416508055) (lf 1103490769752735756) (lf 12416508055) (lf 12416508055)) (node (lf 53332690001951) (lf 738678306798600224) (lf 53332690001951) (lf 53332690001951)) (lf 3162439)) (node (node (lf 14698127515) (lf 1008922871206674484) (lf 14698127515) (lf 14698127515)) (node (lf 4765294659) (lf 1103490771766001706) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 936856481612562500) (lf 57731273498697) (lf 57731273498697)) (lf 3408255))) (node (node (node (lf 1597573) (lf 1035944471856726100) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 8191237149027105013768) (lf 129207314768067) (lf 129207314768067)) (lf 16712122612)) (node (node (lf 9887652997286160605194) (lf 8412724189696705167388) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390292621) (lf 1053967664244621398) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510272597) (lf 6272613642368306118676) (lf 6510272597) (lf 6510272597)) (lf 3391773)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (node (lf 12752224426) (lf 1103496267847827476) (lf 12752224426) (lf 12752224426)) (node (lf 6510338081) (lf 891813892295540772) (lf 6510338081) (lf 6510338081)) (lf 3424597)) (node (node (lf 88521223397525) (lf 1144039658134208564) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953940559313576148996) (lf 134704133898320) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15772442795) (lf 3489988619))) (node (node (node (lf 1409392645) (lf 1117015861950873696) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 125359358771296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712335) (lf 828743704692031500) (lf 1712335) (lf 1712335)) (lf 14093884496544902398014)) (node (node (lf 647199) (lf 900825483422728232) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 9150612004428334268512) (lf 11879702699) (lf 11879702699)) (node (lf 104576584816600607743361050) (lf 855765300040679444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162411)) (node (node (lf 10256777031044682629126) (lf 1116987273641639980) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1432213954964602910) (lf 1103473178505953306) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15504023779) (lf 101166210678822) (lf 15504023779) (lf 15504023779)) (lf 3506533)) (node (node (lf 2214846487) (lf 8043735284817523802176) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 6493920521460625080328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15772475599) (lf 136348502523944))) (node (node (node (lf 1105927) (lf 900805692213329948) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 1026937269984608340) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101206729) (lf 6051252709085342334988) (lf 15101206729) (lf 15101206729)) (lf 3211529)) (node (node (lf 1695919) (lf 15301640232) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 6241869853) (lf 891795196571336726) (lf 6241869853) (lf 6241869853)) (lf 3424565)) (node (node (lf 12416458889) (lf 109956934729780) (lf 12416458889) (lf 12416458889)) (node (lf 175926223028272) (lf 1103473179177041956) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304034852) (lf 891809490222497840) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408249)) (node (node (lf 12819095703) (lf 125357748158536) (lf 12819095703) (lf 12819095703)) (node (lf 5436416071) (lf 720650714149552136) (lf 5436416071) (lf 5436416071)) (lf 811059) (lf 12886040640)))) (node (node (node (node (lf 548869) (lf 15301959780) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 8634085142770878251080) (lf 15100813457) (lf 15100813457)) (node (lf 114362699792580) (lf 7305703361494888349704) (lf 114362699792580) (lf 114362699792580)) (lf 8121147479)) (node (node (lf 221195) (lf 139648446742556) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1008926169741606998) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 936825695286984716) (lf 117112149942421) (lf 117112149942421)) (lf 3162391)) (node (node (lf 11879587985) (lf 1144050653250650152) (lf 11879587985) (lf 11879587985)) (node (lf 16577454231) (lf 134699570495500) (lf 16577454231) (lf 16577454231)) (node (lf 140202833862875) (lf 792721502327144480) (lf 140202833862875) (lf 140202833862875)) (lf 3293511)) (node (node (lf 14698111123) (lf 123151745466420) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 134703463465030) (lf 13624713411) (lf 13624713411)) (node (lf 57731273269289) (lf 936859780147445834) (lf 57731273269289) (lf 57731273269289)) (lf 85771235426332))) (node (node (node (lf 1204363) (lf 123154631229526) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173196812426) (lf 891787499989942280) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1007723)) (node (node (lf 95118293049477) (lf 9372062967922403770396) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 1117021358502264918) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967255) (lf 720657311219318804) (lf 8120967255) (lf 8120967255)) (lf 3178785)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (node (lf 12752076954) (lf 1103472078725873686) (lf 12752076954) (lf 12752076954)) (node (lf 123710025212113) (lf 7674737337554715590692) (lf 123710025212113) (lf 123710025212113)) (lf 3178841)) (node (node (lf 121506572230797) (lf 109964048269376) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 5903588682303826657288) (lf 125908377215173) (lf 125908377215173)) (lf 7315742765) (lf 116557292929064))) (node (node (node (lf 4630814725) (lf 1144039658134208523) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 126459138850916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 7453151215494289850380) (lf 14966972615) (lf 14966972615)) (lf 140204243140798)) (node (node (lf 1187975) (lf 1116998268757737512) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 9371999954911015813216) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 909808495569223700) (lf 122610245066955) (lf 122610245066955)) (lf 3391789)) (node (node (lf 10671546515) (lf 8634085127377715462188) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 1103489671180615706) (lf 17114341567) (lf 17114341567)) (node (lf 15504007363) (lf 936839988938145830) (lf 15504007363) (lf 15504007363)) (lf 3178857)) (node (node (lf 4228112411) (lf 1008911876090413120) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 8191020976244990836744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17114652847) (lf 94567060389932))) (node (node (node (lf 581639) (lf 105563585773596) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 1144030862041071700) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322158224) (lf 7305631306099873546252) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326217)) (node (node (lf 2214731789) (lf 116554004594728) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 1103490769484300296) (lf 11879686289) (lf 11879686289)) (node (lf 15101305051) (lf 6051252716781923729434) (lf 15101305051) (lf 15101305051)) (lf 3277119)) (node (node (lf 101165137297544) (lf 1035937872303685684) (lf 101165137297544) (lf 101165137297544)) (node (lf 175926222913568) (lf 1103486373316771876) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099004218327990436) (lf 104465953521726) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539321)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 7231862342004387381256) (lf 4899528713) (lf 4899528713)) (lf 2007267) (lf 981894679258415176)))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 9150611991234194735176) (lf 2617548835) (lf 2617548835)) (node (lf 114362699792520) (lf 891813890416492552) (lf 114362699792520) (lf 114362699792520)) (lf 17114800375)) (node (node (lf 1269899) (lf 9150539909450900865052) (lf 1269899) (lf 1269899)) (node (lf 59926672416781) (lf 1117012562409111638) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098995421161226388) (lf 6125012668180596998164) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293463)) (node (node (lf 1204243) (lf 1116987273641361452) (lf 1204243) (lf 1204243)) (node (lf 135252682408086) (lf 1103472078591655956) (lf 135252682408086) (lf 135252682408086)) (node (lf 140202699612319) (lf 6494001601647080685604) (lf 140202699612319) (lf 140202699612319)) (lf 3342667)) (node (node (lf 18143888236557) (lf 136347495612468) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 134702925938750) (lf 14161600707) (lf 14161600707)) (lf 66527500509225) (lf 85771235803164))) (node (node (node (lf 1597587) (lf 128652189450326) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 15704342614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465223) (lf 999873891047030792) (lf 5436465223) (lf 5436465223)) (lf 1711434936395595868)) (node (node (lf 774704907479523466) (lf 1116987273641295912) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 846773498580074636) (lf 8634085152666482901082) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120868937) (lf 7674584206371291693076) (lf 8120868937) (lf 8120868937)) (lf 3195173)) (node (node (lf 14295408787) (lf 139649520484396) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 1103486372377247766) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 828759099599880230) (lf 123709958095056) (lf 123709958095056)) (lf 3490139)) (node (node (lf 6936696433977169445004) (lf 12885606464) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276696404162) (lf 7231754255613330292744) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1925327) (lf 9328836648))) (node (node (node (lf 13221568645) (lf 10469310492) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 128658296356966) (lf 11745419427) (lf 11745419427)) (node (lf 12396644407632502259728) (lf 7305586270103599759372) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3252619)) (node (node (lf 1302667) (lf 1026930672914726952) (lf 1302667) (lf 1302667)) (node (lf 1433767) (lf 9372063010803357253738) (lf 1433767) (lf 1433767)) (node (lf 999920078253867210) (lf 765694407004733462) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178801)) (node (node (lf 10134659209) (lf 9371972904725949218860) (lf 10134659209) (lf 10134659209)) (node (lf 1564831) (lf 1103475377931894816) (lf 1564831) (lf 1564831)) (node (lf 8634112179769926238370) (lf 101166479114282) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 6375858207) (lf 9150566950839874437184) (lf 6375858207) (lf 6375858207)) (node (lf 1035937878814244998) (lf 5903651732698609958920) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1007735) (lf 1138740))) (node (node (node (lf 1630343) (lf 109961632350236) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 9150566961834990714964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 6494001588452941152268) (lf 6107619411) (lf 6107619411)) (lf 3260685)) (node (node (lf 3288473609) (lf 1144030862041055272) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 1103463281961631756) (lf 3557187603) (lf 3557187603)) (node (lf 15101304989) (lf 7305631313796454940698) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 10404098780955983101962) (lf 14630469684) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115557171377) (lf 1103496268921569316) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400238713586335814) (lf 108864000032838) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3391869)) (node (node (lf 10625756967207516225552) (lf 8634031099575349706824) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120437257) (lf 6272640657369000624136) (lf 44535120437257) (lf 44535120437257)) (lf 1859795) (lf 1053952273028038728)))) (node (node (node (node (lf 1106053) (lf 116557292945492) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 9372062992111659581512) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 7305766411889671651336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023655)) (node (node (lf 24740957888517) (lf 1053928081825906716) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532859376786292748) (lf 1053965465221333078) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6376054807) (lf 7453178241490100633620) (lf 6376054807) (lf 6376054807)) (lf 3244315)) (node (node (lf 3422773267) (lf 109962706092076) (lf 3422773267) (lf 3422773267)) (node (lf 2039993) (lf 134702523645972) (lf 2039993) (lf 2039993)) (node (lf 1144036915530023070) (lf 747687705076613156) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260753)) (node (node (lf 10478164982626875818004) (lf 1144034160575987764) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 1103496271203270726) (lf 1613893) (lf 1613893)) (lf 13355992207901063921738) (lf 1053928081825431563))) (node (node (node (lf 872488965) (lf 1008926172627337306) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 125358956118106) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 6051198665889813790732) (lf 6375989319) (lf 6375989319)) (lf 16376365244)) (node (node (lf 647185) (lf 5771788328) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 9150621008329054142554) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 747678908983590932) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 117108525670533) (lf 9371900847131911159852) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956079) (lf 1103503964563554326) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709823778976) (lf 792724800862027814) (lf 123709823778976) (lf 123709823778976)) (lf 3375461)) (node (node (lf 8117414155484147122316) (lf 128655746220096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 5682263782215928414216) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1892527) (lf 125353654517800))) (node (node (node (lf 11074183301) (lf 1144000075715117084) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (node (lf 1513262256791027728) (lf 6272586616372495335436) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3326211)) (node (node (lf 1433735) (lf 14227767336) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 1103464381204840456) (lf 35737416605737) (lf 35737416605737)) (node (lf 999919527894007962) (lf 891813891356016662) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309873)) (node (node (lf 12416376969) (lf 1008911876090232884) (lf 12416376969) (lf 12416376969)) (node (lf 17114325167) (lf 1103490771094913056) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 891813893100847152) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3482023)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 6125039683181291503624) (lf 44535120453701) (lf 44535120453701)) (lf 1007715) (lf 125353654517812))) (node (node (node (lf 79791760605864921497911300) (lf 9150485866255372320796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 9371954912317672259668) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 765688909446594572) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 5436219409) (lf 1026943867054456872) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461588500) (lf 1103472078054785036) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690034775) (lf 101165405372442) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 10671595675) (lf 15704342580) (lf 10671595675) (lf 10671595675)) (node (lf 869299194305118368) (lf 1103490771497566246) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781927) (lf 891817186803892286) (lf 16577781927) (lf 16577781927)) (lf 3506557)) (node (node (lf 15100813471) (lf 1026930672914841672) (lf 15100813471) (lf 15100813471)) (node (lf 7047094345) (lf 7305658325498614562824) (lf 7047094345) (lf 7047094345)) (lf 958549) (lf 704523))))) (node (node (node (node (node (lf 90117) (lf 15033171979) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 8634058121173113978952) (lf 123705863938193) (lf 123705863938193)) (node (lf 110514274869385) (lf 765686710423339016) (lf 110514274869385) (lf 110514274869385)) (lf 2023543)) (node (node (lf 13490069641) (lf 125354795368476) (lf 13490069641) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 9150639019429028773972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241820693) (lf 7305766414088694906892) (lf 6241820693) (lf 6241820693)) (lf 3178773)) (node (node (lf 10805715081) (lf 1144039658134208552) (lf 10805715081) (lf 10805715081)) (node (lf 16577405095) (lf 1103492968776024076) (lf 16577405095) (lf 16577405095)) (node (lf 69825364451415) (lf 6494001599448057430048) (lf 69825364451415) (lf 69825364451415)) (lf 3211591)) (node (node (lf 10671579283) (lf 1117009263874179124) (lf 10671579283) (lf 10671579283)) (node (lf 5033730115) (lf 134701583761450) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498665) (lf 909835983359918150) (lf 57731273498665) (lf 57731273498665)) (lf 3473791))) (node (node (node (lf 1204359) (lf 1053958868151468043) (lf 1204359) (lf 1204359)) (node (lf 1017906985415508131) (lf 126458065109076) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 981897982089117834) (lf 882780300735184904) (lf 981897982089117834) (lf 981897982089117834)) (lf 136905708437688)) (node (node (lf 9887652997285959254020) (lf 9150593952646429409308) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915460059301) (lf 1117018059967332438) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167561) (lf 828750302298767380) (lf 5839167561) (lf 5839167561)) (lf 3440925)) (node (node (lf 14161207443) (lf 11543429164) (lf 14161207443) (lf 14161207443)) (node (lf 12752224410) (lf 1103503964429336596) (lf 12752224410) (lf 12752224410)) (node (lf 53332689952801) (lf 999900283352629284) (lf 53332689952801) (lf 53332689952801)) (lf 3490133)) (node (node (lf 88521223397517) (lf 1117021358502264884) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853827) (lf 134705073422430) (lf 117111478853827) (lf 117111478853827)) (lf 15772246187) (lf 9328558120))) (node (node (node (lf 2483134469) (lf 1144037459110920203) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642884) (lf 128657893703776) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 7010429357724455305228) (lf 13893198023) (lf 13893198023)) (lf 17114783967)) (node (node (lf 647215) (lf 12885426216) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 9371972933313251541088) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350219) (lf 7305793440084505690132) (lf 122610379350219) (lf 122610379350219)) (lf 3195179)) (node (node (lf 1252047976952643590) (lf 8634058105779951190060) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1581247) (lf 1103475377529241626) (lf 1581247) (lf 1581247)) (node (lf 15772459235) (lf 855775195645329446) (lf 15772459235) (lf 15772459235)) (lf 3539301)) (node (node (lf 4228128799) (lf 8265096213702441074752) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 7231790284410349322248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114685647) (lf 139646432772107))) (node (node (node (lf 73735) (lf 10469408796) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 1035944469373567060) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085524113) (lf 6125039685380314759180) (lf 123709085524113) (lf 123709085524113)) (lf 3227913)) (node (node (lf 7600842271574581133446) (lf 15435874344) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 1103475376321282056) (lf 12953460911) (lf 12953460911)) (node (lf 6510321749) (lf 909809595080851478) (lf 6510321749) (lf 6510321749)) (lf 3473717)) (node (node (lf 828750302433935496) (lf 981894675969933364) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926223028256) (lf 1103475378200330276) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 999895881279586352) (lf 125909316706469) (lf 125909316706469)) (lf 3424633)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 6125057697579801018376) (lf 57729796874311) (lf 57729796874311)) (lf 679987) (lf 105562176667712)))) (node (node (node (node (lf 155659) (lf 15435874315) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 9150593976835685220424) (lf 15101075617) (lf 15101075617)) (node (lf 936859236700815496) (lf 8191147077034557440008) (lf 936859236700815496) (lf 936859236700815496)) (lf 8523800679)) (node (node (lf 352267) (lf 954848888681562140) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1026940568519524438) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 7305586274501646270484) (lf 121510330671253) (lf 121510330671253)) (lf 3211543)) (node (node (lf 14027071633) (lf 11543150636) (lf 14027071633) (lf 14027071633)) (node (lf 16577257623) (lf 1103464382010146836) (lf 16577257623) (lf 16577257623)) (node (lf 123710025195679) (lf 101165808025632) (lf 123710025195679) (lf 123710025195679)) (lf 3342663)) (node (node (lf 8043492070650799079562) (lf 125351037157428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 134704134553680) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 999910174930747466) (lf 66527500738633) (lf 66527500738633)) (lf 10469212171))) (node (node (node (lf 1335435) (lf 125353386082390) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 14630469718) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 909801898499457032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1007707)) (node (node (lf 6346382602072256233604) (lf 11543085096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580123812) (lf 1144042956669141078) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8120885321) (lf 6125057704176870785044) (lf 8120885321) (lf 8120885321)) (lf 3211553)) (node (node (lf 46732801187861) (lf 126455380754476) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581245) (lf 1103473178237517846) (lf 1581245) (lf 1581245)) (node (lf 123710025212065) (lf 936838889426518052) (lf 123710025212065) (lf 123710025212065)) (lf 3342681)) (node (node (lf 88521223348365) (lf 7822320312737077985344) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853765) (lf 6124949611188743929864) (lf 117111478853765) (lf 117111478853765)) (lf 7315693613) (lf 116557561364520))) (node (node (node (lf 9463472261) (lf 1144042956669141003) (lf 9463472261) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 128658162139236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695943) (lf 7674512144379207122956) (lf 1695943) (lf 1695943)) (lf 3187075)) (node (node (lf 1302673) (lf 13422362664) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 9372063005305799114848) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 936830093333495828) (lf 122610245066907) (lf 122610245066907)) (lf 3440941)) (node (node (lf 1237139) (lf 9150593961442522431532) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 134700510019610) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 999890383721447462) (lf 15504007331) (lf 15504007331)) (lf 3228009)) (node (node (lf 6375596059) (lf 1116998268757917760) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 666607518621007880) (lf 127007083520195) (lf 127007083520195)) (lf 1144042963649282222) (lf 1026915282369413164))) (node (node (node (lf 1122439) (lf 7822284264148849655836) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 8265123246295321624660) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 7453205258689818394636) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 3288473613) (lf 1008922871206674472) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1103496267042521096) (lf 12953460881) (lf 12953460881)) (node (lf 14832853205) (lf 6125039693076896153626) (lf 14832853205) (lf 14832853205)) (lf 3309887)) (node (node (lf 101165808402568) (lf 1117002666804314164) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115691421857) (lf 1103489671851704356) (lf 106115691421857) (lf 106115691421857)) (node (lf 134155788124324) (lf 107764488405060) (lf 134155788124324) (lf 134155788124324)) (lf 3187075)) (node (node (lf 53330676293661) (lf 954873077937373256) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 7674584199774221926408) (lf 57729259986953) (lf 57729259986953)) (lf 2007251) (lf 1026930675263766600)))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 9371972920119112007752) (lf 2885984291) (lf 2885984291)) (node (lf 114362699776136) (lf 936849886690279432) (lf 114362699776136) (lf 114362699776136)) (lf 16712130791)) (node (node (lf 1400971) (lf 981870486714236956) (lf 1400971) (lf 1400971)) (node (lf 59926403915789) (lf 1144034160575987798) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002017000365523092) (lf 6272586620770541846548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326231)) (node (node (lf 1543675923) (lf 1144008871808237612) (lf 1543675923) (lf 1543675923)) (node (lf 135252279607446) (lf 1103473178103300116) (lf 135252279607446) (lf 135252279607446)) (node (lf 1008928926708908190) (lf 828753601907441700) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178833)) (node (node (lf 15944730714125) (lf 139646433148980) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1103490773510832196) (lf 15235342531) (lf 15235342531)) (lf 13282128667113555558440) (lf 981870490002604060))) (node (node (node (lf 1597603) (lf 136348502523990) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 16643981398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376005711) (lf 5534689831825006821388) (lf 6376005711) (lf 6376005711)) (lf 2007261)) (node (node (lf 774704907278172292) (lf 1144008871808172072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 9150593986731289870426) (lf 1433647) (lf 1433647)) (node (lf 8120967241) (lf 738671709728833556) (lf 8120967241) (lf 8120967241)) (lf 3162407)) (node (node (lf 117108525670547) (lf 954857684774584364) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 1103489670912180246) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095008) (lf 7010555472807673069606) (lf 123709958095008) (lf 123709958095008)) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 119859653066816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 954873085387358340) (lf 7305541231908302716936) (lf 954873085387358340) (lf 954873085387358340)) (lf 1925295) (lf 119856096297000))) (node (node (node (lf 10000375941) (lf 85767678656540) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 136354877866086) (lf 15503515811) (lf 15503515811)) (node (lf 1513254010252492816) (lf 675616916899020812) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3260675)) (node (node (lf 1433739) (lf 1035937872303685672) (lf 1433739) (lf 1433739)) (node (lf 1564847) (lf 134701181263908) (lf 1564847) (lf 1564847)) (node (lf 999920078253867162) (lf 7305703369191469744150) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211569)) (node (node (lf 12416376981) (lf 9150638997438796218412) (lf 12416376981) (lf 12416376981)) (node (lf 2089151) (lf 134702523744288) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 891806191687614506) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 10805829787) (lf 9371954901322555981888) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177416278150) (lf 7305604282303086018568) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974947) (lf 9060401204))) (node (node (node (lf 1122313) (lf 7822320292945868685340) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8412724220483030745172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 828753600296828940) (lf 14698586323) (lf 14698586323)) (lf 3293453)) (node (node (lf 5435957257) (lf 123151745466408) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703204) (lf 1103464381473275916) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832803997) (lf 7453205266386399789082) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 85232590831888008332066826) (lf 15033172020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 1103503965503078436) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007367) (lf 111063023288394) (lf 15504007367) (lf 15504007367)) (lf 3416479)) (node (node (lf 10805829789) (lf 9150539933640156676168) (lf 10805829789) (lf 10805829789)) (node (lf 7047028805) (lf 6494001586253917896712) (lf 7047028805) (lf 7047028805)) (lf 135256306630866) (lf 14227767307)))) (node (node (node (node (lf 1138821) (lf 981901276328181844) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 14227783764) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 855758702970912776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2039929)) (node (node (lf 80999653353768227677749252) (lf 1116978477548617756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 1117015860944044118) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839052823) (lf 693635713455046676) (lf 5839052823) (lf 5839052823)) (lf 3277083)) (node (node (lf 10134659219) (lf 7822320301741961707564) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1103486372243030036) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 765702103586127908) (lf 1843297) (lf 1843297)) (lf 3293521)) (node (node (lf 10478164982626875817996) (lf 1026943867054456884) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55531042021443) (lf 1103503967784779846) (lf 55531042021443) (lf 55531042021443)) (lf 13355992207901063921706) (lf 94560953106443))) (node (node (node (lf 1409359877) (lf 1026940571136852058) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642914) (lf 128657491050586) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 6124985642184786214924) (lf 14027448523) (lf 14027448523)) (lf 2089087)) (node (node (lf 385035) (lf 123151745187880) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 9150639022727563657306) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 7305703368091958116372) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 954848892909928580) (lf 981879282807259180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 134700241584150) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913040483) (lf 855785095410728998) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 8117414157133615890572) (lf 136352327729216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276696404100) (lf 5903624711100845686792) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2089167) (lf 126452897726504))) (node (node (node (lf 13221666949) (lf 94568469331996) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 139654620758136) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573321) (lf 828747003226963980) (lf 123709085573321) (lf 123709085573321)) (lf 3449251)) (node (node (lf 1695879) (lf 704552) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1103466580228128776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810525) (lf 909828289865531414) (lf 1810525) (lf 1810525)) (lf 3326257)) (node (node (lf 10805747849) (lf 1116998268757737524) (lf 10805747849) (lf 10805747849)) (node (lf 17114325151) (lf 1103496268653133856) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 101166881767472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359091)) (node (node (lf 10671579287) (lf 13422477384) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 6493974564656153624584) (lf 4899528773) (lf 4899528773)) (lf 1007699) (lf 136348502523956))) (node (node (node (lf 9740205152082650513412) (lf 116558702215196) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129204227498147) (lf 8634103163766457532500) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 792710507210866700) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 9731940489) (lf 1053965465221333032) (lf 9731940489) (lf 9731940489)) (node (lf 12819308711) (lf 1103473177566429196) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701915) (lf 891797395594592282) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 120407194837147) (lf 16643981364) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194305052832) (lf 1103503965637296166) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15503777959) (lf 7674737355146901635140) (lf 15503777959) (lf 15503777959)) (lf 3539325)) (node (node (lf 123708011454623) (lf 1035937872303800392) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416009) (lf 7674593206973476683784) (lf 5436416009) (lf 5436416009)) (lf 958517) (lf 1138774))))) (node (node (node (node (node (lf 155653) (lf 15033524320) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 8412724213885960978504) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614601) (lf 828759097586614280) (lf 114912455614601) (lf 114912455614601)) (lf 8523817079)) (node (node (lf 900799099506311300) (lf 128653330300956) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 9371999948313946046548) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 891789699013197836) (lf 5704818709) (lf 5704818709)) (lf 3195157)) (node (node (lf 11879456905) (lf 1117019159478976552) (lf 11879456905) (lf 11879456905)) (node (lf 16577405079) (lf 1103496267310956556) (lf 16577405079) (lf 16577405079)) (node (lf 105784551419033653416149022) (lf 747685506053357600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227975)) (node (node (lf 120407194820755) (lf 1144030862041055284) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 134701986414640) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 936857581124190278) (lf 66527500755017) (lf 66527500755017)) (lf 3539327))) (node (node (node (lf 1335431) (lf 119856096297046) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 128657088397396) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 7674737322161552801800) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712106168)) (node (node (lf 86321394720901) (lf 9150611967044938924060) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 1144039658134208598) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120885333) (lf 7305631310497920057364) (lf 8120885333) (lf 8120885333)) (lf 3490077)) (node (node (lf 14161240211) (lf 119858310889516) (lf 14161240211) (lf 14161240211)) (node (lf 104466222497946) (lf 134700107366420) (lf 104466222497946) (lf 104466222497946)) (node (lf 6510321697) (lf 101166076461092) (lf 6510321697) (lf 6510321697)) (lf 3539285)) (node (node (lf 121506840682651) (lf 1144042956669141044) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571876035) (lf 5460866824533992112136) (lf 125907571876035) (lf 125907571876035)) (lf 129207784521898) (lf 327691))) (node (node (node (lf 4630618117) (lf 1035953267949748324) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966972619) (lf 7231790286609372577804) (lf 14966972619) (lf 14966972619)) (lf 140204310257855)) (node (node (lf 81605370723245044590002182) (lf 105558888153128) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 9371981940512506298464) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350171) (lf 7674737328758622568468) (lf 122610379350171) (lf 122610379350171)) (lf 3244331)) (node (node (lf 1252047977422446598) (lf 9150566939844758159404) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12953575599) (lf 134702523695130) (lf 12953575599) (lf 12953575599)) (node (lf 15369789635) (lf 7674737338654227218470) (lf 15369789635) (lf 15369789635)) (lf 3457383)) (node (node (lf 6375612447) (lf 9150539929242110165056) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821732469624815622) (lf 7305577260705321746440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17114685615) (lf 11543085067))) (node (node (node (lf 188423) (lf 85767678754844) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 1053958868151484500) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399313) (lf 6272613637970259607564) (lf 14027399313) (lf 14027399313)) (lf 3260681)) (node (node (lf 1187857) (lf 16643981352) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 134702523547656) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321693) (lf 936831192845123606) (lf 6510321693) (lf 6510321693)) (lf 3506485)) (node (node (lf 87970997764232) (lf 1008916274136809524) (lf 87970997764232) (lf 87970997764232)) (node (lf 1441187619047604256) (lf 134702523777060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 134155788370116) (lf 891817192172601406) (lf 134155788370116) (lf 134155788370116)) (lf 3449251)) (node (node (lf 14966841503) (lf 128656283091016) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 6493992579054663139336) (lf 44535120453641) (lf 44535120453641)) (lf 111830139851395718072385586) (lf 13422878792)))) (node (node (node (node (lf 286731) (lf 15704612970) (lf 286731) (lf 286731)) (node (lf 8265006124671624773776) (lf 9371954905720602493000) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 936859236700815496) (lf 792708308187611144) (lf 936859236700815496) (lf 936859236700815496)) (lf 8523800663)) (node (node (lf 614411) (lf 8265096193911231774748) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1035947767908483158) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364932) (lf 675621314945531924) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227927)) (node (node (lf 14027202705) (lf 94563771777068) (lf 14027202705) (lf 14027202705)) (node (lf 104465954029718) (lf 1103466581033435156) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202833862863) (lf 891800694129475616) (lf 140202833862863) (lf 140202833862863)) (lf 3162443)) (node (node (lf 1286173) (lf 126450683002932) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 134705074077790) (lf 15235326147) (lf 15235326147)) (lf 66527500738601) (lf 10470121500))) (node (node (node (lf 1597579) (lf 125353654517846) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 15033172054) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 8191291192222633558024) (lf 1695823) (lf 1695823)) (lf 1007725)) (node (node (lf 702640716170477700) (lf 981879282806915112) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 846773498580123788) (lf 1144050653250650198) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6510256201) (lf 6493992585651732906004) (lf 6510256201) (lf 6510256201)) (lf 3244321)) (node (node (lf 10182981046450943836164) (lf 128654404042796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548461) (lf 1103475377260806166) (lf 1548461) (lf 1548461)) (node (lf 123710025113761) (lf 999889284209819684) (lf 123710025113761) (lf 123710025113761)) (lf 3359067)) (node (node (lf 103914654638221) (lf 900825484362317888) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571875973) (lf 6493884492663606050824) (lf 125907571875973) (lf 125907571875973)) (lf 1925351) (lf 9060401192))) (node (node (node (lf 10000343173) (lf 1144042957541720170) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794660253702) (lf 136354743648356) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1827023) (lf 8191020978444014092300) (lf 1827023) (lf 1827023)) (lf 3195139)) (node (node (lf 1433745) (lf 954873077803057192) (lf 1433745) (lf 1433745)) (node (lf 1433771) (lf 9150621013826612281444) (lf 1433771) (lf 1433771)) (node (lf 122610245001371) (lf 693636812966674454) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 1302679) (lf 9371954890327439704108) (lf 1302679) (lf 1302679)) (node (lf 17114341567) (lf 1103472079396962336) (lf 17114341567) (lf 17114341567)) (node (lf 15772442819) (lf 792726999885283370) (lf 15772442819) (lf 15772442819)) (lf 3342697)) (node (node (lf 4228112407) (lf 8265123235300205346880) (lf 4228112407) (lf 4228112407)) (node (lf 927851487757353094) (lf 7305586267904576503816) (lf 927851487757353094) (lf 927851487757353094)) (lf 1712305) (lf 1035922481624170540))) (node (node (node (lf 1237127) (lf 8265006121918684200988) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331913224) (lf 8412697198885266473044) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 720652913172807692) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 5435957261) (lf 1026937269984591912) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 1103503963624030216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853149) (lf 6272613645666841002010) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 101165808386184) (lf 14227767348) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115691389105) (lf 1103490771363348516) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 936857586492899398) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 10625612834976808796176) (lf 8265096218100487585864) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436416069) (lf 8191093033839028895752) (lf 5436416069) (lf 5436416069)) (lf 2023651) (lf 1026930675532202056)))) (node (node (node (node (lf 548899) (lf 16644137080) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 9150620998433449492552) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 999900281473581064) (lf 1663051) (lf 1663051)) (lf 2040055)) (node (node (lf 1663115) (lf 1008892084881113116) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 1026943867054456918) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098999269653250196) (lf 828747003763834900) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162395)) (node (node (lf 1812111379) (lf 105564659515436) (lf 1812111379) (lf 1812111379)) (node (lf 135252682260630) (lf 1103475377126588436) (lf 135252682260630) (lf 135252682260630)) (node (lf 9371954918371161129118) (lf 7674593222366639472676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211601)) (node (node (lf 18143888187405) (lf 1026940568519524404) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1103496271069052996) (lf 14161633475) (lf 14161633475)) (lf 1925227) (lf 1026906486276390940))) (node (node (node (lf 7158066364012550996100) (lf 139647037456470) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 17046683734) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 5682263784414951669772) (lf 5302214727) (lf 5302214727)) (lf 2007229)) (node (node (lf 253969) (lf 109955995041832) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 9150612001129799385178) (lf 3288719403) (lf 3288719403)) (node (lf 1549291054145634376) (lf 6494001592850987663380) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3211559)) (node (node (lf 14295474325) (lf 8265096202707324796972) (lf 14295474325) (lf 14295474325)) (node (lf 12684992669) (lf 1103490770423824406) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714698912) (lf 7305703377987562766374) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342687)) (node (node (lf 8117414157133615939732) (lf 123158187999296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026930679425286276) (lf 630578721601978376) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2089191) (lf 123154362794024))) (node (node (node (lf 11074117765) (lf 1008892084880736284) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 139653412798566) (lf 15503581351) (lf 15503581351)) (node (lf 1513262256791076880) (lf 6051225687487578062860) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3285391)) (node (node (lf 1695883) (lf 1117002666804314152) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 1103458883646619656) (lf 1450033) (lf 1450033)) (node (lf 999920078253801626) (lf 8191147084731138834454) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244337)) (node (node (lf 10805764233) (lf 9372062976718496792620) (lf 10805764233) (lf 10805764233)) (node (lf 17114325167) (lf 1103486373048336416) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 999892582744703018) (lf 57731139018789) (lf 57731139018789)) (lf 3457387)) (node (node (lf 10805829783) (lf 9371972915721065496640) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177349128326) (lf 693629116385280008) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931) (lf 9328836660))) (node (node (node (lf 9740061023700435124228) (lf 900805693153017884) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736874783047434250) (lf 8486511196778003169364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916739) (lf 747674510937079820) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 3288604689) (lf 136347495612456) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703188) (lf 1103466580496564236) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008927827197329564) (lf 720660609754202138) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3506497)) (node (node (lf 10404368998033136959498) (lf 15301640244) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288670369) (lf 134701181108260) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007335) (lf 114361558171728) (lf 15504007335) (lf 15504007335)) (lf 3441021)) (node (node (lf 123705863954589) (lf 9371900862525073948744) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899512329) (lf 828753600028393480) (lf 4899512329) (lf 4899512329)) (lf 991349) (lf 14228217940)))) (node (node (node (node (lf 1204357) (lf 1008922873824018516) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 7305793433487435923464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147497)) (node (node (lf 9887580933094851559428) (lf 8412697168098940895260) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11068532859376786243596) (lf 1144037459110920278) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232641372183) (lf 6051252713483388846100) (lf 52232641372183) (lf 52232641372183)) (lf 3293467)) (node (node (lf 10403094675) (lf 900814489246040108) (lf 10403094675) (lf 10403094675)) (node (lf 12684976283) (lf 1103489670777962516) (lf 12684976283) (lf 12684976283)) (node (lf 6510338141) (lf 828759099465662500) (lf 6510338141) (lf 6510338141)) (lf 3342673)) (node (node (lf 10478164980977407000588) (lf 1117015860944044084) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042054213) (lf 134703462809670) (lf 55531042054213) (lf 55531042054213)) (lf 109412288167125515646877738) (lf 94567328481320))) (node (node (node (lf 2483101701) (lf 1035947770391609434) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 136354072559706) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 6272559594774731063308) (lf 14027448519) (lf 14027448519)) (lf 1720444884832141406)) (node (node (lf 647179) (lf 136347495333928) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 9371999951612480929882) (lf 4228243499) (lf 4228243499)) (node (lf 104576584825608357357961290) (lf 792714905257377812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326247)) (node (node (lf 1237015) (lf 1008900880974135340) (lf 1237015) (lf 1237015)) (node (lf 1432179870104141854) (lf 1103469879971020826) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 7181475939) (lf 891813892429758502) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 6051198663690790535176) (lf 1630279) (lf 1630279)) (lf 2089135) (lf 126453166161960))) (node (node (node (lf 13221798021) (lf 8043555121041219354652) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 981901273039814740) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448521) (lf 7305604284502109274124) (lf 14027448521) (lf 14027448521)) (lf 3383707)) (node (node (lf 1433759) (lf 14630469672) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 1103469878763061256) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321755) (lf 101165136936982) (lf 6510321755) (lf 6510321755)) (lf 3375413)) (node (node (lf 12416458901) (lf 13422362676) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 1103503965234642976) (lf 1581121) (lf 1581121)) (node (lf 107598678058756990325784612) (lf 855780693203468336) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3252619)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 7305631303900850290696) (lf 57729259987013) (lf 57729259987013)) (lf 1007667) (lf 139646432870411))) (node (node (node (lf 9740205152083120300038) (lf 10469687324) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15772000427) (lf 9150611997831264501844) (lf 15772000427) (lf 15772000427)) (node (lf 981901281160872082) (lf 891813890684928012) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260687)) (node (node (lf 10805715085) (lf 1117015860944044072) (lf 10805715085) (lf 10805715085)) (node (lf 12819308695) (lf 134702523580428) (lf 12819308695) (lf 12819308695)) (node (lf 53332690001999) (lf 936833391868379162) (lf 53332690001999) (lf 53332690001999)) (lf 3227973)) (node (node (lf 10537361555) (lf 17046683700) (lf 10537361555) (lf 10537361555)) (node (lf 869298094524989600) (lf 134702523826218) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108012517094375590) (lf 8191246189211708604484) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)) (node (node (lf 10805813393) (lf 1053952271081717832) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874249) (lf 8191102041038283653128) (lf 57729796874249) (lf 57729796874249)) (lf 2040053) (lf 14630469643))))) (node (node (node (node (node (lf 286725) (lf 15301640203) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 8486511190180933402696) (lf 12953329809) (lf 12953329809)) (node (lf 114912455598217) (lf 7010555456314998652936) (lf 114912455598217) (lf 114912455598217)) (lf 8121147495)) (node (node (lf 106507) (lf 136349911810076) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 9372062998708729348180) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 909804097522712588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227925)) (node (node (lf 14026940553) (lf 1144042956669141032) (lf 14026940553) (lf 14026940553)) (node (lf 12819161239) (lf 1103503963892465676) (lf 12819161239) (lf 12819161239)) (node (lf 123710025195727) (lf 828755800662294560) (lf 123710025195727) (lf 123710025195727)) (lf 3260743)) (node (node (lf 14698143899) (lf 119852807929908) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 134703329247300) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 999907975907491910) (lf 66527500754985) (lf 66527500754985)) (lf 85770966990876))) (node (node (node (lf 1597575) (lf 123154362794070) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 136353669906516) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173398212746) (lf 8191246156226359771144) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1040507)) (node (node (lf 95118293082253) (lf 9371972895929856196636) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 1053968763756265558) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510272585) (lf 7453205263087864905748) (lf 6510272585) (lf 6510272585)) (lf 3522845)) (node (node (lf 945840594210685075) (lf 123156845821996) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12617859226) (lf 1103469879702585366) (lf 12617859226) (lf 12617859226)) (node (lf 6510223393) (lf 882795693897973796) (lf 6510223393) (lf 6510223393)) (lf 3359063)) (node (node (lf 86322065875085) (lf 1144050653250650164) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 5682227753418909384712) (lf 125908377182403) (lf 125908377182403)) (lf 7315742821) (lf 1138728))) (node (node (node (lf 4630683653) (lf 1053967666459263076) (lf 4630683653) (lf 4630683653)) (node (lf 10846892702916925472774) (lf 139653010145376) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1695947) (lf 7305577262904345001996) (lf 1695947) (lf 1695947)) (lf 17114587327)) (node (node (lf 1187979) (lf 1008911876090232872) (lf 1187979) (lf 1187979)) (node (lf 1450159) (lf 9150639026026098540640) (lf 1450159) (lf 1450159)) (node (lf 121510733373595) (lf 891794097059708948) (lf 121510733373595) (lf 121510733373595)) (lf 3309867)) (node (node (lf 10256777031044682629126) (lf 8412724198492798189612) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575583) (lf 1103486372645683226) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 891803992664358950) (lf 15369789603) (lf 15369789603)) (lf 3539303)) (node (node (lf 2080595991) (lf 9371900858127027437632) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 7674512142180183867400) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 17114652879) (lf 11543863340))) (node (node (node (lf 319495) (lf 1116978477548339228) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 1117009263874195540) (lf 57727649128485) (lf 57727649128485)) (node (lf 15101206673) (lf 828750301761896460) (lf 15101206673) (lf 15101206673)) (lf 3293449)) (node (node (lf 1140957193) (lf 17046683688) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 1103489669972656136) (lf 12953460909) (lf 12953460909)) (node (lf 6241820701) (lf 999881587628425238) (lf 6241820701) (lf 6241820701)) (lf 3522869)) (node (node (lf 101165808402580) (lf 1026930672914726964) (lf 101165808402580) (lf 101165808402580)) (node (lf 1441187619047604256) (lf 101166076616740) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 134155788370084) (lf 999903583229689918) (lf 134155788370084) (lf 134155788370084)) (lf 3473785)) (node (node (lf 8191210140627843104918) (lf 136352864600136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028807) (lf 828752500516749320) (lf 7047028807) (lf 7047028807)) (lf 2023669) (lf 109960223178824)))) (node (node (node (node (lf 548875) (lf 16643981319) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 8486529204579442917448) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 855785093397463048) (lf 110514207752328) (lf 110514207752328)) (lf 7986798679)) (node (node (lf 1155211) (lf 8412670146501176623132) (lf 1155211) (lf 1155211)) (node (lf 59926672416805) (lf 1053962166686400598) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269653364884) (lf 6051225691885624573972) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277079)) (node (node (lf 7674638256168252833928) (lf 1008900880973856812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135252682408102) (lf 1103469879568367636) (lf 135252682408102) (lf 135252682408102)) (node (lf 140202833862815) (lf 909815092638990368) (lf 140202833862815) (lf 140202833862815)) (lf 3195211)) (node (node (lf 18143888236565) (lf 128649974693940) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 16443179112) (lf 13624729795) (lf 13624729795)) (lf 57731139051561) (lf 85770967367708))) (node (node (node (lf 1335443) (lf 126452897726550) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 15301640278) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436465227) (lf 936823496263729160) (lf 5436465227) (lf 5436465227)) (lf 893021)) (node (node (lf 774698310208405636) (lf 1008900880973791272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846771849111306380) (lf 8412724223781565628506) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8120967253) (lf 7231862348601457147924) (lf 8120967253) (lf 8120967253)) (lf 3277089)) (node (node (lf 10537312403) (lf 136350985551916) (lf 10537312403) (lf 10537312403)) (node (lf 1548445) (lf 134702523662358) (lf 1548445) (lf 1548445)) (node (lf 123709890896033) (lf 828755801064947750) (lf 123709890896033) (lf 123709890896033)) (lf 3391835)) (node (node (lf 121506840682637) (lf 116561118134336) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182341) (lf 828739306377019400) (lf 125908377182341) (lf 125908377182341)) (lf 2089195) (lf 5771689995))) (node (node (node (lf 11074084997) (lf 900805692213231644) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 139653278580836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 666609717644263436) (lf 1712209) (lf 1712209)) (lf 3227907)) (node (node (lf 1695889) (lf 109956934729768) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 9371999958209550696550) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 7305658333195195957270) (lf 120410684874907) (lf 120410684874907)) (lf 3522861)) (node (node (lf 10671546515) (lf 9150611975841031946284) (lf 10671546515) (lf 10671546515)) (node (lf 1564847) (lf 1103473178908606496) (lf 1564847) (lf 1564847)) (node (lf 15772442787) (lf 891813892698193962) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 6375596055) (lf 8634058116775067467840) (lf 6375596055) (lf 6375596055)) (node (lf 8486430125394151096454) (lf 675614717875765256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1704112) (lf 425995))) (node (node (node (lf 1368199) (lf 9150449837458353291292) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8634058127770183745620) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 738667311682322444) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 2214731785) (lf 1117009263874179112) (lf 2214731785) (lf 2214731785)) (node (lf 3557187619) (lf 134699302060040) (lf 3557187619) (lf 3557187619)) (node (lf 15101305045) (lf 828750302701420570) (lf 15101305045) (lf 15101305045)) (lf 3375425)) (node (node (lf 1269787) (lf 704564) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1103492970386636836) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 999907981276201030) (lf 57731273252903) (lf 57731273252903)) (lf 3375485)) (node (node (lf 10625756950164884652048) (lf 8412670170690432434248) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874309) (lf 738665112659066888) (lf 57729796874309) (lf 57729796874309)) (lf 2023635) (lf 1035937874786959432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046790270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 9150639012831959007304) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 101164197412872) (lf 58829979639883) (lf 58829979639883)) (lf 2089207)) (node (node (lf 1155085) (lf 1026906483659030556) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 1035951066443415638) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376054855) (lf 7305604288900155785236) (lf 6376054855) (lf 6376054855)) (lf 3195163)) (node (node (lf 1812127763) (lf 9150449846254446313516) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 1103478675661520916) (lf 1581241) (lf 1581241)) (node (lf 1144037465621381278) (lf 8191102056431446442020) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244369)) (node (node (lf 51129505521677) (lf 1117012562409111604) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 134703328591940) (lf 15235375299) (lf 15235375299)) (lf 59930564976683) (lf 1035913685531148316))) (node (node (node (lf 1089541) (lf 139646433148939) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 123159932829786) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 5903624713299868942348) (lf 6375989323) (lf 6375989323)) (lf 1810621)) (node (node (lf 385041) (lf 426024) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 9371972930014716657754) (lf 3288719399) (lf 3288719399)) (node (lf 1549304248956272712) (lf 7305658332095684329492) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 3227943)) (node (node (lf 14295408773) (lf 9150539918246993887276) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1103496267982045206) (lf 1564735) (lf 1564735)) (node (lf 123709957996704) (lf 8191147093527231856678) (lf 123709957996704) (lf 123709957996704)) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 125357211287616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670170696942895236) (lf 5534689829625983565832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892559) (lf 123151745089547))) (node (node (node (lf 13221601413) (lf 1116978477548240924) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 136355146301546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 6125012663782550487052) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3318163)) (node (node (lf 1302663) (lf 1144024264971190312) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 1103463281693196296) (lf 35737416622121) (lf 35737416622121)) (node (lf 990912328639266970) (lf 792716004769005590) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260721)) (node (node (lf 12416458903) (lf 12885426228) (lf 12416458903) (lf 12416458903)) (node (lf 17114325151) (lf 1103489671583268896) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 855785096081817648) (lf 59930162274341) (lf 59930162274341)) (lf 3285391)) (node (node (lf 12819112095) (lf 9372062987713613070400) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 6051252706886319079432) (lf 1646665) (lf 1646665)) (lf 974899) (lf 119856096297012))) (node (node (node (lf 9740205138888510980100) (lf 8412616103305648078876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 9150593983432754987092) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 7305676342096147333132) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 5436088337) (lf 1117012562409111592) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 1103469879031496716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 765696606027989018) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 87421711769747) (lf 15435874356) (lf 87421711769747) (lf 87421711769747)) (node (lf 869299194305118384) (lf 134702523793446) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781959) (lf 122058139566174) (lf 16577781959) (lf 16577781959)) (lf 3473789)) (node (node (lf 12953329823) (lf 1008916274136924232) (lf 12953329823) (lf 12953329823)) (node (lf 57729259970569) (lf 7010510420318724866056) (lf 57729259970569) (lf 57729259970569)) (lf 958565) (lf 1106006)))) (node (node (node (node (lf 1335429) (lf 1026937272601968724) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 123159530176596) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 7674728314962298044424) (lf 129207314800843) (lf 129207314800843)) (lf 1693419988264583272)) (node (node (lf 9887652990688889487364) (lf 9150566931048665137180) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1035953265466703958) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038389123694614) (lf 6125039689778361270292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326235)) (node (node (lf 14161191059) (lf 8265042159511796252716) (lf 14161191059) (lf 14161191059)) (node (lf 12819194011) (lf 1103490770289606676) (lf 12819194011) (lf 12819194011)) (node (lf 6510338129) (lf 792723701350400036) (lf 6510338129) (lf 6510338129)) (lf 3391829)) (node (node (lf 10478164982626875768844) (lf 1117018059967332404) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953868501719538221060) (lf 1103503968455868496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15772442827) (lf 9060122664))) (node (node (node (lf 4630585349) (lf 1053962168901124186) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 139652607492186) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966989007) (lf 6493920523659648335884) (lf 14966989007) (lf 14966989007)) (lf 1720444884832141374)) (node (node (lf 385055) (lf 139646432870440) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 9372063002007264231514) (lf 4228243495) (lf 4228243495)) (node (lf 104576584825608357357961242) (lf 101165002719252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408169)) (node (node (lf 1252017190627065862) (lf 1053936877918928940) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11732696719620923834398) (lf 1103472078994309146) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181492323) (lf 999900283486847014) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 2214846491) (lf 954868679890862144) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 6124985639985762959368) (lf 56630687899719) (lf 56630687899719)) (lf 17114685671) (lf 128652189450280))) (node (node (node (lf 7231862348606289805445) (lf 9150359765465805717532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1008922871206690900) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206735) (lf 7453178237092054122508) (lf 15101206735) (lf 15101206735)) (lf 3178761)) (node (node (lf 1695903) (lf 15033172008) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 1103472077786349576) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869909) (lf 855766399552307222) (lf 6241869909) (lf 6241869909)) (lf 3391797)) (node (node (lf 12416360585) (lf 954873077803057204) (lf 12416360585) (lf 12416360585)) (node (lf 35738356162593) (lf 134700912672800) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076771388835266596) (lf 8191246178216592326704) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375481)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 7674566185375712411656) (lf 40136939708425) (lf 40136939708425)) (lf 811091) (lf 12885426187))) (node (node (node (lf 9731907717) (lf 119857237147676) (lf 9731907717) (lf 9731907717)) (node (lf 15772016811) (lf 9371972926716181774420) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 999900281742016524) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 11879456909) (lf 1035953265466703912) (lf 11879456909) (lf 11879456909)) (node (lf 16577454265) (lf 1103489670241091596) (lf 16577454265) (lf 16577454265)) (node (lf 69825498701911) (lf 6125057710773940551712) (lf 69825498701911) (lf 69825498701911)) (lf 3342661)) (node (node (lf 120407060603027) (lf 116554004594740) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 1103489672254357546) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 891820485338775620) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 12953329821) (lf 1117002666804428872) (lf 12953329821) (lf 12953329821)) (node (lf 7047028745) (lf 747672311913824264) (lf 7047028745) (lf 7047028745)) (lf 2007269) (lf 14630871130))))))
set_option maxRecDepth 524288 in
private def p26520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95a141c0930505123e300848e879f01c41e740b1811e02c22b5c5ff0ad515a62ff8568892b180424a44918c021242246c6010919124e3008492810b01ac0424d8f8122363a0c5c09103150f4603883d087a701c41e946138c2618826ddc38f1b753afe0278db083db07b403a454d8a9a00d272ec29b0dc61b363ac86cc8cc7198c3ae86d51ccd388e12f8e66994f03c471141b386620aaa0d8c1b30c6e06c2635cc6b0322063c6244c6b98d6064c6534e578392019c72b40ad811e03f405643d580e20f52399ce2b0dd71ccc37546bb9cba1aea75ec63706ed1c4637687109d7719ac34ac76b0d293ae6089813e9d6f00c41dc4eb58122077c74f4eb38a4e1142758c11d00693abe1158d989d5b07540714eab842e08fa754c14b024d3a9e06580cf0a3119e633c82749d4b0b342e5467d80d6013c04240c58cfa0312751c15906293a86086843d01c53a7e0868e9d887e038a32ac063018a018c32a4e9b8116051a74cc7010cbd3a5e34b87029c4338840624e058576381274ac10d1d213a4e381870f8eda1c3a748c0930582038a33bc063018a19dc3b5865f00f2001c121470585d2038a33dc0c50cee19ec3b5875d0cbe1c1403b8009078110ae04a842a9d1f01bc16180e29d1b07240448e869cf3018c73c4e8b887e1462744c44d0a313a1e08b81469d0b00e404f4e839c6e1b12328c0f1086a194273fc42f00c60e1473f4e8180c639fe1f283c29cfb03c421c856f0ca139ee062867b1c6e01e273cc00900ed1a0634080c49cef018c0a04e758a4636ba328c26b07d6018c3284e738cee0312121c243049139c628d84569cdf018c12d803d00e939b6173837a9cd703bc12f82b71c1d39a6031803f07ee01da733c35f05b9399629184569c1f018c71587330d76091c00880071c1d38ae03186670d2238aa710ce2104991ba63ab86e89cc71a3434c46c78e661b1a730c2c70b951bf63ae86fc9cbf0864156470b8dda1c2a72ec7330d3938ee10c82389c2b031470a81709b5f031422b8daf0ced07b671d81ec9cb7018c073809b00ee396671b866e9caf045c09f4e5589ba11c427c84be9ca713e45614271811609c2721c5f51c85394616c83689c9f1a343564e4d8e3a1bb433a43cd80e210f41c383cc8ce71b1c39986729c9703fc15482ec8157023c07f82a9015539263b186f29c8f187c722c6310ec21dcc3b84e438c0a187a720c7810e5f1dcc39747638eca1d8a33fc67f018938fe23085388e3f1dcc38f46418c1a13fc320477d8efe1df46fd4e3d8882038a359c0fb0d651b0e10b82388cf3031433c86c28d831dac36046b78eba1ada71dc6ad1c6f1d743314e2380ce097c71b414780ca03147118146884f025421346d38bf60bcc6fc861e815f023c057466d8da619b271cc6c30da71b4c16d4e37807601d271ac76d0cd9380e70182da8cbb19743204e338bea19746fd40ab80aa02aa716c76d0d85388671086b69c3f019c71646b3811e012c0554657809601340dc464b8d661aec32586570cbe1c2470f4e318cf60312328c0c50cee19ec32586510cbe1c1470fce1f00f138be3ae87049c5b085412443c9870a12741e44e2b80ea001409f46d38eda1b4a714c0950876038a713ce230189389632a80c48d1b1d743464e238d1a38863ae867a8cab195433e46d98cae1b6270fc00907851a263b586889c3b01d4700c0c51c02197a34dc7570d351a3e1158a948cab1954347813e9c37023c0564e0b9c161aca70cc1c7027d385e3b586b28d2f1db434b47018ed61c0270ac6970cf31db433c4e1381960bb2708c68f0eae1ae2707c13f00ea38363448e0b8ed6197a342c76d0d0936e604a8db89c13195c35d4e078f021d463b9875084871aec06286570cfd08ee11d801f0485381610a82469c0703143688e018ed619da6ffc071070e0f426fec021006608e26d2c0511b4919763be865d0edf1dbc3184d9388921462311c6051b25087e10f85f2863717f418d86229bf718146f54df98ec21b7e3b986de8cb71d8c32d86f306c137de16a83609beb1c4c2294df38c2a18826f8cdbd006937be10c8055047937b60f583629bd7189c32046e18dc20d8c32d86f28e431d94390472d8efe1cb26f4c10905d918862fe86209bcf081429c47278efe1c9a2a8c5510be537963b286e09bc70bac17180e28aa300bc01885509bc3088416682829bbf0ccc31c4ddd85920a0a2b2c5ff0ac9376e00e80310765376610c83269baf0c8c193809304320b2c1414dd586920c8a6d6c38f1b59374e46c8a270b1a28826e8cdc9185e0f9c6124dcf865a0c9a6e6c0cb019e144a6e5c3310c7137261fc83e11851371e03883cc80030024002800108620f8424d83c1028237163838dc38eae1a3a6e0c0d501b600d26dfc6310e7a1d943ba4dbd843617ca6ddc07108860f326dcc445085536de2e782c71b6b11340714455885e1152312c5fd0c4936ce06e820c9b6301ac08280849b5f1dac3894dad812a110c2114dab8a5e18e26d4c5290c71368604a83891b41369e21e807108020e1c1e74da580d6041c20380849b4701ac21e8405079d368621d84229b3f10f420283cc9b3b18c41b087710ee61bc26cdc6310e5a1dfc3b74d998bea187c2ad8d978ec21cee3b9873a9b2b137425f445b88b6118c0714d938c3e18fc3af8d918efe1df26c7c1250315363623a84770069) (q (ReplayFast.packedGroup 6 0x38a7d7c44b07a53eb66408041197d1df63be875e9b2f365c30f4fab8a7a157a7d4cfa301c602441934f2b9e560f02720ce41097d3e9e08580fd18953e9629684689db3011c76c4fa381260b2c0714fa19b4231227cfc113022e30d27cec6f106c5398e0e381711cc605027cdc05d00693e662a48f978c3217ca1e7c443079d389e0e08e2702893e562cd833704de0c827c9c34306413e4629d855a9f1f13bc31c4f8d89de12327c5c3370c813e262f885649f0f11cc24643cf871e0f3a7c2c6a703393e0e39e87529f0317f41ddc3350c710ec61d8802107753dfe1c483b29efb18847bdc5ed0acd3de639187749eef13ac239848e9e9f169c7a74f758bc215627b9c47309253dc61d484949edf042429881d91b6d16763ad874f0b393db62f885670aca01741c583b29ed709f46e74f69866e0c8a7b3c4ed0302134a7b2c3a90ac93d8e2a3854500693d362728f4c9ec311cc268470585c21c127afc1e90a653d7619686389e8f137c7a34f5b8b7a038a101c20303ea038a7acc135091d3d5e095819c9eab1d3c3ad4f53866e0d8a7a8c27d06413d3e046808b1e913d360448087033707ac0cd4f4b887e119c0714f498a7a16727a3c46f09813d1603387091c5e3824718800d04913d0e04780fd01c53d0600e82389e7f015c70d4f3d80b208fa79dc38507d63a661e18e9900f13ce60ec810b1d393cde032849d079237140a04f35808201940748f330ee61a243354f33832a026a798c5ff047d3cbe01f80f104d60fdc03c433d85720d7c33f86eb06793cb627881ba87bf00fc1ef83c31e573a6403b44cb8996363a355c09b0d5607ba794c1cd027d09ce078825f057608541394673857608543394f2781da011404f4f2580ae02ba72dc2bb042a396a2a6c54f0a993c8e1ea8f218ae615dc2f94f1f84b638121c9c4f30c710e461c983910be5385604582bd1c2919e604582bd0cf13c761f5856f00f63c6e70582489caf395c70882469e330e341d9437386e618e278bc43d079d336e0aa8cda9cb7396c13a436f858a04241b782ec9cdf08447378e0b048d0dc61b886389e2b0fec03b86690e3a115a789c19301393c462a185649e1f0cbc1934f0d89ba1962785c2c705d93ab60368eac9e1314ec2af4f07821236ac2344f05897205d2781c0531c353c0619a82ae868f0d1c0714eff83ca36d277ec5b101c53bee0f7809d0d5738d43554ef9849200541e14ef7861217ca6dac2d31b693bd622483d29de7150c2d24ef18d0e19ba777c3871ddb11246e34eeb8e3a1162774c43d1b8d3b9e29381ee9dcb0e1c6e34ee3870e0eca770c03307693b7e2fe86389c9f148424c81ef1c9e050276ec1410d121a0a76dc49d02813b66242812c9daf0e1c1ea4ed5804a08e2139c289007209ca16ec6d905b93b4e2b683d49da3191c28c4ecf80aa386a766ce3700f1396e72d86c49d970e041e14ec9887a0f52763c04b1c353b1623085ce9c730a2471c4ec38896038a75cc23904361692750c6470a2d3a366df855e9d0b03f40574e39856a38e2741c117037e19ac740c69502e139f608080ae9cef0e1c1db427384e63a0c03a4673813619cc1394e738c6206be37b8362835b06b40d78638871b0e341c585f29cd701d4733ce0d1c3102b602a80ac9c7338e41394e65821611a272dc6b71c0938ce70286b91b863862121c067048538860338e208cbb189c32e4651811a19426e4c2b71cf9192e034864a9b2b10cc732477f8572399a3bdc2bf1d190f2621b83c88ef3189c7194777810e396a311c6270c451dce0e08eb88ee301c4750476d838239da3b5c1c11cd51d962188e808ebb021c742475980b208e23abc3fb1b9101e6031807880eb018c03a407b80c601ea03bc06300ed01f6031807c8b3b18a42ce459b8c52166a2ccc6290b3112f631584bc8abb17dc2ae455f8bee157a0b8c08902e1091e0338246813f021c04f40a3810e028a139c08b04e505ce044817282eb02240ba43c580d20f121e1c0690785026e043809a8837023420d43c180d20f021e3c069078d092e033824a849f019c127424980ce0922126c067049905060328140828701940a1414580ca051209fc065027d10660468418813b021c04e40a1810e028217bc5fb05ed0bd62fd82f485f317ec17c44878bf2121a179c5fb05e509d60458274883b023420e461f8bea187a31ec6270c79130631584c0897f18ac25f47558c56365231fc6270c7d15862fb85608ab317dc2ac455b8bee156a39ec7650e791d2e3b987708d931dcc36446a18ee61a82327c75d0c9d1cde3ae874a8d0f1d74343470d8ed639ca37cc76b0e191bde37c86f68dcf1be437346cf8df21b3a353c6f90d4d1cc639b87308e471cdc39146a58e6e1a923a7c7590ea91d163ac87448e7f1d6439f45e58efe17923a6c77f0e9d1bb6376874c8e6b1bb439a472b8dda1caa38ec6ed0e391bfe37686fe8d5f1d5c357464d8eda193237dc76d0df51ac63b686b08c631dec31847758ef218c23b8c7710c611d6e3bb86308cb31dd431845e58eb6179200bc659002d194e32980168c9f193c00b464d8c9a005a0f6c0ef00c607b2760c1c9057a0cf2702c0671c09386608b80651c3139563158e548c83189c3204de1812637826eec0931bb9367e0388d9e8847025421140b3811e02ca2b3c5ff0acd109604a842488530254214425780de) (ReplayFast.packedGroup 6 0xadc38681470cbe001403a4c0d97761ed4038848b00de01b41f48cd91a7a408c5ffc4990f592eee038806b1afa2eec5e3c3d720412eee2458bc717752f261f383f318392f1e27b904c977701c40358bc68f6b01c403587b517762f1e5e283e717952eee3da83e900e22f1a3e0c0710f820fa45e447c180e201ac5dd8bc48f6b122c27b806b004a303467887c90a622ffc0ae87b50f82125c1f0882717bf14845ef47b587d201c46a28d2904b61eb425387b499e301c46bf8cf109ee0f5c06d80c902ba14cc2344d7f89ee01c4036806b1afe05742998da9179a2f7424c8521104d36a6035849707ce209c2908be09aff01c40358d7d98220f9c60b4c0d80d630346be8ae50c7135f60388cf08f9301c43e483e907f635b2606cc0d091535ee1fa83ff1afd30b61f48c2187ea2e4a606c4f707ae01c40ae853320422f465db8cc50f812ede1f4807100d637423e0c4f700e201b40358bdd185a2f3424c882689171f041f4848a97630854121448b976e2f443e083d700e22ec41fa83fb1af6122c6b64c038576387a5ffc2a70eb12ec63e083ff17a22edc5d8852d00e23434036807119c201bc6a3876b0b9a35825eac25b1cdd2ec61eb80711ade0fd48278d7c8f832f445db83d700e201ac3e087c9176230941f6848b18392ec63e4806b07ae0f841ed848b183d1df63be8e428917122c0ae85388f9301c40358c1107c2304a3e0cbd1176e30841eb807100d6009c00c87c907ce0fcc60e83b50b9a01ac0388ae91b5201bc5fc8bff04c21f04012832d0eb11f062b38f7d0f8215042c287ba8f930f5c294807100d61f245ea8e871f7e2ecc1ed8bb097ab01ac1db8fbf17691f26038806b20a630a41eb83b71b521734035852d17c203a40368bcf093630341968bd518060a243e44bd581b20094141831d0b462f52829c07100d6414661483db18453efe06480191f7e18e2743c07100d62ba41ed8ae697ff01c4035905097ab01bc036806b07ce2f3c5ff8be118562f5424d82b70382023421a8e86a0a330341f38c08876f009c00c86010bfe0eda610c3d700e201ac60a8c2707b63084827d04d0917009c00c848b076541360ae8532a073175c17a4bd197a237cc42084ab104d3516038806f20723512694c3fb1a5133161fd83ff1b092f2666283fd198d2ede5db806b00e22f145e3c3ff198d2ede1f48bb697770f845e34bb780d62f240368bb717a241345dd83e109362f1c2968826a09b01ac036904b83d20592824c7071c5e370c718800b0281411e29e85a70ab541162a08566a06340c45ff5043857e383a778c6df05f133c61ff83e91ae131a60ca8ef098bb3174678819318d131760ca818f18b94106344813ea07f17fc31c503d8c0a18f25e8cdf30966129c4194bb9870a10625d4c6df05e52e9e5d38bbb174a06445dc4ba7974e2ea40c98bd0974f06540c78ba69de30274778812c9d3300540038e98a05f0cbc81745618b5615821bec33105ce0df281dc4dd0cb90c6e30a831a87bf0e041ef503980e201bc03583e107f62fe281bcfeb05e518463088620a06b093c7088140a0670d8437b8784a0630964606502f89da06040da4be584c22f925edcbd904c22f6a681c26304d6340a816c29f05d940ae195837aa053144c3244d1589da18e25f5cd1504c62faa68ec25f04b63472813c25b185d40962a0857ca04701c40358c1104be3562810c0db019211a280fc4c7084533b631a8cec9cf3199438383e51cf20f02325c64b049140762f88222a0370a0c80ac32d06453aee07681cb032612ec04e8ebb202940661c083db07813b3676687169a13342412f8d04a02f0e242115015822a064c0b95013897605d2808c3970be5403e15d824ea01b07340a0500b81f602122cfc4470b3e0e5c2125009882a1352803c75b0e9e16627c9c32b1f254016036806b04160592801c06f04ae00ac07150018ec21cec2ac4fff865618e2764c40f1d92104a7fec53d0ab13fee1a686489ff3175c30f4ff78a8215927bfc5670aca01747bf4ff5874a0eb401a4eb7803a3ada78dc5ab04520b6414e40b380ae02ca6a8cf1b00f1328e6a88c810512356a2b0c2290ac132566518c9503223102632c4e918c93fce27087fe9fe3023c00d809300563fbe11f82ae9fdb023c04982ac9fd71cfc3714fe98662023c04982e705593f9e09a81b89f0b0ccc04780911fcd211609481b88f7b32740c88c388f7321143dc857f0f7921162c3858d108932867c2863098cb0254048850909a931660498c5918ca06440c98ca098cb31640478093187a063c6324fe789e208140db480d812a024c2d485ab10193f9604a809109d63f827f1c6e70e493f8623984d69fbf006c015823899db3cc41574c938eb61cfc2ac4c59811e024c0488c5919da06546494fdd8e9e166a79dc4351e753f6e1578fd9803600ac11f4f559eaa166a406c80d1de620227e8c6e71fa1396627d84be8ebb00e403b8e590eb93f5e40284af0fe93f560ff83789fa7023c04884f1040206da7e8c7690c3d0b26164821d04ad3f3e1fb82690aaa23427e6ce691f97383409f4fc985863f027e3c5fb0dbe1d2c14982f89f8b08842f94fc38be608841934fc1842e095a7dfce7d066a386a7dec10906ea0bb27ddc08d086e1c327dcc2bf03a238c2616c5210a4e30b27dbc60b0c7d3ed60848fb383ae038a7d8c10903b2))) (q (q (ReplayFast.packedGroup 6 0x27f23edd07d04de025420a907f09d22a642998531021610ec23087db1db941fe2fd826f0b3a417682e8ac095332a6480a507d882a09bc83e89789f4b0e3c221842495330c7c7d2459d895e129454c859d152941f64ff8974a0f710240288410a0f313b40c08fa4835f37ec0d78784a0ef062c1935075894a2252839c35106413fbe2ff8f5c803300640128feea0e318a429e85a720df36fc2ad50078c5214f42d3900691ff16442c288fea0db12a4547506b8c023d72834c60d0a061972833c1311d5141962ea8dea9d630254246848f07123ac2831c4ff151541861c4848c8fe317d42fb899e8fd712cc2558a988fb71f6c3f8859d00c21faa3f8c0610fe11f6e2fa85fb0fb5417e2548a609e93169c7a4505d89422a8a82dc1f301c541661cb905787121592110c2210432159a82ac4a5096227f2829c4af209f129454c504d862240e60ed812103153ca63138f28a0471d2c32c87611bca40e430f502183d6067a809c12b05f13de67bc8486a01f13ec27f8a5c93d712a425989eaa0173bc43b04f079e0e121a802c9f3094e299a800c4fb0ef93f8e1ab8fba9d5f16347574fbf804208fa7ddc6490bce18e27dcc3bf0ae13ed610c85689f5718244c94fa589a617ac7ae49a58dce0bd24c7c9a50c82263a79bc5f50bf2260a799c1d301c53ca63a587611c85389e0328e269e3b18146cc4f079fc60be24ffc5f70b3912b625684af094227fa77dc1d304193b7613b818701c53b5628f852716b9167631485a70b393b1e2f182f48b3b14f42ce4ca18bf204ac6504ebb895e12844c84e998c4e18a44d246ab81d21aaa727c1c51c9d39e61318f1c9c2b072470a4679839219e25e9c0f317a51f8e2bf87e28f0f03a43c34d0981e639e2681cd031a113a1e0338fb89cdf073c79b4e57857a0d0265dc2bf1cad2f7e0848cba97bb023c5ee4735822a2f7a021c0430e6935ee1f48d7a9cc7072c8094e1f81da02726fcc2c51f69378608b8e629bbb01047994271857a09c26cac0f71b291dfe07a877e879301a41e4477780721dda311c5f50c4533162758cc4905f077c417475783be1d5a096c0410259375e2d38faa8ee701943b94dd5865637526e8c04b2015132e0ef84ca9b6b16846f04da983020c9a6d0c44d1aff0b340714d7d845a0a6a6a2c12905f134a63b1861e998b06045e346bf8e761afa661c02f003a08fa33dc67b0006003c7954cbb86ea083265bce990495329e2a18566991703c432546c3809e1b0a634c3810789192e74c864a984f11340f286470a29309610a900e9843016409d4c1d89be139c43f4c1989de123a606c10d021214da600cc011ba1259e193829f1bad21de4b389ef025621da600c3e919892ffe1ce88ca97bb01ac07d8db497a70fec7594bcf81f63b1a11ec21904792f1e23984d2977717cc1c68bb78a9600d241ac21d1bb90e8602483ef0aaa0e82417c445099a14521ddc4f10775209e13e82aa903b0b0c12b47e38c0e14ec800861e835b06b440e84a9103106b625784a5104d01860d6806107d201b403583e7179d1ea612f82b71c391e7e32f80748f0f01045dd466d8cda1cd23abc4cd03151a0e0e080f5028d122e11c8568876f1ea43c3812b0f3d06b60308bb7091601841f3849b025201bc036868303d22f1c297900504021f8c3c781ad106612c440c848f0bde0edc1b1833706290ede37987630c3e390c30388350b6a20ba0d6c49b02521f4c0958819091e17bc31040db8bde0c5206cc1cf1db501863ab80d9091601c40d6806107fe3582030c3b70eae122c06c8bd301e204a41eb80db019201c40378061198a2ffc1ff8d471b060adc653865f1f4a2f746c34bff804e00645ff8da097bb073c7dd4bd380e201b41ff8ce0876f03640388d7a835b0edc038812907ae036c0648027003233146bd84691e0e0ecc1da852f091e17c42b382a703592f0e0e69042876f0f5c03883b718412ece71a809a908301c400c80251e622db23abc48b0d0704a45e141ad80323b5206cc07100d6122c608875701b104b60ca80e901390366035807107ae009c00c80d908fe12141d98c1c81b301ac0388129108203645d980c90032386c035807100da03645d9812902ca01ac0388ae903590366035807100da2f3408980d917a6071c76e8bde81b30104035807100da2f3408980d901ae008c0c5818d025a1a0c34386890cde3ca40a08c19016a070418f809b17ba300414282891f7a3022420cf7710311d5e035807110821d5c6124bff9eee0eca5efc041032604b25e8c0471d752eee0ca8efa90832104245812917752f1602080e918d12eee5dd8bc380d601b40b24bbb80d601c40368bcd0a5a12646134841894e12ac6f988408e6b0a3404f45058a0a1cd434947c98346386a3e0c32f03151ed637382f889171ed41eb80270032122c27884ef0766008c00c813b00e201ac3e08bc507ea330a3e0c3e907b62f0a245cbc7091613dc03887c90f822eec0ae8bd09777057429b47b589161ed43e487c117762ffc27b806b07c2125c298882702ba2f7a5ffc07100d613dc0368c25179a147c24c8531104d2eee1f4807119891ed65dd83e9091630345e384f700e201bc3da904d196d1ed62458c0d178e13dc038806d0f6a413464547b589161ed46068bc709ee01c45ff904d19752ffe5dd825f17fe122a678c61f1bf20bd266cc0f104be) (ReplayFast.packedGroup 6 0x44a62799127865e40fa892c4a9145544262799108a06740cc31f50cd86864332891c503207944862be911f8896371a88ec1e506452af66de823885330cbc36586f306c20da419b81e9064206ec137809705312116313862b15790bde2fd86590eb6379436682f70536025c422511b86a60c8a88cc3530641445e3788368a20707ac881819e872f0e5c2b251159f260d0c4965113851a0be2888c4e51109443e721910d9b321d842f08ba8a06f175c81b510b89ba28ea884c1350929441e6a28f76a20b12a451851038bf61a8c3538de50c62177417a49fd895212cc4fe50b18b561f8a830d061216112f623884bca0c713ec831510189ba28e2830c01908e613ac8309086a1ff08b411588aea1fb28f426e8a448a9718642a585f2a1f708b411588b0a1f3140c27d8a9aa1ef20d419050f5864e0c8c1658282a1e70cb483b50ef8c0a43ba878c22d115943be3048a92a1bb178c86e50ed998641da86ecde50e7a0bdc86e855ea1d713ac7ff50e989d618047ff50e78c0a29563038a54a1cb247c255893ca1c712ac54a50e1844e23e286fd08b1bad43761cc81290925436e44384e51489436652084e51105435e0948f76977718645dd50d592e6139443150d389d611cc02e8059092537ee6fd8f6982de3da2868c2d91b3943268648a1ca19f169c51047538bfa1d4a7dacfb50505433618b830e8cb7196c30f4d978b4e365c7fe50cb88e2299a864c4dd143d431e2d5874aa18b11bc2368a90a13b12bc84e41a983520aba861c4df147136fe6df8ffc9f6b151c7da50c1895e2b2285bc6e7216d42fe26f8970a17b16a43ba50bb8c1618f285cc503152942de2eb82f2a16b137c2718a36a167129454e4019803242c62238426a15f118429b47418256139c3a08dd6a15708ac45950a989fe18f27a9c1e91ea53ee629f8fb8a1330cdc6fb505fa0be29ca845cfeb05f141f6254897e9ebf0b1c2e74e619cc2173a6e0c4a5096227da496c835061d1f9e0b783288b330be417a85e30bae121c2aa861e80333b1c00c44838c0e41f200cc019215224b400c87e7090628a44b68921144a166451385fd088e10941ca83970ea718542f94599944208b429e862f0c3618146e98d98890737042738863215237042738885082a139c441853d0c5e120c3a98598925b24b45128019215224b420a896d0bf63d7a496c7e71b8224b44428019215200643f38dc1125a218c6e090990bf218a484586590e7a18c43738883045a42b42428dd6a133216c6e0c32f1b5124b600c90a9003237044968978a0230e54808492d825617e44969085149629641168627200f1ed43184dc1803242a46e087e70032401a848c4610a61401e8489007025617e43148fbb0eb61d3c31886e7082a429c8568a4d0c262922803c5f9082a401c4945091a12218dc84c50919f76424431485f90c621b9c09590ab05f212c4116853108c22782856c22d05f142ae09584af05f208b45205091926218a42fc8fbb0e961d843ba87230c621b9c09589291c860be417a855521213eee2d38fba9b8300646e090a9a10e0d56019802106a9429e29f8598a14b04341764dc1882a17e46e044839bca139c42d822d09060be2851c4af1141428619583430645421652585ab12593f8e10585329f7716a449447e78032111c212803309170b341414355872e0e2424540198032136c1969079210a3eec7f18f5d06aa17ac269831f0fce427e84f887b09ca287a84fc4e309ce2202842d079065a006426d8edf082a427c5128a2710f60cb426d8edf0c5e139450f8a29210a17fc510853d21421d843a88598a143374c721509f865a136c76f84e70b3b221c252887c80330cb42ce80191dbe42662638326a12f159411f50938952222a827c1eb1ce5006600c8a25003225b451385fb082a328484285ff1ebf401c5104ca1943e12a450d47418e821d0c373872321220bda3f3c09509d216ec212802701c61c1423382ad1e8614d200cc59d212600643f34ac7887614c23f3d079065a426456384e9064e061c19087e714ad2b1e8278ac68033424c19690790b3a425c00c88690c520cb444084e9210a17fc190908b066e17e431886f71ebe0d8a00cc629065a41e42ce85f92132025484f84e9210a0c9c2ff816f030e0c84851812b0fce42343188ca10d4e025c0cc82ad003207a485047e7894a12c4298843b08c2119c3f38fa8a14725ec25284b10a6211844b050a18a6a10ec382509fa126291484ec4a51459426e2528988a133033407082e1084a0ab40108e1aa12f0b9c15582ad00aa386c08085cea12b12bc4435093895e0d962508a3283371a9c37b81eb065a373c190816f066e066c1b2809705aa0ab2848c5e3090d423e2d38a40a11b169c526508b8b4e220a6e0d00712e916762ce85ff1b823d74263835320293b7625789729b83167413c8dc11dba0a7c844c59f0acd37066e08031210f111c2124dc18a82159c2b2823707123704212508589d23d72841c47b0312134a7c8c22b1f21420618b8376a0ff10ec212507d8afe187a76ec5cf08763a922edc6e50dce1c8c31885db090d3b1e1a98a998c2e19224ffcec7090d1f6e2578a408b3b09bc20a859d144227fc512459d84de0cb420a859d1dbe13a43ed89ff1462128452147db94821284517459da0fa17ec13784150fb627fc52b859d094a12c4274853108c2)) (q (ReplayFast.packedGroup 6 0x415c211434789e218e21a2c345068d246e48d84b1094a247248dc9330956246a4ccd05513e212ac5324997935612ac4df498f88de137c45749878b1a22d24a9c22d221d102e0ad840a9293117c2338fa8928b1184208494389be289249fc4df147524b63138629150923ee1fe8ade915f455c3b74179865e0d5c0bc83228ef30e744f346f988de432a00cc0190df21de44f68019115b12a4517477993da00646f98a4c853313cc7ac401980320a64521455fa06e156a14cc8ad0abe181414c85a70a7a3abc00c88de8abf22b414c80190b4e14f42af893d0c123abc457455f8032291c14c85a70abe1de247bc549176d22b600c8df314891de614c80190ef2252411685ab22d6459c5648605221e163447d4779a2ce14f42d3916b053200643bc86051d5e23ac25288f28ef342cc53c45d58a06190214cc97300330cbc14c801909ba1754254877911ee13ec49f86050c5617dc2d588ac91ef1de414c84a90baa45bc49f85ab0abe2aaa3bcc2990baa006426e832f0ef213ec47b890d8952248a47bc6050b4e18ac2fb88ad845a197432c8775066e3794398832305e605bc2f184be8ef30a6425485d500321374315916f09e6248c2d385f7045a19646f2873d05f2375c322c1290c890bde2d582f68d9711bc320c7610ebe1cbc6c88dfb097d175614c8525895225ba00cc0190a4a166e30084f31ffd149600c82990a3a13b48b38dbf0bd63ffa00cc01911ee449414c40198532166c00c851d895212bc52e401985320cbc0c08323066e00640d7c4a9095e24ca00cc01909c612a4292851d035e26fa00cc5ab09da060430285f70cba13dc00c459b8b360a648b788f71cba17544a1893b0a7a182475788ac8bab45bc47b8e5d0b360a642af84a91525157e11684f3065e446409a892d04de06ec04b84951afa29dc1cc86cb0bc2157a2cdcdf30b3617546f9898705321904254890c8c830cbc0c0832704de0c8c19b84ed0b56452c31d86270bee1d2c3ad87790f021d3c27b898f20123d222ead16f11ee288c4cc459b91ee261a17bc5f7045a196439e8de505f20bcc09485e122be124a14cc29909ba18ac25c916b09e637cc4a985f7065e166c32c876f0e5a190427d85d504de0bdc0b791390eaa08b423585df21b90bde2fb862b0e961e041978323066e41a46f589410bae0bda320cdf305320cbc2cd84dd0c5645ac4a9864102de37cc26e862b0972254c2fb876f0e5a39545118aac8c8b0e6424a464189e617dc197911b064e255413786310d9e35f404b8fe68b37137431589530bee268c4888991217a1cc472a864102de446c4d34299853245ac6f9895311ee2aec548853d0c8a13fc7c9826f106a433430c8ab90b3642ea322cdf322d623dc8a18abe853337cc8b586450302265c4a2822d026a0a62322c9d122d637cc4a985f7065e0c8c3228337152213fc30690fd0cb927466f989d10302288c55f49d1a2d637cc197911b0c8a2afa47bc1810c8b0cbc191860108e633146df86451f85157e39e855e853337cc55d894513a2254c27988f705b20a6439e9160a2df45ac8b3916d895e28a28b5cdf306cb29146f9836522d1381e36486f092a716ac2d389528b37381c2cd51699be6289a37cc9ed148119ae37c866aa2cf0cbc88d81811445459619791638302446a720c60d08e2140c7208deaa2c345846eb50ab845a42aa878c22b21e142ae85589128c8313743b7872d0e961e043208f691ca945861cc91088bab13ec26e8321064e0cdc0b7865d0baa1d528afc3990abd0bde11682f694ef08b453b513b8a7a166a7e1cfc321e9006600c84d49b7f13b40c0832f1ece135c88e913a8d7f18a46df426d8d7e09b27eec75b0a7a3f72808c447202210aa761c0711d853f8627981811fc142161ce895c9f773eec842515d87220f52838c5f720e1456e02e8238a17b18a485e51599b2218fa8abc72d097d455631586291475454e742915180ae06e28a7cff50ac9453617d832093db37cc4f6514b89c625b28a0c0cf0a2d27b68a089eca2931d2c3c0863c95a3189c3148ad0a28313b4893509b888a10924f6c9ed12f627b4894909b095e25b284dd1291513426c4c049ed93da2a247fcc36514892a268948a2693db27b454484af1ff1432610c91329ff344a454484a914b92a268948a6b094a2a224f6cff9213a27b2511c32f228127b686491290bf642d44f68a292252451c31585fb216a1dd4398832f223605bc72a8a1a93db18ac8a3876f1b220cbc30284fb0cba42ec19b8a231fee0eb44f69044a19344a450f50b5a16a43228a3ca250b522482742c1b51d0a06e28a2c01f00660eca8a1cf93106a185c8665141a23605e48a04ab18c5618a455851419d8e44fe2dd8512a00b17fc2a08f96908b18a44224ff9a25212b272eca3b0b52249272cc46f1cb1370652185a9124d1f967fc82f280c301843f24a779cba0bca505c62b0c5229ba4f6ce3b064127ae16c8360895b27b425689eb200927b64f68dc1141527b652f8a77095627b2505ca0b09462a6a89ec4a912c1261e4cb84a9130d44ee2228516a1ef02440498324925b0d4c30b90f70642055c4965139928a39544a051378122023c0dc51358a8e088a899c2c1050543de1a9861721ee0c52898c389084944be2ff85470be544b652c85a912613ede25484b314013e5629f8f951f6d44ae52b85a9125d) (ReplayFast.packedGroup 6 0x1bec39584b50a4e2e846d28405172e46345ce51e98bfe013c11f8219047618d46e88ebf0559478e380872894e717fc30088d923c608ac53049818bfe180453988eb045626028f3c181214144762d5911c9dab08142994b9f9daa2d6c2908527173d2a562ff85fd152a22928f0c5fd23c125ae2fe860113e625ac09588788d7f169c35f51e38c0225b28f0c9910bfa1804533812b1135428e23391dc9cef17fc3008e76952b17fc30090a3111d22e622e844b08211ec63198f6e83eb18cc2fe91e3152a1eb445c88f50f6204ac25884af10a6233c0fa88f2952b20ac2fe8a3283eb478423081f4905718cc2ff84b1095e163454a89f9105a20ac7b7c4611d8a3dbc71f51e38bfa18048f18a66916b22d4095884ea3cb11942e751e38bfe1804530858d11d1478631991df88c647761048538a31b011c8c648958c6617ac06a8819a2e6144a3e9c601112a26240958a5e8f1f180440c878f02561f4a5cdc49b09322e6a8edc1d31ba9476605382b0a2eb180419a8392a23b08b42af4ee1803e3b82818c22b0abd34e622691749a33077c88e4bef9a3240c45f74d199a32097c12d8d1e9a3334641328d3899cf071c0e58ce69e7b085c79e506788e6062483349538c0a16ac4a951d78c0213ac31c51cf89f640f28d0c4e909e2062a8b5c4f32341012e025916a99df016c2464c5ba39e33bc62d51d589e6124a8e9c093059a45da8e8c6350c6606d28e7c19518b5315e0ca818f18ad473615f824ca39717bc18751c98ade3d1267bc08b011233da8e3c49b1e5532962fc84e70e95327e64f8b3d032a2bd264fc193031e2bda648cc91188d319e6338c3a992f00840424c91994a064464b4c679922064464f4c5b98ce063c62d4cef832633ba67ac195032633d28e2c901117a08b4458499f844e08a44cf51c384be31d28dbc03d236d4706135807ca37f00f403b51bd888a405a8ddc4b9031546e61958378a36f099403a51b584c615bc32551b388020f328d8c03900ed44c621d9130882b105426851af89de14e2120c05d006a0e9c1204e5b9876396c61e51ad9b4a14e237fc6ff0ce9425e02790969dcf03dc773510d88860e3c1ea4f459e8a0f0c007801504853ace1f08eb2958f141c56384d08abf44342e9855ea21b443430f51ab924637cc49788ab0b0e16342c8892b125224647fb83a9094a24828d4c42f08a5090602e8240a34f01748908253047142462779090a34b118420951a38c0e18f28d0cd8d09191e0e3a28782a33f10842684e6d866239b28cec05d1e6d3f762fb8fdca33701b419181210069322e15b8c8aa33309fc13b80189cf7018c73d5197807604540c780ef22af05cc8ab8076a32b073c24c8e5ca32710e480c4e9d820e01ac0f28e9ca32310d41c283c0a31f071c0a0436b86d618e28c6c38107b612141cf518b89d62f1a408c0f100f11fde3fb8df3102106b614c81aca31317bc26986370645461e0c09185865e0c8a400c5a308491fde40084a90fed460e30c8314a3030cb47a8517f87523fda8bec2cd1f8a406a8bdc57b1989395e0e48e56a277169c89d4ffd8b4e3ff25eec1e517b9209e1968826808703ac0214ddd81d237720bfc4ed02fd3e1e2758f868fe317ec3f84e2580ca389219ec1c30679412603290489e57070472e4d0987e200fc03b476d9a120f946e1876d0026001479551178b5a1092889d0b300313f1e88982918c5a0a447e39116a2271d2c32c86f11bca444c1b450c78bee431a16fc2e505be038a8bcc05b076545de0858e3c9eb716ec7ad5175858e3ec20fac5310a7207d46db51738122025426b517185fe17ca8b7c5ef024d3c3e04880931e1d45ae07d80aea2cf15141d38564a2c32ab450c84a3150d2aee55d856aa2af1a5c33051438af217ca796c333040a3cb289cc46f090d44a630c857ca24f18646c685f2a24b151c11a8566935b44a44d6510f8ade234a4d6c9ad224d43f62a38566a1bb00d40be8322a19b05f40978ea8935b13c42564997932e129425889aca17f42fc4b650cb826a3dda85ec5ff21670cbc1a3505b8b5226e282bc09101260c9a82aca2709c6291255ccab9148d3cde04a8f36a06f138c4d749f1818e034c176417f82fe27c2807c51709a93ea60708fa89abb150c2b38f491ab9384e06e8e12a0132a4c785435586aa3f9e71d8fc38a863d227d4c0cf05d9387e0228e1e9e8300bc7a04f599c763d2602e85649e6f0e2401a4eaf871239f622384229cbb044c0a043558a8616942d8835508452ace17382b0952343e454884ff15651b8637082f29cab17ec79b4dfb859e095a6ebc2d30b95347684d84d682f705ec2694a5594aa2f9c68e8d129b7f0c4c09185f29b530f8c1fe8c109abb150c2d28e3b0acd350e02b8e7c9a6f052c0b24a93819a033c2e54a559526295266cc43f08d12ede5db85ce9837357460d825f1a85302e6058d3704d62ff2605c26104c6302a662c2d104ad2ede22084689593019c66c4a5da01e297255dc3b30a8a159a55cc4e314512a4e132825917e92a1660b8d5b04be35020bbc177025e07cc0d84a7789e6363401a8133091d29ae0a6816494bb297c2818a6a94ab34c468e8c048cf701a433d4a23823e17ca0fec1fd20b527464e88d3104c6301233cc2150cf127c623d84d293db187c7218a5493a309841358bf493570cd413e8da91347150c13e85a5088e)))) (q (q (q (ReplayFast.packedGroup 6 0x11620f7c44f05d222d40f74a858292049a0f7cad715ba03dc22786330a6a2bb46ca85230e2e1c6434686af038a07bc2ff8cc30bfa052c3b98b29130204ac0d689d1894a267245ac023005217ac6db81e303be049a426ce3700ed211e7268452907b22d446643cd907a0f344238b9707ce2e4a423c3d7103d20c61648fc9055d0f361e6883d10420f5c2ff860107622e521e6c831107a0f5c42383cd15cd211e1ff883d07ae17fc300883f87622e5a41ec3f507e62bbc41883db173920e6019802119d920c641083d705d20214010805110623ba45ca483187ae2084174808500420fcc7748ba090430fb4410482580ae39da410c3d70bfe18041d883f9172d207e2ff86010761206e0a390490feb004c1e047e98fd234946a0825b182d1fa63f4826304ba2f9a3f4cd1304d22fd23eccdcf03ba0c823ebc1f90a6d1f460fc85328f9b1f343e88bad04c22eaa3e8c26304d631c23e6cc7b23862ed23dfc9d115091ee66818bdb17c11ece3d387ab99fe098c5eb47a784d209745ec45158a2a403c07147a397de1e8c5f7826704d209745f947a39a222f8a3cecd190a2d1e5e082879380a202123c4cf7f0761130e26191bc805b1e9c3f291f3005a1e9c142801b005647f2016c02d09721e2406880290126413a3c4c01b005608e43ce459989e2080471f459782561662016c5970f121e5c016801b005204ec2768091011e0cbc0db402d803600a42cb879702761e246478793005a3f647fb883d0b0e1eca016c81b005a12bc41c84f11c7e45e23c9cc8f0f26006c01485970f2e04ec78085ff0fca444a3cbcfe50ffd165e2cb87898ffe323c7f28fd703d2323c06a80950122082c1008c6509d2135426b852d0bd617c48c687892356173c31c8e61054e41143d347898f2e1e243f047978c4e18a442647899fca1fd42fa874b0de20d8c19b87be8b2f165c64787890f2720ec2c687b28f13165c3eb8c8f0f12209425584a90fd21f3441c4789991e17d4047809103621e4c3f2883f1fe61e5c40d45978b2e1e243e8479782563dc23c4c7a3191e1f94047809103623f943fa85f50f121e5c0958f71094a20c23cbcc8f0f56161c4104789991e1e242c387968f47006c0159045192208e22cbc08f012206c464791ff1fca323c2cb87a30256207a3d1c7a3191d165e64785970f471e8c3ec45978f72317c62c808f012206c47f287f5191e165c423881f903e16343d548478c5217d465287750cb21d843918de5094a166441647bf8126024419447b9991e1ee42d688470b1a1efa3d1c58d0f4531ae7f9878c8feb1e3427387f498bf0254047809118d63264679819518bd47fe3ca858d0f113dc664c8c590fca035406986290b2e19646f282f9044a41145f285ca99330254047809118d63262402c3a91f123e323e6c4ef1ee11f2e40284dd0ffd1e76647879d0b1a161c3e590450f991e9e64788090b1a1e9a780c08f01263c023dcc7b9191d47f611c9044a35720348d5500f81aa034404a8091201d47ee15e8e24a3f3023c014801b012204ec0ae81b6a1e70cac82b504f9e1e43ca674c4e5209d323e6f988148f7b1ef46474c6198c233a40c98c9c9a23098c13582691a2147de23884bea3eb039c3ae51f381aa024c048832917ca375a648c0930122373a631c19318c5317662e8c90a3e30cb415651ef9872155462251ed8a2e47ae27484d697cb024c048835306512f8e5f28be2a3c303b4229518d812a024c2d2515f832207ba885ce2f078540c606885169e57024c048832d06493a5e195832487930f2474b8e629753035406986110c26172a5c2c58d0456402c721446b88d6177c8af91d4934b3ff46cb87430bae2692539c32d05420b1419381dd01c5272e31789478b1a40c245cc32d117209e419048b9806a06241914833806209f47798dcf088e06242114829a216290a3f2c093012a3bca3c8c27d065a209c37dc2af01fe386a1bac4e50e9507d65778ba107ca2e720f9c63520ad06b60d681f503e62e3a0d6c7910bfa17ac3c781ad106507ce37d8b8506ea0b543c881e903ea17f4300890f03e6299c53989bf06d21bc437986df0ec61f920f9c791121e1bec5c2837505aa07a40fa85ff0bfa12140f984af1546272c47a822b06d21bc43e9c73b175217842ae41f38f221bec5c2810902c247844a387d3105207cc45c90fe921f17f4300890f12fd2e1637d81611e56251c0fa8aef16762e1401d811301e246328f0c79116bd463603b865f0d12050a87fc5e71bf23a3c18a4f2b8f2217f43008f2aa1c3044c0a14f518422096c1254f2b87ae12b25afc5fd0c0212b24cdca7d045623ba3c8c99b0df608043c791e116be12c409588750f221ec25afc6011435266e37d82010f1e17f4300897f13221f5425887b112c1251e37d81f502ae2e3a487cebb131122ee45d899b0452243a499d0ff21c2251a37dc6fb0bfa24cc2578a32926724cc37d468f8d1e23ca499ca2d0c6617f451984b11c7e276a395c5e105e51bee09486fb02ca05b40fa8b5f0bfe18d42fe860105fa299c5308a730e5629a42af89530b4e24cc7a88a6496bf18044bf472b8c0225fc2ff8a610bfa299c2af85a70b5e299237dc1f50c661bec2428b5f171e2e5c0ac8da5167614e45d08f2b0382149c34686ad1dce06343e946fb94e607d45af8b7503ea47a41eb8b8f02b22cec795868b0d26) (ReplayFast.packedGroup 6 0x5c6300804902e604640b8807302d105c60d588768233039c08c8269171d04665a980ef01ce05cc1508b7d042600f417482d5050a01d432f86610d821a543588233046220e40c6883d0252069c5a28271037e07b41b086f10dbe0bd408c8170907b01cc0b648399e7e2e1c2aa8b8e8ebb0f3403d445396862cb45a880ef1cd505ce073803d044a012431a82e905ce0abc1e68453089e03cc03b865f0d1220e457e875d15e218cc0d688210a7208040ab817315e6386457a475d8c66054c0ae8af30a721d7457b483988a603cc1e6884c8ebb20840e0814482e7024c18f81d31df605cc0c54453879a20e20e5c49b035905ce31985e70bd6055c18a8ac71d1d039e1e6883d01e6072c07385ff1fb205cc170875d12d62bfc68486690e3a114c216843308622c1c4208fb092d7072c5ad80e68ebb20f414280f30eb920f61e6883c909b0a143ae483d839620e641c85cd160920e614291f481cf072c1428af901ce0f343ae41cb855220e40e5883d07ae0fc44128b6a907b072c42682a902e60b8441e818d034606ac59f8b1100760454038844b00ee3d0c32f81bd1d0120f60e580711072213415482a116c6022c047817300c6012430082e110ee2c4401d883d003e112c69c917b1e862dcc5b08077037a10cc15d8e00907b0ba470d41cb9072113c42682a902e601cc024860105d22db41f28b75039610345a5883d162221de029813a907b17fc300896b10ee163441e4b4b82e60a84599c1a31b9d072e1f282a9011e17fc300805716662dbc1dc8f3f004e06340d181ab1a722cfc5888b73022a00ec25d81cb22ad2cce02b85ff0c022cca41cc2a91071213615480f3107317345b8417385c20b9c0b980ef01ce2d347258af682e70f3442685cd0bfe180417082e702e62dc45ca8e4b053e017441c83b882e721340248601050a05cc5a58b5b16ae2bfc3bb818d032a308458e4b5b853e20e42ff860100ba0ee25a5c601169a2dac57c8777031a06545888b4980b604ea0b9c84d0bfe18041548b6b00ae05cc599c389077105ce42682a916d6015c1508b63169a018c02486330bfe18042f58b6f085e2ccc03b800500762c4409d81a7031a2cfc26b8e15076206fc5b48e3f16961a7c0b984bb16912d2e38e8d951693309c5b94b33885e2606334871d17a521362e682e105ce0a1401f8981109a0aa45b883f100ee38dc3348717166646a45b74b3385522dc402482e10e161c746ca8b73088a2ccc5a48b74966712e42668b33167d2d262118dad084e00cc1bf8b6d0b5a095c21883c30ade2d82599c1bf0c0201dc8cb866516221abc029813b031a3b9a426c28505ce0b842e68981007e012431986350c0221345828af907e20a7c41c80770cd21c746ca8b07089a46a458184230972133457a81b7037e465c6108af0909b012414283cd007e2ccc4268b70966700fc30080770eee19840c681951c6a30847938b20930300fc5a68b5b1c960fc457b884d9e4e213433748f9893205120a4cb0b1bba2bca0a1c5ff0c6a0ba43828e91011e3f6a024c5ff05d2007466180490292046c08e898102ba04bc0a18b29167e2d3470c80ef1b8619941e691b11c362be20a1c5ff0c023adc024803d13020524097815d023a046c00e82e911f2050c5998269172d23e607780e71c362bda0a1c5fd130205240ae811d0236012408886330bfe18041fa91bf0cbe1a245a48e3f1042050c59d82690aaa23b448084af11f12d262ff8fcf07ea46fc32f8689167638645a54b33969239ac59949818292046c02482e705d217fc6618b65007a260401180290e0a2f5c039816a97af10b40978b9f841a146c22f8a5f1715260606f814902362cbc08e8b450bfe330c5b28049004600a45cf8df916a603bc7338980973f179c1884b99879a01da4c0c3cd237d05260248073004600a417482e105ce26044e880e30bd605240938b3983a605924e8c5fd0c02117422f84ac930317fc6618023005218cc14289810a3614e42988fb1089210b44e8815716722c44590803d14bd2ce601d81ad14be2e6424d8b3694bf03cc78a49d180e6052c0b4498180e617f430084ad07ae34dc2ff8cc30bd62604093815713372d9445a8b1893033bec0c681a30eee2bc457c88b5904206b23d8c7b110422ca424d8b6c904317f43008821116a12842548982916b20842fe89d1130120862ff85fd104226042528ac1045623f2410c5ff0bfa180425084a913351ec62ff81ad121e2c445908b0f0a4e1a3a024c2e90092008c01482e10b9a20842db80e302922f5c00e808502922f8c2db80230052179c2bd87b114be0c440af8161116a2e6c54dcb9f1056126c24b8b3894bf008c0148eff05f637e45cf882b165e2e2424e8b8c905717f43008a5f11e620ac54d4be3837a15b41eb811117422cec09f86930e162f5c2bd8b9d17b710c45ecc49b078d2f5e2f385eb23060c4c0ee815f024d2eb624c81ac97372cd458f8b9b0359208601888211727112c1ea482185d2007402485cd010a17fc3008eb708110126024864d8b9a2baa0f7c9ef094a27e2024c6010bfe3adc0f7814b15b201942ff8cc315be04440118029005e0a14573804915de155469c8aed039e04fc3458e350d623c9c56a82a115c6022c109864d04660e0412e8ae922f62b820f7c82115ba04440f7811b023a2b6456d81c7027e1a4c38e80f70a4e)) (q (ReplayFast.packedGroup 6 0xb341638c3d187e085412f824712ab382c03e494d885a02542188433188e31341c78dc701063bfa487cc41060230ea45ac38d1f3521de620884d860230ca420c0f907b21c5c8d4483d878620e62b78c4e9057087410b87d9865a0aba326c4390c9a31323d8d0191b4a31123d6c0f300f11e3e07c84568ebb0c0462046c585f63102360ce1918691ac6033868104861c4400a841c8d2b022c5d8468f849a388470b80030f3d19de0b08c408ce73bfc330c02d189d193621a84311892312c04a8e9c88a7022c0448c3d063e30d21e6c003001a3542150c56d03b21124038857b1876313c15b8261005a16e479c80e31896040c5d283fd079a0a8462443cd811a10bc33b42a1989e040c5d2857b187609842b683cd18860a8462291cd1c163cba1e6c1d90892191c1048516876f02d40e68c3302aa01f45d242a1870e15ec61d8c4f00e200b469c8c3f04c2426c2ca85a31cb509b67078c3284670b2461e4213988208460ac83e91749072e0ac8c40835716ac49841a798b632520d1c9c713a612bc4eb417b92aa2534257893882d70cb43ec4143938a21bc095895a81cf13b40bd409b81e63b348d4404981da10bc423809a8003039c000804915ba05ac0ae815715ae2b640d6849b09322ba45768071028505ae073804915c9050e0ec81428093012403580010bce05ac0b08159161e2c9c0d181ad0936126418a8b5916ba07940a1416b80922c640008b5300d606b40aa800116a6179c5978311093612640eb8b89171a050e224814282932ca45b681cb16210126000815f02b62d4a000c5cd03d218cc29c81ab02920004024815116be02040b8899a809307a40d58149000201243008167009a04ec0b582a1034e373a0b5c1710c66179c31a82af036e0c7c188414983d205240b541ab800207a407386330bfe0c040d581651e7a2b7c2e6853915d62084293868f121d06ae00081e90347057c18085cd0c6617f43008539095a02040b887b10233112c08c41718bfe3aaa08cd17b0af600cc1ea400181ce179c142800115c22ddc0af8159062a2c4c59581ad1e6a126457d8bdd16f500060008119029301b4073814d028610b40f485fd0c020a140a484ad13a20f5c57580f70a4e115c572871502a638d456b8ddd116a2b541548ade823300040a88159163207a400082e702a205240ac80e705c204620a4c06d0c6614e4299845f03c6050a08cc1e90c6618d416a8285116a2d94725829f03762bf45be80e9032a37740208673152a19bc35b8e05184a160c13690468003068c0b8811900920a142e68001035605245808b351e6a2c7a0a4c0f702e61c5c38a868d1c6a05240f6c1c109360512000c60102be013409d818d15fa2cbc5c48b8b0382149c00086aa834705c408c80e715b22ba456a81c101d2126c0a286930e3a19340b9c4311d6505c608c81e901ce18cc2f386350c020ba4142807102e20c540d18ad915aa3cd456b91f90b9a14e4575852715de3bfc0b98aec8347179c08c8171062a057c2e6828503d218cc31a81bb0bfa180429c81ab0a4e068c5798b0b032a06b444684a51145068e29380f703d218cc29c81ed03d218cc29c807105d20a14592844b005a050c77f81dd034507b603885ff05d20a1445a8f35035a2be424c8fd9160e07946db41ab960a2c8479a8b36834707a40d181131e6a327c7278b0683472c945918173893220aa08cc1e90bce046418985e7062a0ba407382a902e601c4150844b028607740d18ad915c62bbc56d825d1c65068e0af91d1179d05ce038808f15be2ca40af8b11035a126477f8b7282330f342f482a9054207a407386330bce15f42e68171062a04640b9825d15be2db46e88bdd1c7e2a6a0b9c5cd02e62b645718aeb15d2070415d80f7086247220b9c15f17ba2e6c2b788e282332bbc5c18b3b17422e740af808b0576070407b843102322c920b8c5e7062504660898e2481cf05c4077811903460bf417d81730542039c01e8049050a0f348df865f0cc21a2470b86b103563d4412d856d042238141198b830ade15545c08b7f08963b5a0d5c60116561dcc70c8b131682069c43b41718232068c17d817102e60a84073803d16a22d3c12d8e051c2e197c3ae41a382e204640b982a101ce00f403980490c02068c0f6816510ee069c0d5845304d22e0a0d5c17300e604640b880e70542068c0f681650c02012443b81a7050a084c0d580ef076d06ae5aa8b2703562cf21dbc17300e604640b880e70542068c0f681650c02012443b81a7007a0edc5988b471cd609a45c841ab835638621dbc0e7042600f414282710d8a38dc5cc41ed82a60c045878b1516362c4c07782bd17a9068e0b880e700e618cc094816514d601b40a188b513a214e20b8c11902e60a8404780e700920ba4142815d02ae05c40fc8201034607b46e74231811647ea0f6c6330c6a18042f5818b06422b1c17d90ff00e20edc3c7825b1656126c5bc41a38c6618d42f58b151616068c586818b06422b1c17d90ff162601c412d8b1f09361eb20d1c2131c321a2c3488e2d1c1209c411841718232055c0ae81730542039c1428171162a2c2c410821303da06340d18de1161908c658d82fb1e3e2c4a0f6cbdf037a075c0a28b1b03571a2c716827082e322d4073411982e604641508b33023205cc04780e7007a0ba417082e702e23ab40ea842d173d) (ReplayFast.packedGroup 6 0xf3c61b867703a6075c5d28c35188603cc3bd43cf8e6601ee03d879e878b072c5d2407b989e01ec5d28677186e035c61d81bd04c20adc07a83cf07ae10142038c47188a15bc1c08f4515e610e435e8c4d0e16078c57583c4879f035c61d8c4f04c201ec5d280cb1b4a021433e8c4523de00842b588d107ba367c623407b989e035c61d8263079e03bc61b81d503a6075c6198c3518860f9c65d86911b86001c704866500f615b48e643cf879e035c61d8263037a2bdc623856f07d63d1415f8c4307ee2bee706807c95ef2bdc624808d079e2bd606b8c3b04c62bd462683ff00fa197c71b86891d0e310c0f081dd186630d424c8f9f231d2bde06b8c3b04c60f3c6dd8401188a00fc56a82b70f3d2b5606b8c3b00ce06f470e8089186a076c13643cf81ae30ec13180df01722bd46268439086e311c624838f15aa0f5c88b83ce95ab02e457a8c4d0872311c56a865f00f92bd606b8c3b037a078c0f28c332086310a579c0c301ae30ec2b7824c95ab385c06180d718762b542b6824c95ab02e406b8c3b037a2bcc6218ad5189a078c8218c3295e707946268ad5886e23e68868c488f6303d4078876d986e19dc5d243f7837a07840ee81e518663e7c76d8c4c80f701d403d80f307ee0fac6258c451b4e311a1f3c1d503a60f9a360c1e103ba0f9e3608c3281af1d7406b83e70eda412c61b81d703a60874194476d823219dc0b38c33186e035c623849b03da1a4c385876d189a10e429087b10fae23ca3b6c2fb01ae1a5c10e83e68d2f077c19440d78d2e30cc0e580d68d2f035c34b80cb04a604f433b8c37189e2b6c61f82671872013c33e823f0a82425c2018da5188e1cce56a8c4a8d2f19dc61b80dd1f8230e46278267187e04646238ad50cf7173462540d7989e2e940de80dd15e219ec1348c4d187231047e0830105f60c0c61980d7186e074c61a8f9f1c3216b434586971cc605d462484b9202119ee0f181e503b230cc06b8c3687cf037412b8c4f22f6311c2b681bd07ce0534619849b028a1a4c6e1870b0cca0f1463483c700123114218807b189636945d2435f893a0f1a16ec0891c49035e5d280ef188606f406b80d115e20b741af82691872310410b8fc90eda0c0c2b68575188e17cc1f5867b189a077c61a8f9f1c323f343498dc3188a1c2c33288b500ee11ec00487650786312c21a8fa084eb165413a435f974a03bc0de835f187200f47358075186a197c0ef868911f231321afcba501de310c3b68c4707d619ec03e8c4d0cbe077c34486c085bb2e940778c43037a30fc15c835f04d60b74715433f81de0d7c1358733067d1db606e857b1f8119ee07781bd07d6127421c867b0eda0ae4625879f8b9a30fa1eac2430e1a001c3cf4025843a30f410b8c39006600ac01283d51dfe313424e8c470ccf15ec5c943d5856a30fc33383d495c30ae45704ae3856a2b8661f810d08823a3a1efc07300d210c407983df0cbe38dc3808e1715c62bcc6198af518760bec1648c4315c230f257ac3eb04c615bc65b4af380e60f7c32f870115c6113c1f583bd060230ec2088263221d0f7e1f280f3238201f48df8c3f04c630e461d821706020f7c6194ae388622e942b683e5078e2b8c575c49b18652b8e5d283e501e615b43b2800900ee19a438e815702e630da1efc0f305860f8c016806f08620bec1818257188615b40e683df188a2b8c61c91bf0cbe1c043448765002604fa571c1cd15e222d402e823902220a7c1188c3c95c307344624adb9866173433b8c3718962b548bd8c4695ab03dc0f681730e3a1a4a563c06f0be60e340918d8d08f92a6e1c283c2952b101464b8da294d7381435e870b093631a24e9c1cd00ca274c71881470d6e004412749d38016003481a49d18382070c4e3cc3313030c1c62146678af6311c62780e5019e032c06680c70cce2e940838103118e312c61b8c3f056a0a1c13382db0db61c740b946678af6311c62780e5007a0fac13480790cce260436c8c3f056a0a1c16d4981821a312c4c08431138b15ec6234981821230dc0868c4b007a313c1fe89810f590f560868c4b138e03940828ba5138a30ec06689d1188e0f5412b49d1821230dc0828ba50382018c0868c4b01ca033c06583e50eda12748df8c4d0cd238dc38e88c51886191c738851687ab00cc06783d4938f10bc2188c49221a311a4e2c2bb17a9266e16a844f03d2020c087496b886639d24adc3d701ca312c0838ba5129b470462748c983ca191c2d191ed0a31005600980150282384412447098e0e1c246e18e090282004412448c780d6041407148c581160af471843e986320fa4326c15718810a8605c80c1086210bc2198c471892313404a910d1a720a8461f4391856e0aec61f8e9518790c665788155118a312c18c8c4306120e4462382d30c990e461c88d9e918b05640368431085e311c624910d129a18642bd830e87d32e940b6830118760fa4460c263189d0fa65d280b9085a2bc40b6830505fa310c18c8c4b08620fec623807d22ba197c2b6895a863330dc0a6806d07d2031c066810d020e30fc5d2816d06be0c0418b83191876097c46488c5095212ac463845b11810fa60a6806d017210b457881cb174a05b4180830518760fa4623915d072215b47748401188a313c73482630cbe256e70b91cc87d302e4061842d07d210d4624809501c6))) (q (q (ReplayFast.packedGroup 6 0x132613183cd1c41107616382111866035c0888023005200440718771118e03940848c4b174a30dc0e0813f1c4a370c001866509910f16161857b04ad09d67978c4e84e31a7437586c70d321adc10a8271048e0b647604211806209d436d841d058e30fc1688c3b078a0b4c62187b101ae31040ac8ba50422055c03e8663186d0f1612f83c484eb10741688c3b059a30f410a82c7187e1ec41698c4301c2048461a812301ae2bc42b68f21188e313c13082750d76092234dcc490ada443233ccc3b0ccf16fc627441d883a168662182fd188115de131807c883b048461a81110cce1a6c20e844d088e15dc626441d8cce1a6c2e08121186a072419b875d1876022409180d7005200bc0088af1083a15b47908c47189e16fc13a8c3d203616842ca85a3189a312421c84bb0d6109d60e480d7022200c410a8695180605d421a86b5097231247168275085516fe008826104c630fc4638ba48b43406c2d085a30b7e17cc8f6876c883b00a4011801101c6199c34d85c1024230d40e4875d1876044401886d70eca107462487331e0a36e220ec0310eca2e4c62385c1024230d404480d703921d7461d8067024600a4011801101c61b5c34087110cce1ba419b802f070a107480d85cb187a18ec72b441d80ce00445788595083a12e43b685f30b4219e23b6c6430a311d962e08121186a1d7461d80310052008c00880e30dae199c34d8111189a15dc61a84250e67019c2ca85a30cf319e461e46d78dae313421c86db9726311a36bc0111726311c2188c4b0dae10d462446d788ce426c2d785168ccf17040908c3503921d7461d80670112048c06b8af1018a199c218842f188e3124790910c8ccf00c40918665024230d40e4808901ae1d7461d80670b8203140148023002210b40718667189a1b5c6258fa71d3e041c61b8c3f1c462e92333caf1086610e46258c47021a3c841e8895b187d170601180290022039407980e30882312a185cc4b021a041c61f8ba507d6470206bc667188e0c2c06b80c3022200a40088af10e6615b42df85c10d3e313c091847b1866146462680d91cde1a4c624870b0b460d7c61e83e30db6312a399c0d7056600bc12b466781ae00c433345779cc631221e4c57702810c2e08883c90882112c22684471896311c6268c4907c20c2c619849d01b215de6e291908617035c578812102460c2c1838c4322fa15da1e4c2b301ae00bc57883c904ae1a7e2ba9142879300c406b82b3022200bc008812308f60494619842b186a312434f856d0af6311c37e83c91da2313237ed015106a0ca234fc5cb06a6406c19440d78566008c014802f002230ec15b82bb187e30f437e80d70e0a0a0a06bcc3b057630f415f8c43063e1bf400880d7189a191c464847b0a31035e61d82bb187a168c6248595057e310c18f8c35056e30fc008802905661bf44638ba5004637e461b80c3022200c425d8e630d321a7c71b8711083a00241c28c47223e0f5c06b46fd9876111c624844b188e0e142268c4d00460e4462582bb187a0afc62180c302220c7c61a8e630d3238bc1f0883c8723004422083908db72b8c15d8c3a8d83073c0e28c330d7b193461b433f8c7630dc0e080c7187e0044039810f18820bec6218ae1067e313a2bbc2bd18790fbe0e68e3700ca03cc4628c3d0cbe1c0409e800b00261c3415f82b9187630fc2bb8ba507de0b222bbc21d15b508ce0e6806501e60fdc2bb865f1c6e1c04344813f0026046462384310eca23142b682328aef03cc264c07708370ff462743f7839a0024002803d027e30e43498fc90e160fbe2b6876513890f9e12f8810879f0f0c71787171b290e8607983a102e6311a1d0c3d7049e3654626424f871e113c57884130b3e36b412784c918722e4c2bb8dbd212d0b760798c49085e1142127cc4f04ce00b41eb8071049e310c4cd8efe849f149c079877f1dd61b6a122c44b00220b1c33088c683c30b1c71e40d781de01da05dd049078101ee6278eed071e31241c38c4506fe01ec625842f18960fbc0798677186e149c22887170dfa0e8461c8ebf0b9d01ee7768107192d004605d8ba500220f5c03d8c4b01961e4c1f68c448177004403d83fb1895004603d8c4b00220f3c623842f18920e3c7d285ad1725004603d8c4b037a0b7461b8011188607840ee81e518663e7c626849902820f9c349401180f6312c079824501760b7461b80d71876019c0de82bf002230cc0f1896b1899004606b8c3b00ce01ec62580f3017606f415f8e310d6e093c0088e24817701ec62580f301ae30ec04480bb186a076c0ee81df1866310c626849913a50f9e38e8d9485bb01ec62580f301ae30ec0de81d503a6075c16e8c3281e703cc07b876c848b15b41e78c4700f6312c1228ba50cee30dc1fb8403189e311429383e7079e311c886807b1896035c61d8067037a0374624838308a21c5c38a87130dfa1c3c38683a108360aec15b8c390b2a30f461f8219053e0a0a1fbc3cf188e037c1e9424587ee035c61d82bf048a310c57d86c087ef035c61d8c4f04c62bd40018ad487cf023447c43cf87ce01ec62583cf1866075461b81e3189a148c29b83e1092e27da1f3c07b18960f3c61981db186a02240de80d71876019c0ea8c3701ee078462182bf03c631341eb896a85bb310c61a8f9f057e0b721e7c07b189610c406b8c3b0936) (ReplayFast.packedGroup 6 0x3114621870d189201440128f368397019c0838c4b020a30fc07280cf0ada00346238c4f0cee30dc008851b0a4631340e582b9048b3a8462141cb83820f8c218806903961c04386800f0785072e1f184311be901ee0068c47189e041c6258105187e033c066802d0b7e01ea033c00d188e313c01680671876072c06680cf020a041c2df8c3f189601ee19f807a839700346238c4f00ce30ec2b7802d0cee30dc0358011017a30fc06b82c70682312c0718c4908620f8c2268385079e313205ecc3b001a313c016806b0022098405e80e3088209c462540bd989e09840068c470ade19dc61b82cd05a630f462180bd1805019e627802d0cee30dc035801105a20b246628fc113a230f400f8c3900ce038c04283d7105619dc61b844118961134626852301e610b4045800d188e01a422b896b0e320ad43578c3f03e20d747d44067811600346238069189e03940828107187e312c15a828704ce10c4701400d801a019c225808307a500361228c3f189e15ec61d826100ce041c6258677186e072c61985270019019e1228c3f0896313c0168677186e01ac00880e305660b4416682d3187630f46218261042a019c2b68249017b1adc36a877e80cf19dc61b82d31886070c1668c3d0116091461f8c4f05a230ec130806705661ec405e8c4b0efe1b44386842f11f102f60838a9480f70adc21883e30ade1e3c38b8e2f0d6e3be2006c00d0cee30dc0e082b700ce313c3d883f912d6313403d8403017a10bc1278c48817b0adc0338dae801b0adc627808d017a0034624838f08860fe43c787170d6e3b4c12440bb886207041f0849b0176003c40d40bb87c202ea1a0c447058e231a19fc6770a4e30da05dc1c1093602ea185c43107b23b2a16ec677186e10c42268c4d07c2148c3c74271988e30ec15b80f3085a111c2268c49189a0f8413888391e8909c60e28c370cee125c5d286652321073e0e781d1138d08ce7e48c39007a08cc2218c49189e0ff4134809a846708cc008900284db00447478233821a084662581e1988205d618082fb186608cc621414584be1ec471b807c81df30cc0e6826c8173150c2b440b581de1af200ac02d0f6230fc0798c4b002217143b88c471866126c619802d0f6230fc0798c4b002217143b88c4707d602e405a80b7028a313474f843f00de30ec2df856f002a1c241e14145986600b43d88c3f01e6312c00885c50ee2311c1f580b9016a05140ba835f00de15bc61d41458e0e370c0a24175802203940798c4b005a1ec40f08c3e828f04f40b240d7821a0782062cc37174a035c062879e81af198400880d7058e3a7a062c06f0189035e61b8ba5187e035c216801101c61dac61d833f1e9610b4008851681af0b44062c76b1875008e01882dd188e031461a8023085a10e421a83411899008e0628c35042230cc06b8111004600a40088175189a170432a8271089a038c0a38c4b1f4e3ad461b8683187d051e1858147186d0c2e20e865502ea313418582dd188e19dc1f08ba50cc61996385866900f9198e16e8c4707c205d462685c1089a031461a803123220d061a08c48883b107461d8175189a008c0148147186e19dc69c8ba504be30fa0a3c65504e205d4626830b0b82084461980d7022207040a346558b8a17041088c3301ae044416982cd188630f40e68e9a8b8b1ec41638c3e8b830b74623821115d510761688175189a0c2c1088c3301ae044420e8ba50cee30dc0e082711c4910761088c3302ea313418580d70222107432a81cd08571b14621441d82ea31340628c3500620234624844506831334211430b804600a400880e501e6038c21f8c4a82eb05d461f82111866073c16e8c47093a035c08882c70b82051c138c0c5186a00c413841758f62031461a803102ea09c6045808d187a312422385a3031210aa0bac2111866035c0e782dd188e12740888146818b03141088c33038e022416e8c4701ae0444011802900220b1c2e0817501c6043462584311c4905d61088c33038e022416e8c4700ca035c2168447089a11043408c49189a312c3858385093a0f841e040c5987e05d43d880c518760c2c16e8c47042230cc0118029002210b421880e31896041c7d38ba50ed630da0bac7b1018a30ec1088c33038e0b7462380d7022200c400880e105a60b346218c3d04e20c2c0ba8439086a12e46268c490856171428c40c5805e03141a087b1103a30fa1a0c16f06160b7462382111866008c0148011085a10e42188c4d18960b448bb8e9f01c6041c0938ba508f60cfc75340c58d8a0314627430b842230cc04481c70222035c71240c598860b7462382111866008c014801105a21704062842d0862038c733830a818b084416e82d10b8215d461981c70112311c03280d702220044578867f018a1bac6e180d9189a11341a0863b0a3211ec7cb43c5887a312a1d0c31f18790b7616e8449189a0844619842d039e10f462580f30222035c2218c49011a389216ec0311b8e0f5c3318dc30cca0b745d283a118760f1461f87b112990f1601783c487430b745d286631b8619943488e0907ae035c34e8699187e02e420e42dd8cc61a4c38e83d70cee10142018c371896149c16e83a1048a30fa34cc3d701ae230434c80788d3b097c1f38699800e091a331c211186600c45788663038e30d40928f228cc708446198111027d)) (q (ReplayFast.packedGroup 6 0xe82011c005001e30cc0e08c371f4e039400680271749001e0118c3f0016003c619800501ca033c0068ba500c61c347188e1d1592197c35b800700fa09241eb83bf0ada0f4c62340238016000c229800f186600140848c370382043462580e5001a2e94031870d0cbe009a005c005019e033406386668007003c6198c43039a001407280c9001a2e94011803f187600f4045808d001630f4624821d000631148ce8c3900ce312c086806c80cf008c0458c3d043a023462480050192467461c800b001e30cc0e680e5001a2e94033806d987e04fc70691b6800700f40058003001e30cc0e6800501ca00345d2806d187e043462583f11f9601da036c03d0016003c61981cd001e30cc820800d174a197c13a403d801e30cc0e6800501ca00345d280630e1a197c0368067007a30fc13a8c4480db0014072800d174a018c6258fa7021a30dc19e8c3e807b003c61981cd001a2e9400280e50192031c0118af100ce30fc6208303004a30e401e8265083639ea033c00d03c22e9201fc00f1866310c0e6800501ca00345d288c12085009e1fd807c801f243c0078c471072009c61f82b7001a2e9412f800f188e0fa400280e50426192a013c5a1001e311c1f4875d187620e400280e5001a2e9415f8109186e070c0868c4b07ca009a007c3e9000a0394067800d174a2bc40078c4b1f4e043461b816d187e0c0417e83051876310c8ae825f056e070c2b6868e801f0fa400280e5019e00345d28af107f6003c61f8109186e05b40ba82fd060a30ec621915d057e070c2b680278992313a00ac4a9095e26fa007c00d089e001416a864d021d00160028c47004e003c22486c11899003e0338c4b000a311c007806d18760adc0068ba504be00fc32f8e17048e0934003856d221a3b5c6248015188900fe0338c4b000a311c0068ba5001e01b461d825f0f62026c03e8c4507ae3b92013c0671896009c0028c47001e01b461d82b7001a2e9412f87b100f6311401f83f11cf60f34046869a80f7030461e8093004e00146238071001e01b461d82b7001a2e943d8806300220e1c03d8e31011a31242218d7e80f7001462380bd1b8e02f40028c470886312404683d10ada01ea060c0671896009c0028c47001e01b461d82b7001a2e9412f87b100c6022c34a8e310ada38dc04d8c45070e0f4405ec00d174a003c0368c3b07ae051204dc03f07e21eb2033c027000a311c038800f00da30ec15b800d174a097c3d88063002210f4627802d01c60b3461e808b00ce38c434a8e370ada3cbc6d38c4480cf00146238071087a0044627802d01c60b4c62182cd187a00345d2800f00da30ec12f806703860f5c61b8e051c160eda03dc027001e01b461d82b7001a2e9412f87b100c60f52033cc43087a00440e881c3189a30dc77a852d0b6a145a013c027189a003c0368c3b056e1ec40068ba504be0fa40778c43000a311c0388672804f003c0368c3b056e1ec40068ba504be0fa40778c43000a311c0388011086610dc6258c4905a638a2002c02701820fa4002402780da30ec41c800d174a003c12f82b70f62019c627400580f6312c007806d18760adc0068ba504be1ec40088c33004e15b4627844107d6019c21c8c4d018a14b424d824504be473435c8e171b86197c806800507cd009e619807b1896003c0368c3b056e00345d2825f0f620044627856f07d6202c64586511b92312462680c5004e30f44aa8c02804f474c2d18027213501ee007806d18760adc0068ba504be1ec41f284311072192a036c2d100da312c0378c4f002200b471e406d80de003c0068ba50022313c016826b07fa038c2258c47089a111c6268c49039e21dc24e83c923220014385866900d9003e61f800f189d01e6160902c80db0f943d6401587e2026a007c00d174a00b4007856d00f601b461d826d1f92005461c803d017a311c1f58079088e113432f8c49189a1c048c88c41093a213205ec2c3001a2e9411983c480db003c01680110ade311c1638ec2801f00345d2800f00de30ec13187bb001e1864038806f00da0c4c623800d174a0f7c33d40b5843e095a033c3eb0c9500560068ba5016a0052007c02d001a2e9400880d7058e312c07180f307fa112c2238c47189239fc385866900ce01ec79d803d18723f240078c3a80f700345d2826304d230ec7e48c3880cf004401680d7189600345d284471892112c6238e7f0e1619a41fe80f3001e30ec2bc8077001a2e940118af1007e00f46228c39004b085c45a400f801a15dc5d2400d802201ac627802d00ce003c0068c3f058e16dc071400d801e019c2b6800d188e313c0168677186e01ac00887b1004a312c2208da501c6311415982d1059a0b4c1ee8c3b187a310c130808b042a070c1218a6b063230ca012c00f00ce15b40068c47189e00b4035801108620f8c05e82d101c6111c16e8c490e2e0e14885400f80ce15b40068c47189e00b4035802315e204140838c3f189610c41f1807b187615e400782671872013c10b80350d3e22d41bf8395188a0f0c6248e2f1081003e03d8c3b189e041461f81071896003462383e3086219dc61b800f18660cfc3c7871b0db21dfc4c0400f80f630ec6278105187e041c625800d188e0f8c21880e500ce15b40348677186e01ac01181c103961e3c38b871b0e2638bc36c83c306160f1c3bf800f070a) (ReplayFast.packedGroup 6 0x35c205bc0a1080636941eb804f02e2085c03580b71996361424d90e10d261c2c8c88d890cca3cda05bc217198a0f5c2b680b701861a4c3858bda818715d4050804f02e2085c0358e19047e030c24d90e0818706fc64d40b78aea09542b680b70142100c1eb804f02e2085c0358d0d198e040c0b0823f074a04f40df8cfb0462071c70c86930e3a1c2c6c1842f022601ac061849903d908c604a844700de108a061c11300d6360c06181ed9b0e113411881d91e8607b40768c8484632f748f08c84837f02447fa81251f2d04f61d28619027a024c3318ff51f2e360c1888125085e3bfc67d8ce71b0e1264061c4bb0a3e0f3205bc0a108060f5c0e081bf01860b242b680b70ee61a4c346870b0d5a08c4773818d032a321415286b2846315b45ed40b7998e10c405b40c383d204f405080c3000a059c17d868081870f5c6d28403037e0b447e0856d01ee07040f4813d0142013c035816705f60ae408987730d261c2c06181ed97b6354c6bc8d83085e08c20dfcda507ae100c6c2849b0142332c8e386930e1646446c48111809e01ac061c2171e6e05c433240a19b4a02840af8d748143028408e81110d221a540e08403027e1a3435680c319f6149c77381bf031a321407d8f02818704440e080f7023a013c10b8431023e0b2467b82b2814301ac10b919d0d2a1a442018da507ae013c34780d31f8215b40508d851b1210d405b40a18142057c34a8691080602ec6b840a181a63f042b6808f01221a54348840307ae030c05b80a1050a1b0a05bcbd90e0e370c0f640a1816e321467d81911d06028208fc11f200a08fa34ac15102be3372348c15b02be342a347cff5047d0ae66608ccb198e32f415c80ba8d07013c7554681865a0c8233fc53903b214c2205ce3f08c2102a33dc447004d19e602a823e8cef0cb413e82ac8ce717ec273812b200d199e1fc837e8137026c194406f80de00d412b847b200919962238cc5202e11ec34f4663888e2002330c0931b41197e85c8ac28cab0d24328c32b0641193683081c28c9742ac45f82290456244a2edca2709ce221a2ecc993094a26122eacd390c911716045808718ed17061fb8e932321118e23191251fe916fe52685ab125d168e82282a70b9d168631b8f6e8aef182c27d8dea8adf17dc35f45598bea408a291c1030cf9141630385870c3d132643684af10d50b3e1f182ce896b0d8c7248e4288c7118c2b2413b8062008409d44639ec608dc2b54457a24a453a229cddb1691113e09388f686330c64543444381d2027a216d16d148d0afe15f82bd1a5d10ae2cf84d0883b2a4455f4137826204dc01a43b782962eea0dfc1bf076d0d7e275835e86bb042c1ae40bb81ee02ea0b9c0f702e5106e30690a887fb139c7ab43f7886a2ee205ec46301790fbe1528dee83670b9c0d943e981a222521f3c4972325070e2758f60834306840e143e382023cfa1efc32f21b90cf62fc85da81eb03d419e43d58b5635f2198c33115650f4e26f8e58879f162c47f43cd8a0a39721e4c5a5089635fa1e3c0fd1e7d0f1607e87c8878701646f843b781d2457a159c257056638921d0c5ef06250e7e12b8fc921f90e5617591e48727020c053810e8723104c76b8410842b0ccc10a438f8c2e446c1a9904c870b13c46f3437f8bea3ca21bbc4f11da90d7e7c391311ec10d76220800c868313bc7f1433f8c023e3a03bc33100ed0c6609584e703310c2e29c8da502c90b762fb85f913dd0b3e19682b0857734e42e742a19e823082111c28104450a1e1888313059e02d210fc21f198909d62fa8e468487090c7fd4271808a0e7c37f809c84d317ec3ad86310e7e1b9c134426d8b5608b439d86df04d31cac2ad424f82960c52126c23b1cbe08fa124c54d0b49091e0199120848b060428c424386f234e41bb423391c22ffc46c4215862e3f52109c4390a42125c1e091e3096906de0db8053036906e602c80550371084603187a883c3031c068820c839f19642ec8558839b3a946eb8320839704740c541c3823a074c0c5417591ae1634509414795222b2a05fc22b017e0be20a2c27d0fb103ce7e18ca681df169c7ee40d781ae03bc3d580f30a462faa079cd1704c62fb2077c7a704d209745fe852317f5035e06b8d011a5a148c69540d781ae03bc12d8d050a46352a077cbe10a4630c206bd0271a91032617385ce818b16cc77e40c18bb2366205fcfeb0ab901ee03d90ee817b082429b409b8f820c8203dc6090c0e16d45464007800e31ec637828718f101de173837680eb16ec85180e2804b01bc012406d87523e24248406788e2175201fc58d11e500f60f28516804f09f42d24023865e18041c940118c5617e44c7400f8bda0c3a006c2d31f65002e199837a800f001c6a6828b1a3d001e14682891a35001610b8fc90476456c7fb4003800e004461d842b000a043462580111876002c0078c33001a2e9400180c3017e03941fb80750cbe0fbc820401180060afc62182bb187a001406483911896002c0078c33001a2e94072831f186a313c1fe8e6700f9002e00280cf019a031c33c8003000a031c0068ba500221b1462182b915c2084461f4007987e000c15c8c43056e002a001c0050192000c00382a11f4d001e006800f028e30ca001c003000e002e3628c3a800f002c001800f1866114c00381c7186a008c32f8e171c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fde34c89e08fdf0f0c24947ed8b72038a2e4c4b30b16438a2e3c1e501c5116e2e385c908b51f067a9902e8f630d0c82690a088b71f0422d87b08fb30d0c8dc47c989d214e4299850b08b51ef627384df11390d36099803484870d341214197832e0a723ddc7ad10e11ab635689d88f6713bc29946918d2227d23bdc2dd13d11d9627d903a8017081400546fd8eca21ca35dc1e303be1bf418a46b3a0720c5216ec61105b91a6e195833e85bb279c34d82dc8d3b1acc4f0469b8d76278216ec7b30d3a0b7434d87bb0ef61f244a385b511a51dee2ce857f0c0e1dec27282748f770b7401187bc8d3717d4300859d1eba136c3a5876109061a6c25487ba8f9316d44b4469d8f661a7235cc4f30d711ece16e87d90c0213bc7ae877f0d061fb44a3884f0f6616d427787c10fde1f223d9c59d0afe181c3d982748fdb16744b0896310c21824270898704e91f6616e84ef0fda1f043e4c5bd00e91f0628787d08eff0cbc3bf47bd90c2251c42747bb8b6a27ea3a6c587141d090e30b831704851ce639c874d22751ece34187ac8f63477407147ad89c227723d5c87109ca277a3d4c0cd1b651dde0c987768f4f143c324479f873208c23c7c5fb1b351dfe09a84f3040206ec29c8d4304611dee4b2911d123d1de687284a912391dce50384a913f51db6508869d8d3a28123b5d13f1ff51d9643c84a510e91a3e3048274867b03fc05842dd93b20b7434789de80c3018419e41ed80c207b2330c0610cc106fe03081be81f3018407c40b780c202da024c061009104460308110878701841e145d580c2175209bc061026d118e03084628b4301842d043b780c20eda1e4c0610791115e030845686bb01841ae424380c2090a15dc0610575092603082488ebb018447b407580c201d2062c06101891cce0308e288e43018445a471b80c2467238cc06114e51c4e03088b88e2301847b1451580c21452120c06104811c36030916a8e1701848e942df80c20b7a384c06122ed1c1e0308f5a87bf01841ef41fd80c207f2382c0611e6d0d1603083448e07018453b46ff80c22522375c0611d611ba60308ff48db7018474846d980c23e8a36bc0611bf11b4603087048d8f01847a1420380c2080a362c0611e951b0e0308efe8d83018475a46bf80c2378a35ec0611b6d038e03080e288b7018422d403580c200d22cbc0611b190b7630889e702f2278416e859d0d5a1aec3a586590ec2379439088710b2e257235dc5af0d6105e6030832f1fa613c40bc85bd00e91ae619786388d6b16ac35a46b78a123b1a35ac22d0ce51ace2d589188d63169c4f246ad89ce21c234ec4a913f11a6e2da8a068d33163446546958b1a15fc469459d8b3a189c4f446939eda1342348c4a514011676308859c8d1f12844ed459d8b3a18a42d78999142d1a364f987791421199603080b7233e00d2326c4f70c991676308859c8a9b01842a6459d8b3a1994341c4eb0a1214c42d7835e8ccb16bc3148579142d167631586290b5e280a2bcc9fd1411147e4ae89d9097704ac438406180c21fda23ec62b04e911ee65a8bc104b632b2228c4e90c71113e2758f7280e31ecc6808be104b63412035c4b908450186030807100d625121fbc4ef0a610f362778e3e867b02dc17ac281064d0ae602d9150856711cc6c742a98c0200bc7e284730315095612a82a9159a163c50a42a98b12160c508425591aa24042c08904847f0cf417a85dd0bc63de2118c4f3092907b63008a2309120f0a0e4c547042e159a0d7c1af127a129449a41c7926622ea0c7c18f0f7906fe0488f32831f31840ca818f18a906f627484ef08f905c6319853080df32040ca8d0a801b01ac027821702e2003404280c7019a3f042ba806f224e186478c400d842e0034662409f885e1144726809e827b13bc24a4113893612646af4111826e124207cc5f3016f11ec23c8034801b003410b806f809e08fc2a09096809317c4227400d842e33140358049005a020c0378619016e058418885b7001902de027821700d61a0c2ba8171037e02da061c59d10f502de035804f042e012401686831fea01bc05b811f02cd02de10b804f04720bec80a40a1894a12bc479406f809200b410b804f00d608fc0a58ff48093369405b804919ca36940ac8d748093013c10b823f05a2085c66285750ada15e4024811107ae100c05080b7018610c4027817100d60e94089809300de06fc5638c8d19c6335c6668a9b01f21c0c71a813d18a60a94025413d80823c4a089c3a9074a085c662856d009204441eb8403014202dc061843102260244047813d191a338c66b8cd1199a314c54d80f900820a240c98bb30e0504f60278029042e33142b6817102b21a7c23e84b91ae610c454d87030e1e0fda089c217198a15d40248111080602dc061804f02e201ac7fa811302463e5a089c3a5198a15d42b682d1086201a41eb8ce319ae334403781bf011a2a6c07c82b5199a38bc71881bd19ce072422685190c8e337a024c217009e0b0c11f83a50462013c05b81130142085c11f8005050a3f242ba82a902e20f5c035813d02aa32346298ce3037e01046668193009104f61eb8ca918da343c0df804119ea0122089c0a1009e085c11f83a5000a0a147e4856d0552100c05b80c3086216dc2d6842502e60f5c38b87151c5e38d454d8cc91bba321a061cce102b2) (q (ReplayFast.packedGroup 6 0x78c012845d0dd60e4205ecfc10629028600280490b7616f401685b50c2e17fc8ae831301420d6c05e85cf118e1032050c56504960df40ac80a0825f00140248617005a16d42b38547198a15ac2e486e9021f0d4c12740c9a14e13dc20a40a18a8a3b2203ec25705860aaa018c0a10d3d00562a083af105500160878049002a0eb4016800508c6439c0188b931d8a11847af839f01920b54402814b082210240de844d0a6e14c40f4815b02c2136c2748311061a45bc19b816f025e01f42528a34825f18fc3c286f706ce075c0978e411381075e25289b0837b20f4730867f0fae329c261829f1de5043e0248015075a0014230802d08c63fdc30c90450b6e043c41e814f08c21c240f28549082100160248015075a11847af8ec5000a0bb46f48e13020a06f45498543054106f62308ff7208a0e947a09005037a14e2002c049002a0eb42308395000a075c06f830683af3d7c01680e31cc207ec6538d5d1bfa108c274856c800b0e5476285ff0c3241142db81d7069600148129183061e162c1b843ad802a0124016831309de459c26483ad224a16162cb857f826e30622b6c50b0a69132600e83af07921c0a1d6c04906260eb439043c9a2ce17fc01685650be217b43f743ada2ce18647fb90450a82469a167c2cf0ad50c4e189857f00910c4e2c285910fed0a8601683910822033c1e4429d875244220d1c31703fe1f6200ac5c9009200541d4874c802b005414e812f0952068a14ec4af094a2a5c2c388f28497151c12b800e834729d42c388ea825f298c2c388e880fb2a042c388f0802b172402485410b723fdc30c9045021e16dc016801503fa01f422b85ad003101f60978d36802b01242e4831322fe3fdc30c9045021e0eb42a0802d00fa115c892811f213a00540d1410f880600348124015809245fc00a8541005a115c2ff8f97024a34dc0f487a9021d068e53c84a914d1043e30c8049005a17fc2a08ff7075a449407c85ad22fe1a643c286f706c60cdc80d8680802b00544e484a5138501f602485c9062645fc82282251fee0eb42db8619005a0f5c2a980b3047238ec150820f039216b481285b90802100c0d1814d01c6039403e8157021e0b5430e81af05b610b4313829d04950b6e6e084af228d0a76313909f0bea18c43a586f70d9e1b9c3c08369053a18f429082b5032a0be44b942b5a0ea2232125c0150992416c4ac8673138501f630c856d061e05b41b787bf0b261d2439b86ed1c2e1b54334824b00fa2fc45d58bf3056a0a2416d41a3a13e186c2fa8165230607a419b861d035e1e9c0d185d9225a1b842ee8e728f4f189c31f87810f0a1d2c37b836320b50c4e7fb83ad0b6e411418b83950626075c11c834b029a07248c1476d9d9e0ab23a6d167005a15942f88547022117262e487218b0a232c2c8c58713c516162c8858511c51c0e016856b0ace0ebc388465f8bfe00b438887210ac90df62a38cc50629059e0b4852302cd0c4e1be802d01920d7403b43118626197c18846958a8e04da32fc1c91bf517260248ff7208a01742a08619005a15fc8b3912104a620aa2bfcf6d200915d630b835b0f4d15ce2778601026a08041188539065e3d746a181ba89131f048c3442587461c0a1e7c0b709b10f2688683c8860f11841058307089a14da1e5c20b1c7d012602483cb079d103e32f8aae879f29242c388e0879715fc2c688e2876f0f3c34a83cf0e9a23421acc20b235d0c1e01686bf0b9d075e01687ec838f17c4268417589c6237a06bc0cb228102f61ad835908b9020630084730be5012605e81750b9200b406b804904a615d408c830705f6071c20481d7074604dc0b3404981ae05d42e480bd0b7216dc01683b701021044894875d0106052c098804901c50ede05e857306a2071e06b81750b9202f42db85b90c02186401680e30106104c2f98489038e0aa60b282fd02d9071e01686d70b9d035e0168175017a16dc40040bd82ea172401685b5017a16dc2dc881d03c6103a05ec1750b9200b442080bd029a152483d918304a615d441540bd82ea172442085b7017a16b42dc86010c3200b407180830822104c1e581190ae615241d5842502960edc41581c3239612240ab802d01c6020c209809b0eda2134154821904f2071c25480d711b5071e0e3818f10aa1634450484d81361db413c80b2908316e4016845d029a103e2a4918304a615d4415808181020eac207483d805a20e636885ce905718042cb8f968b9317240ba802d0b6e20ac0f285b50b722072415c1750b6e18642d685c9005a16d42dc86bb103b145c28c80e304121f2222ec45d08ca038a400c465069d1db600c839383fa038c36883928b9305d42e487098b6e02f2375cea3061d1a7e47484a911d51a6652e903c8b93186c01fcdd30fb61294257803e817b00b423080bd0fae1fb21a7c34f06a2038a2c5c3cb1e42048c0de45498232460a1dac8110dd505d60ba85c90c361a643b64175876a16d40ba43b58b160ed42a485ad0b6e1c24016863b0c02186434f84731d4e146436186ba8a931864890912908ea0e1c7c643b589de17c42a48811076a3e32384c4ef005a14cc29885b903f21c2233cc2ab0cf20ab23fbc8cf094a23322c5c8010fed05d60ba85910b15206e0008e1280930774024458b8b16240a358c6b113c12046677848e900316442c584b111d9) (ReplayFast.packedGroup 6 0x131435940b380ae02e2007c00f00fb4274650400f800e00142ff800f21ce187c1968f5d08a2136c0d7400f894a15ac003832d194e02cc16a90fd00fa17fc22890e7001e001430f87690dee26c41b083371ef61aca0d7ca1d1452019c50d40b385622a4c79f4007801e0b6c18e83c90b7a329c87e82830ad602cc2dd8005035e001c17690a5117d0f2676289f111350c7618e83ad8c3612b218ec2db0d6e329c002861b118a20ac31483c90c12181c4fd84b114c50b6e18e909f194e001416d431d863a329c00783ac8793164413a43ada0123b1216dc3ad05b60f2413a431d863a15aa37ec6ad060e09d218ed0e70732329c00780050c36265c462882b0e26246c31e86291c8609d418e87610ed21fb436486f7032e1bf2099c5f102664752007c343001d0a1e2f8828691f33e4c85082c911f1003e82283170ace43f4662800e921f0ebc01a48f39f6e23cc50649059b8212cc18348ff8c3626b247cd039061923de10587d88a2f113428b4077862e0d0c03b48f389562a72476c4411d4923ae79f856a91c71e4c08282b091af17fc7ff48d38cfe12ac3dd488f911e12cc89e48d18c6e0ac202bc79100ae0512447c98909562592382c1df01c512ee0fc820901890c761ad861f0ec21b7c38f831d06fe232c25888f0863b18bc46c88b7096212ec4ff40b7911e1c1405b831d09ad233e3158a3e919b174469446b38d664052464c2c9229902c654980b0918b0c1c2589146918316ac45547d18c4e390c3b088e1218e22aa185c1f90fa2078c18548bf81060e4245dc71101f11ce60b091ac878b2f3c1e2816489c70a5c70389ea85c31ce4823416b82d6062a165c4e31241033606682e105960ab245cc88709c228f245ac937128212844a548b184522132456d05d14f900c601888fd11ea128447748a1821a11a244dc4610b9e3d7c2dd8e13118e0e42435c8a31122128444d4487a18a121a3e4c86b0f911a361ce868c912f17dc746412382460e2477940538f22014c0a24591983a164244ac1ab149d223e01a842104911f2607181f90f9122363048607153d222e2e9884c910311bc530487d8b56249a43cd08d14ad21de313862b157d21d62d5891490e70374141907290db128c448486b8c6e477a430c6272291203651085ab12411bee37d82aa873b21841ce8a7c8f8f20343e3439d873a2932430c39d144d213e2728a36909b17dc83743c98c4e0f2220ece53156d051e5488147083a13e455648419bfe300241dc43907d5063e0c78ba687f7300477183f987f60ffc1f983f9183d0f966bd8bc907c909665de8259177d0fee1fd83f507da30ba1fdcc2307f63602328c8b10b1e253a215c5470ad1063e0c7825b08550db6171836d050619422bdc57b1f5d20ae4cc8aa91506128c50b481d853e4322400c03b0072000a1f2cd7b20a10a861508c171aea0f946b847ed894a12c44ed467f8fda28aa2c8c59110f5102e277849508c24244205867f1b251fde51784a514411fbe42d84e112491fb6270887c8f7b1ef453684e1111d065e3178e5105b2089c0cb47db94c2139c44b47959fca1e54270883a8f97182451646e988e61ba41c484d68f831384440475d8eba3e5a1d6c6070c0a0eb23d4cf8702520e647ba8cf0839f187c3b087630e76073a3d3cdd105611e168828a428bbf177c243476d94621294512408f8126023c157474d8b3226b21c9c45d07251d2678086d123b2038a39bc4ab12451c8653f84a515491c667f287ca8e271c4c25884ab12fd1c4e4b084a512bd1bf630d888b09561bf2384c4b309562a5a1abc7110acd07be76e8356804b00940f746eb826a0cb482b86eb026d1c0e4ae84ab12dd1bb64568a408d9f18a436746eb84f20c9c0b581ca8dd311cc68e918a826704e409987108dab0e6485846cf8b520dd235dc2792039162e2c5887e876f0d4435d4255876e0952060c5d101811a7e2fd8fc68d3318a47aa41cf8bee073a0cdc4e50335084607882108d23023c38c43eb87d646d2077c62901dd030631680c08cd343dc8cd465f9e561c4a31fc86309c225c215ac2b5095e424a1dcc05b077118f634884ab096229a230ec88509c228ea2e4d1111485170e2cb829882eb05d446c45b98092220a2c9cc1d018616462708a1c8b171374440456d90c6139c4b64549910a139c51244c9875215aa207d063081d075e0eb89ae8987061c1e74357a0fa2a220c1c35703060ca2215cc6718ae318c6754415a18628821b8c371144110363ed905e879318a4860892c875b2a042578ac4873f452c4b943959112139c514437d91be1394428437189ce220a1adc8d909ce21421a5c96d094a25ba189c1eb1ca1092e274824a855b1db415540fd81fa0ab2188c4ef1ffd0c1e48c85a913c90b0e30084ef1eb90a866d48c1307d635b2127c1d30a6504be25984ab1459043e0c18a84817b3d040c5404989c228e2012c4ab09622982002c02d000a009403a80490b6a04bc30b80bd224a08dc662810f0cbd01d62de84ef0aea01d205ec049000a185c012812f1e82093c2dd85bd0b6a0d4c30b80bd0c920534289424f89d602042b183c8849717c4284842a83f70cd481f41bd8c12181c4c641239de6170c211407d859201f202cc05500b206ea050c541204a0e1c8904025800a012409780a106260d4c2ff86170ac600b42f985bb0b7a16d432480bd0246))) (q (q (ReplayFast.packedGroup 6 0x90e1a9830e845f1094386422389da05fc12141c780663efa030c18109da3d9c0db8060832f08ec02b416b8b5622c2087c3990ab902de13e819a801f001c00786ed001e001c05b83710b72043c0078007016e0dc42dc80051c861d7c6c8816b016e001c0078057136e25d444180051c861da437b87610d921ea4494819711c102de003800f016e293c40480750fed02de003800f000a0dfc721875f1b2228bc2528a210c0213bc075833f000e202405b91231471067e446827482d719341b885b908e618043ca90bb1492152c7cc857e821f1a0c52740b789de043c23990671f0e204405b8ee1044609443e440c3a2b21d7a007c00f018608bc19c8947033e0df44a38005039e15641cc8129089e45540b5419f800a030c19c911d045e003c02981c7124e13940e78559073204a4227819e8673030c29242c38bea1bc437988cd0e9508be06185a70f0a003c2d580c300a6243443e416b800a09d430488da8187003c2778601000a001c061816b01d60b0c88e822f0c2e174c1a58f5d0fdd08be00284ef1112205c1a584e1045e28fa161c00512f225f4314833882d7030c007800502d6014c161858c8697073c32285588673185c2e9896f0c7e1a3a161d11d078a185c2e9819f9246182423e416b800e014c20540c3801e13bc3008005000e030c075837f02d64474161819e845f13bc300800508e63ddc8338f87102204a41cc875d0fc62694528419f800a0dfc4e588aa82d70014302863f12f2365c1cc8f8681d73d747dd40c3800a181400780c300a61b54002859308e63f94277860120ce20443ae86ca8187003c00280570c5e16ac06180530d3621d407581e9079a1cdc48c40eb9c861da437b875f1b221d8436f86a1096a0da419c80eb1eee248c891892481d704a45c282f9033e08bc075866c8187001402981c6801f0014007909f018607bc0b585a70ade251c2ac848511b105ae8298a248187003c06185af0859030e007909f06ad003e30d835b0186003c1ca40c382d6001430d834b018619944a3855902562362332c5a70ed90d6e0b580050cca18bc1ad856c8ccb390c3b0871f0dbe0dfc2d38979144a155c442416b800a05ac2b6911d01fe19920b5c005000e0d5c07f840b038e05ac88e8559025624820b5c16b116d071e374886281ff05143c88f6b2302209c07f801d03ba062c8d0867b0a0e107c0e3440b8b5e22521abc00500ae001c302837f1c8616ac3b486f70e8a1d9c3d483570816242a3d4d1812132209a2abc12b05f2155c4ff4767935e255c0958b8511851d1602b886910b6460441386fb866e196e16a865a8ba71804239824b0be516362d7897c82d71634485869b02d514962928972839f17d40e785d30ba2324a23ed11d0fde11f449246e9a23a216a36ace430ec21cec2c987a91eed1b2e2c98f8712161b544bb469b8b56242a348c12b0ab1199649084e710b515662ac85d10bba33c22c9ce4306fe1d843f7826d0c7d16462a988788447153c11144c389ba1f02198c4df0d950a46317829084f30344261424384f2199207fc0ff0d21068e0d98331069209dc73691db0b761b1a02bc057034505ae11483c880af0cac82b824280a709f43c8805700a60074227816b1ed515e6013867b0845068e03b81a286b7251c1ad837e8ac30cdc3114311862e1f620d1c0070622068c2b08895000a44744a388b28ac3068c4be43c98182222c13a43c5a23a24c20d1c31103460f1434d800512a6243449343c583460c4448583c50b36001472187610c4e16421e2c1a30c0213bc6ef83110346242c0028e430ec21cec31388b70ac2431c1cc8f870c7d068e1888007034600142bc83c912a60f14205c80d170a04ac42d43c98816001472187610c4e431c4854311800e293c00389290622008c2c94311800e24a42c98601000a390c3b086270bea1ba418883c88dd30d5c4ba8227062e34922c9c00711c200140d18e430ec21b7c302862706e209d440689751106089c8094591a1aa431a2bcc35b0fa110ae842896c8817272c2b643c9a1b21d2a1e2c94712150e3e7c3840a86af230447042db883e418213cc091012a13520e1ca390b5624920a5c5ff1fca11cc7c3854b002904462398f96800f411400381110296159c2f88f0102d34334231414b800e17fc6539112825f3734330411191fe001a04fc0ed013d043e283841f038502e6315862920da2ac2040c61706a60cb432f86b311920e3a003c111021e001c05c8080824717fc2f98695091d020630b85ff17ca3b1c1db844d0a2611cc8338081225e22ec2a283af07910446087800717ca01d205cc10f0c2e001c2ff87e50172150c1d785f30102165c1408122821f329c0038005099205a487388f30c4e043c4828275025e1eaa087c4c91922043c2b4842b0be21514088410f99220cb41d783a70df609e42cb8137006a052c754810f078a238a141c7eb0af105a600384c902d228d425589e882d3001c2648ca7000a390c3b3874521ce13bc2ff8f5d05b605a41ab88d306fe0c1c255828314610d5e1d7836106ad05a62b485f11f19043e196814b1d5234dc0878169078a2f7c15843c9826e113a1b0c4eb063b062437442db9fca31ac3e3837e850716a44918fb91255095e2a18eaf0b4906be31386291555003e35b8592800f17fc003800f21fa16f412b8617065a0d4c88d8ec71eba) (ReplayFast.packedGroup 6 0x14c42788041078e08243eb820b0052003c31b8f0b011e027c36883bd0b6e104441881610c4a23946bb8d3f04ba348a01dc53109d20104757853709e208241058029001e01e401d809f8a6e14c42788041078e1f5c014800f0c6e023c15886d1089616dc208883102c218944728d711a7a0974690407987ae146c1de8497096e1ca438080d9232210440b08cda808314dc3eb853109e200a431b84090412112c020808f0da2038c16680fc80830824105803b9e163b12014c53109d2098475787d704c23b14606853109e202ac16383f70a6e146c01d862502c23ef4014841080771f5c29b820b04c23b14606853109e213a431b83f702e2146c05582c705aa0f5c0f48de900f20a140148411001a05840ad815504d600b4002883d0e0e16dc18683a1050e0cdc83b8dbf1d52180c0b789bb06ce40cc37886a103b500a614283d70896100c0df80e3107a00a461080410006321c6448bb5085e00ea020c0390082332c67e8777185d010604f8d8b1856093c52f4039807201045e5426b9aea3eb46b9809f190109867628c0d0a6213c405582c709d214dc2048413089636b40b0815b037e082c3eb8de9107a32fc6bb8cf91aea35cc6408bd11ad5093e21984371b1100ee01d8a5e842f19ac04e4215887e171a093c5f1024d06460c88c808423109448841db91520c644d34187868608547c9827f21e642842d88211030e076c071421186860c5c2164207862e081a107c6cb0acd081e195903f21e642841a18ebd06f20bac0e980c483cf08ec5ba81d5a38a07544cf90fb1221076e103831083ab24044cf894e83a3079436c41b38c6242dc13a41a783323e72059c9ab0165066638f86df194a0616273855680ab0cac13e82e7036619dc33c8cc3038e015410d8dd9049219ec80f414f838e15e20a6c6190bfe005478c411b800a3c72089c3370cb619e2084c32d04fa41da034c09520b201a4214842301e3033c06f80c480d301a42e7905901e216b484340f9846e08d401a40f5846e197a078c0f501e2036c35d882f00d202540c3906105b6150c16388c707223dfa07ad089044a03c426384cf01b61aec417816f20b201a404a85ff21a6420c7ff87110aca3d943cb83d11ece123c0948c0112ba1eac17c86e50d4a21c40cc89a903d6277a078d0590dd1039e15a886a81b701a42cf84470aca405c1c4866301b63dfc04a85ff0b42114206dc4471ebe173c04a80db02120aec0df918a81b713a429a84cd065101a621d83970a863c44376901700d2118427484670f1216cc8c5824f0e6501a61cb8f11194e10ec80b86ed012a01a406d861901ce1c6c078811b023a16cc22e81e702ba331418640f188ca03c48b7814f0189039e1cb843b1e22405c0348ca70dda119407a80db0bde02542a18f65080e00bc10b80c50b9a039c5a480f916720e5c78880690876405c376918901b503e630a830503b607540d387bf0225036e7888ca700ba17fc04a854308ca17cc07c821701b60534062411390ae2154254885281eb01747928ecf046a088a078c1850b661172034c3971e22329c21d90170dda150c2ff87891cca11a4239918b020e17cc03482170e360474090830302c501a61cb86ed08763c4480b85430f1217fc23985f30712371c234810d020e04040728e650b2a09841358069231613ac23983b5041e236c089830501e2074424b8d7080d318543df8211060a10e403487cd010e1ee415180f5092e09cc0028a3284e7353466b82bd1c4d09ae1cb8f110712198a130c3971e220e2433185ff072e150c788843b202e1e2423986ed0be61854234810d020e04042ca826111b6232c25586d484c3302c3e68d551862352c1398d62842308441358c2904c22fe2135c26b04be351a108cd611812098c69a411391b6125c2e28289057e084408942bf89322f32144c499199d08461088c8317863142108c8df0072140427e821083a30afc0e88c151a7e35bc63f80391cf1074615f81d1051230146ac883b1a610a2632686f308720fac04382891c050fae63983eb175d0a2614488df0a42341a379cd4f1c7231f2078cd67181e35946ab8d3b1ad210e40784397a0fe44c41cb46ed88763c4480b84cd07121ba633183288547306c151826b04c634ca151cc0704c22fda110c2a3044208e235dc5af0d751b5646a88f5094e23f235dd059210d094e2a582530d7510763cf81ce881f10742078aa48d9708ec2ff90b31fce006234ac0050c0a09d211ec3f91e2e0f920dcc1b9047919b60c08dce8c7b08b478445fb8bf6401a24ec75f1b22473a15bc63d22c103c607882b707d503663448701093a10e43fa80d8883b103c20e41138226335424b8cd289c70b64271466590e6062c87a44918b2e1242326c06300d23042322cfd105f118fe0028622850f17b41434585875204cc2b242ad859237ec19040fd81fa0ab2246c4ef0b0a165c1d3848c8ba7384c7d4851885670acc0e58c188b273d9403691670d29163630690bb0f063ee22c5c10b02c51496304898a896b11cc25a44c38c12181c54b44b58c02434c55e412388e63e1c1d3812288fb1a341d88d26885b23e430c87b0884b24dc095885e881708ac83843c589e604e415c91d486fb267475d898285970b2c49342438c2e090a1adc4e509ba12a444943578b16130c427434b8e121dca06ec0dd01be172a19cd07112f1)) (q (ReplayFast.packedGroup 6 0x25e2028c01f09d200a471f8027133100ae015801b1fda08e2016c12b013d007e04d80d50bda188404d80d5005a0344010854107a200a429984ef09e214dc028801f000e15ac1f1917902ca05b481c830101b6221a00fc09b005a00a42998637003a007c2788027046e199206acf490acd026e068802d005214cc27784f100a217fc04d85650766114c0b2816d060a0e3204dc02901a20144016853309de2aec2f685450c4215041e8856307ca026a028c0d1005a00a42ff80d50ace15ac2f680510f663c6206ac0d11d7e013c2e784670109034e67c81911a1503460168029215d02f66378c7504b62ed204dc9db13ce12944ec402d805a034404d80d50a1a1b442e784670e0d026e016802701be077c0f2850f013602f473090450b460a7c19240bd83ca00a40168e6d01a5026e2ff802d004e0eec287912501a2173c06e8529059e3fdc11b830b091a047c610402d805a184c01380d1005a184406e80d4805b00b404d80d109ee02f428789bb0b7a191c3628a3d004e28cc89580290bfe11c4472897b125e010416c90b31172221c07982f9025646bc51340f38dc61b74366872d052e12fc13787e6817b3a9c068802701aa1b0c0ef80dd208a0b2c194402d805a3a9c06880271d121b0c0ef80dd208a0b2c74b402d81a2143c05e802d0b9d026e003809b0a5218dc01382cb0b9e03cc88c85d281e7026c29485cf089a001c01382cb01a20bac35f86c303be3a5a04dc8d7013503567538e8b0d79026e00380270596035428786470135035601380070596034475385d30b9e3a2c361869681a30354068851901e600ac063801b0566191c795823881e7035406886110a31034e29485ff0c720cb470940bd8a1a143c35f402d8b7a1b12014c0d30bfe00a4296852b0576173c1b98639054e27c2014c0270bfe00a4230852f044207e405e835d216617fc1b5833701e607a46358f5d005a1f1c40a87e105860d8a0fcc5ff1b5502f60fc8201004e18dc29884610442034c2ff8f5d059602f419442099eba08e2079c0d3004e17fc079845f0a5a14bc1cb86110c2618842f784d11d4a375c06e8f5d01373d0404d40f3804e2ea415d802881a73df407980d3005103ce16b81f90412080482280270a5603cc22681f10cc2038c168800714a63fbc89584f71d120b6c19484cb226a0b9c72a85db10c2296a173cf87074e15fa16dc60b0c1e2ab216bc1f904120ace38380071029034e013852f0a5a1184069822186be063a10ac5450ad1063e1cb869281a7080406981f908c20acc0c5801d1575034e003845f041207e40c780d30e160b5a0c7c81501c503ce06980d50b95009e079802681b7063c16d8c5c804f150c2b280db09d23abc2a180271ab9036e2a18ca70bfe18e406d82210b49036e17387e50b9e119c06285430b66159476280db0f123abc10a81dd178d0b9e2a187e50bfe0b1c17383030aca16c475787c908a10c0e17385430fca159406d87890b62173436b91ae85cf329c2a185a5053e357216dca5311ea0efc46a42d7869e0ca2165c21909150afe325890312a2089c4d042bd83aa2d92128c25119890ad64eb8acb03d622a2151c0f9000d0a262a18027046a08dc419842100690a1e0028d9684e70d4c04d42718be2158c2494261800a1a3a12ec45d1071073e1cc81ce84af13c4007424f84d20ce210fc21f0f4508fe6de8566824f03440ef8127006907c622686471bad076e2968cd880972f3c1dd804a81db46546e283e68027387c337868701da121476c801304e106fe2e78ebf0acd05d60f7837c82e71aa416b81f082831c0434483c10026050204ec0ed108e02720b8c71d02e503f6592863881b303640ba80fd044e0e7a07ec0d902e203f40ba90b5213e18bc1978181230e0c9c19b826f09c50696002911c82e342d48f3909e81b3427c06c82cb02e2415485a9165230e2ae419b877d09ee41e20d0c1811ed505c6002905482b700143be40fda06e26d206cc2cb213e136c7c040c989b618bc06491a2815b32cc5e5825b197102ae12b8f10813f17e411f40958e46177a01dc1a51b9500e61838e44805314c427485370052025422384bb084d00a601d80050a620364278803b001e14dc0148f111fb212ea014c5370a6213c427480290076003c29180ad0156027c2e786370a3600e40d089668073000c6648ccb179600e44ee89e5082e297a06cc0ab013e14dc29884f10076003c05680290a460fdc28d845300ba0ecc0018387000a331c6658bcb007210c452f40ab8a6e14c401484f10076003c29183f7015601741fd40ab805214dc29884f10076003c29183f8813f0fdc29884f10052147a01dcdf3007501e642083f8807700ec11280290a6213a427884db07ee027c2a9868d12f6221c51e8079144d027e4bd83f700760894014853109d213c426d809f01fa00a44f380d907323fdc01d8537102a294c055874707b60fcc3eb820909761c1c52b8a5b0a7e182c2b840d9807614c427484f109b60fdc06c8a71113e04ac0558725090d03661fb803b0a6213c406c80fd944e04ac44340d989b602ac3929139144d02ae11287b4813f1a344528ab514fa01e6237812b1e0d00ee01d8df3149a37cc4bd83f7005200ec6f989e711ca163c115847c80773df4014803a808323944bd8227125d00ee82285cf0ad61e5c6ff8c0113cd00a6762803b0a6e) (ReplayFast.packedGroup 6 0x3c112823280bb01740128015067e0cbc007801f1fb201d202ec02500b60174304800504c217744228e9921ae33c202ec015004a13bc300801f01d5009601284a5144a020400a8025094a017402d85a704c1020600a8025094a0174014805b14f6433c1304025810200a400a805b000a02e451880bf01920094416898b04ea047c08d888c819303243ea871304ea41c40de811b844a095c22d40c98ade102c2ac848511d102e630d80810052005402d800501722a844158aab14ca25e407987610b32066444c40b981720dfc05fc5a7145d02e62ec872114d2169c2b784850ab1020600a862b0c5206bc35b80be80bb24b435b8a0a8053007c00ac07d000a0054094813500ba28c401480b880bb005409a805b000a0174014907080bb017431480150252016c0028081029628ba040c2750ab2149202ec05d002a04a40028007044a020405cc4a90c1219144b940818ff6164a02ec0150252016c0028283111e15642d38111000e089417c86e70ed2390c4798081000e16d4112805d0695020606482dc802b016c002819f002a0204112812305060a242d3841d001d020600a819f12e63ddc05c805b000a04bc08f4015833e25cc7bb80b900b60014003811b044a047c6e08c91046e08d4196806d092200541d384c30102187c4798a2d00ce28da0cfc4b30952276c03684a90966276c02d80050246089410d41239eee02e4300805b000a003c00c823119220e641d5822f0246094c20e819e8467001410dca3120e228ba091c05b000a048c0a5c4a9025f423c5214123946215bc517411b853213cc7bb80b900b60014003829d044a223c08f8905066a44dc23b8475054504464f080c989660a22038c32d2236446476381df025d016e091805b019201c42cc871280e3048c02d80c90c36044403886050436048c02d82010192136c71f8025050e272c11941118b3220aa038c21b0192048c03886b70e4228d425285d9139623c2038c0710193048c2b9805a80e301c4091801f082901c60388943017f2a3c2528a6e80e30014038848109be01ec6cb407180b6048c50d84ab0b32276202dc07100b6001406486090c3e1d8439d80bf0c39032602d80c900e221944e5885280e3016c038867e81931384515407180b6048c2558071019213843d680490ffe164a038c0710193007c3de40718f7616e43c6859280b7016c03889e5095628c2038c05b0c5e01c429e80c90052046a064c1230d6e001430d82b71eee3e1c0948399134a3eac143407180b6048c35b8071003e27842558aa480e3016c0888f77025211cc07987610ebe1b7c3a88d91019201c40a5828e80e301c44f084ab153d01c6003822500e10446091801f0049016e09186b709b6016c304825b0c023f947bb84731f0e04a41cc83a30752003c18e83c30bda04441328287051f25d40078225201603ca132c00f044a00144bc8a4b0c5e157a088c62f149e0a1c08887e3159d096e091825b003e0dc212dc1230d6e096a02dc1230d6e016c10d87db04b718bc0078549072a089429e811a8437007c091405b8c023f947bb84731f0e016c1cc83a30752003c1b080350786086c3018a2f0c5e0a1c08887e3154d048e12d8123096612a41ad826513b5048e12d835704b6036426d80051fca3ddc7c38129073209941418973134a0a240038123044a180c322426581b23e1c1cc84731eee3f9430083a307521724007836121b20f0c301828684b7036486580d904be136c1328283053204d423a8477092a0e640d987cb050e096c144d0e313c1099606c825f01b20a7488488290f960e641438a4084bf137425490cb1455096e00380f90031096623d825904ca097c65542518c62225c373872a83530cd40d4424b92f20014823423d800a187a11cc4fb066102fe0149046812b08ac17c80bf012a1b92110c5a70d290846315867283f3422c0fc4209865e13cc2398fe11ece06041c4909b1ed6454a04dc7e5013507e62d5863c83b7061c88a410b8216076a0d9c71901b10446300811083230cd43a4418f89ca0a34147910282db007c4f0411f8bea06ca079c0051c850376661818a81b71a0405ec29f11da173a058c3b70a2502b62c289ac813f009c4d6409b851202ca02ec6070c8900a6112800e804f0ea4788401f8052007c2748e3f00ba007c27480d109a21424013407185f225da02ed0590135014648889370422027a013c01f09d217fc7ae801f01a2401400f80d100a213a40138071072e134427b805d0c2a294c4728a5713ce296c51985890b19017600f84e901a245cc038812300b901c600f84e90052009c29a85071cc1017631090bd004e02c400f84e901a245cc028802908be119c1cb818f23d613dc28586c504a2176c4728a5305b644ac2ff8e55069e44bc0c4830f0be60c5445d854502b2054c06d8589047a221c02e80bd015a065403840db90c22862068c4731ed90146028861b0e99026e00f84e90052009c84d907f0a6901460038027003e13a4068856504963fbc2a285f11fee026c0288629000a421c26890e70a0e398423084670cfa08f437e40d1800e017404d85ff003e13a40148e3f228a082204dc01f08e63e3400f8805000e11cc11280050bfe158c2f986030c3e3ddc3b081290dbe0be43814051803e01443418027003e01440038473044a001480290e70c3e1d8436f8f771a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x32e2ff84f51eb9031e2a1883304fa3bcc22b8f7e809b0014026409f8c563c3204ec1cf002a45a2037c32d04663b7a01bc22d006d00760348d5c803737cc00e85bd0c2e16ec0378be500363b1c1a982430b6a144418a845d02b20e42037c1c90b6a331200ec01d003e12b202dc3a70429007600e84c91fbe164c00ec01d0c2e16bc00f85ff22ce2edc063805b08e6027422783af06c21c4411f803480b700742e7801f176e041c2da86110c2e17fc02d8567000e17c410f88e480b716bc165801d003e2edc0658f4104e500768b3801d22fe0ea45c985cd08110076037805b0c2e00744f8809da2ce04dc2a3809c80df04d4037409d8ace07b42b2406f8046016e00f85bb114218442d791671b8e016c04f833d00de03844f391670b76007c4508f5f05423afc0df88c70ad6151c6da8183121d01be00380051d7e0a846b88d75197e32047d6843100de0272070c0151029016e00f86170b76007402d802303c1027e00f85bb11423d7c00e80d11bd2027a068cebf0f2e15aa04fc01d0c2e007c7bb81651f52384c17e9028803b16bc04f85ed003a159a04fc5ff21d60d24070801f01a2027c1d383af0bfe19242dd851303c62af42b385470e2204c409340d18122375204fc3a9003e034404f40e18b5e16f47da865481a70c5c0ed40bb8b5a0052058c07f0ec200142fa874b06fe233a051c4b3143d01fe0e38005047a18247218a3480f708ec007404d823e17442ee86d2807700ec32940178076005a022c03b0c9d010e00f832d207e06f403840378b5609a200ec2cb0ca9006e1a98617003e16bc54c85bb0161004e09582f900f63f42004cdd11902004c06580cf01ca041c08281031aea356c01b807f003a054400d8d0b19ba149c6408043031a034c0e58dbb097235cc21780090e2a1152004c70f1c6a106400484428087070435580451dca35aa00ec01300fe00dc0818d0b020a041c6e88cbf003a01bc6408cbf1bba19c43578d750a4e3b9c0e28d771dde36ec6b583ed04d500de6b88013020e35d421881031a1604146ad80e51ba201fc29383e1119600dc0a88cdd093602ec0e0814102e500de6858c81197e00746ee81710ce900766ad8c8100370a141468ca31c763492009c0850f2601346b58cbf002635dc00d8d71070212141ed80ed042633740aa8d0a8037004c6bb8085009a00743c98dd1003635ac65f8485190200dc0aa8cdd232a1a2c38786850e6a33e40e9818b1b7612e46b98383086e106201bccbf1902342c0e285210f0d006e04280210036371a009c0850042004c7768d70802719f46e88793010a0074010804d006e004c65f8d6b1a4a12141ed82311196257c115856b13c100de65f8d6b19020634037819302aa076467c8cdd03161d5c25c8d731dda35c41ed849b0b81004e04280210086004c6e38d70802702143c98d6b006e00746e88c810702004c6ba810b1a1603a40518cf903be062c3ab84b91ae610d410b84188147374464080850f2635ac0268cbf002635d40858d0b022a12145e24043889210fc6b880131ae9006e042804d0f26374400d81b1040208c431284ac803706340708085009a32fc3c98d6b0cfa349401b801b1ba232042258d71002635d40468d7701e619bc09680a30086342c1428d5b03fe0bb2079ce2f07cd004e3c98d6b010a013465f8dd119020f64009409f9ff61dac1958d18811b10fc382408b803e21e2044c5831f21015e00f832f030200642a1820f064d00ee0d7803b0ec208f4303880b0b6a06bc01d876101e6015c11e4087a2ce15e202bc609106d00ee3e780570e5e1b7c3648089011a021c04582090076027c11282f905e604a42f1844f0f8a0a6c0d187fc813f08240d786c9010e022c04f403b841206bc02b86c9010e022c01d809f800e201c1ea87c480770e64112822f100e1a840f7803b035e186c00f8803013e3d343c5422f835e1b7c17985e10e7600142ae420980ae06bc19687f909520cfc40141cf8136268a02bc0570fe5068e31784c080af015c04680890e5e3d1c35081ef010e1ff43e783fd03421e2a02bc05704121f1411286c90076021c045829505b21e9202bc8070d9200ec043808b0f8a0f5478d87a08077015c0d78235000a068c01d81cf01e608bc4254235830e1f7a0d1c03b035e03cc02b81a30fba08be2da822e80af06bc01d80f300ae071c42441a3844a08ac11681af007603cc3ef87c303461e6a02bc03b035e08d402b801f007606bc07981af108612a441b4235803e06bc3db84a90f5d08be241880a838f16bc00a40578b6a1414405403b8fbe1d84117803b21d21d4435088071e9e022404391e7030e1e644bc83fd104500ee02b808d010e061c7c990a106860fbc40e823b1986071c815908703a62c0c01d818a80af015c0d74233803e13d2117c207035e001c10dc3431f260cac40e90808413001c0d741ef802a06ba0e7d0471f063d3a0ded11b098a3b1a0d7cdf3102506960f28514833f242c0d0897082d7068424e89b28297154c11d41238412113a08dc1a5000a048c08d84a910ca048c2d581ef2212097c0e74123834a25ca08dc11b044a0634007411b800a44742d583c909ca25ca075c887137607ac52240c99cbe0ac205fc0330a9e09ec05cce7d0b49020629d858302d501762398e8a80b71b5c2ea4025803e08ea00ac015004a017402d801f0ae6) (ReplayFast.packedGroup 6 0x29c230846500e610fc31982d101520344049821d059202342d6901a81a318cc03980a7087e01bc2308465015218d4190409d8c6601cc224806f014e1194230809d0153191c16981a4813b027408c85e70629027600085cf00e6078c03786330bd61194230809d0a2d01be03780db015101be054806f014d02a601c881f15ce0fcc57740738bfe180403980df0072034406f803900e602a48d980a681bf037c05340d58c0217f403e4073814e18cc2fe860115da035456c8499035a2b5c06f84ad00e614ca06fc5fd0c02118403e40d595ca2bb405386330bfa18040ab815315ba14cc56b8521035a287c24b8485095a2ba42008ae6814f00042e7407382ba2b92037c43d00723b9405440218c6a17f47e9800f1029000601080a700de00e42ff85fd00020014328402180de00842bd80d4804301cc03785e90bce037c8908aef004236c206fc06f1f5e03565ce85cd01a901ce2e6806f00e600e42ff860107620fe206dc0390bfe1804068c3b11859029e2ff82850476029a054c3ff07ea2e5a053c0a9050a1734037803901a22e845848dd103ea2bbc41280a681a301bc01c85ff0bfa00140ea8af916e2374447d40a98b9a0a1406880db058201bc01c86330bfe18045ba80a917420a4c0e382bf171e199c7de853901b1036e03785ff0bd2179c2fe82550b5a44cc41a824681ab00e42ff860117420f6441f40d180de17fc30083b101a201bc2f480db01aa36ec2d2806f0bfe17f430080150d19036e03783db007103565b6828b170103465b5828b16fd01be0f9806e8197103445640c38bfe17f4300817500622084115840d154501be06580db01c203a407280e101ce03a4070806f01be030a037c0e101d218cc1e585fd0bfe034406a86bf0e0e01bc47e8ac10b6e160c52940e980023c2a073c00101510386073800501c2005440d80c481cf032c06dc105021a1042065c0cb058e036c40d844b118e1dc42d6839081b7032c06d80e581e2030e31a831701860b9416f834503ee0de2070c317171d036e2ff8001032d032e00a86330bce18d406582eb0796034406a80e100de1c1c1a48d190c9101be2ff8001047617f40ea8ad30c02036c0378aa31322299c35a894081c317f4522406f8c6a13fc0378b7281b717f43008aad150e128456540d58c0217f407340d1800218cc1e580188197032c08285ff0bfa000411d81d5015204645b08adf04c62392065c44b103618d407186db058a0c82061c5ff0bfa08ec15e40a98bfe17f40f340a787e22e5a01ccdf30071028e05380a923020d3c7b5867b02fa153201cc9e7014600e4061816d0bea16742a9807f0ec21ac43a540c393ce028c01c80050186278403f87610e76032c1258979044a3ff42158573001d032e4f380c301c22782061c01f0073030c4f080cb0072136c0fd87ab0071032e051803900321eaa01cc9e70146032c2fa859d007201fa065c0c313c2028c01440c393ce028c03f87610aa617d42ce86b10e96036401187aa8147279c05180cb01a203542fa807f0ec6167406d86590c0a1a748c08337018503864e588ca81b7246426d906b0d590356051877a81a3279c05180d1019601fc3af8d9112321dec4ef91810b5a068419b89e30aee2772068c0cb12320eec2f48001104e06840a740cb80fe1d8400289e104da2572051c9e700fe1da437b80a3003e26b4465887113be081c18989a88147007c4f381cf0ef100b6273802c80e33da43b240258b5e009202cc4b10145009602c8025066a458c038405980320096012807f0ec2032c2de85750b76007c278833503220eec7f880010406038c02c80a70499032e06880050e76007c35b85af1f76032c2fa91550e95032e85f893f2186032c82340d1800a007c35b85f5101a03443a5862b1439034685f841504da2482012c00f004a16f430b86b70b6a003c7e083530d65032e20a84df21e101f603e8364818f18ac45740bd889a192205ac009054102ae10780aa810f02f42ff8f5d016a00a42758086817b150c01440b5805202863f280c6813b16ec40c87068053007c1968043005201be226879c805302d42b2802900de027430c80a0813b00a405a85650ace010c2ff809d017a459c1c5838d0ea63bdc17f89ad0276059a05ec3511922159c03b801f0bfe03e405e8dcf02fa0494090811d22e22a4c07040bd817a159a04ec0b50ace010c06d406f865a449415680d50aca4494648814c805302d42b283a501aa159c830832d224a00a42db806f013a03d413c80cd20ae097204ec06f016a007c7b280ca80df02d40148567065a3c3c231817d064e0a9413b81770b6e0e4a014c0b50ace010c19680291e1e118c0be80bd064d00a605a8f6501aa41848928c9108c602740378028813b06241e74029816a3d94014809c816b17b406880e50bfe15042f8868104ee03a405a9015065a415c23181890d6503a62a080d10bda15142ff85f10d0209dc05a8621224a007c07482370ad60ebc25640e9865a19a418a40e581a2405419690570bda05f423186211359034607280cf065a415c2a285f120c237cc07480d109b2062418f80f911d60aba074c32d20ae17c40b489ac81a317fc7ae832d20ae007c068859309e9034607280df00ee033c00f820d1be6151422085cf01a20aa437584ac81cb1504021832d0399038633e820d02c500a600f80291ff1)) (q (ReplayFast.packedGroup 6 0x150c7ac80b880af004c06c840f097e47dc44040559e8217b42a38271096a18dc332400780ae016400d805900aa146c0338019000e17d448388b310b21b3c3b0807e80cf001c2d788e680b3015c0e78058800f015c0038067013600a2033c057000e268c01440598052015a003c055095e015c0038fdf00b2015c30d8851015a236202cc05500de015402c87c700ae164c25788d880b30154272800506fd015602a8057801a238202ac01f11bd00360e38057001a0154196833f146a12a45234057802a001402a85612301003602b80a700ce015c002807f0ec21cec02c8225208e0034512406780ae015405f807f0ec2016411280050e76411c02b806712f2003602a85530019019e002807f0ec21cec1129047018201542a98199110a003619691811ed603240064057800a01fc3b0873b00b2089482380570e3e1b7c0e38055013e019c4de8957136a26e4039816b10d1019e02c8225000a01fc3b0873b013e071c823871f0dbe0154033881712fa296403982f31112175c05191810df619da033c059013e03640338059044a001403f87610e76027c82380550ed202c43e984851de102c64b98979016e218a033c22500aa0cd4002807f0ec21cec823828500ce25cc4bc8239033d019e02a833500fe1d843b486f70dbe0bcc77885e30252122400980670c8213ec516409f80ae001403f87610e760164112904700aa26bc50f807f0ed200140e38a29144a460413e83370336400443d81a10025016604f803900b2015405f800e813f003c2cc809f00aa003c78085530026036c2d38055001e0cd403f81c70aa600840978a5909f60cc4512409f80aa003c19a80c280af01dc02ac0550aa601ea02ac05500ae0cbc04e81c70aa6046c06c8005127220341bf4055865e04d43bf8019024616bc03f87630ec2004c002811b0bea027c02a862f00ce248a04fc09f124d015e23f85f500ae001403f8761001e089406080b10d3615b43a540b180fe1d8438f86df000a447442d8073830a139c3484057865e052c039825709da015c0094073865e01ca02bc07f08fe03640e384b9016206ac11c887c8093015c02440db838e004c0588415217e137c4e588d881ab035434f910281ab18bc14890210d461a946f286f505f2063c1b440d183423dac051801302de19dc6fb86f10dde1cbc6c890650ea9012e11681f88003000402540cb80021542064c00108a1030e0008d14817f00041dd40ab80023bda054c0012225029e00090b2813b00041a3409380023e62048c0010a9502360008ffe80e7000431c405592fa09b4498403f92a227ac481403d861604f2012c03d03ba134a010c0a30289004e6f98013004228fc51e80230049008651e802100e600fc03f87610e76001402a904680e728f401f80210b5218ec05882850b2a004c00c801f0ae61052010c925007e165401480730b4e0082039c001002642cc51e863b00e62abc88080b080e700fc51e86270026008c06c8220807f000401f8013222600040098073007e28f403f87610c4e17d485980d90092070c3a5407380021ae4009403f800228f403f803f00260eec03989cf02d62732039c073147602fc0098335147a0014302827d02264602039c04d0025015611488dc809f000402a8dca809b26ac01440498a8602aa009c0131be628f2009c87f000a25c4024800f044a004c50e4049809e012403f80050ec2003c11289710dbe1cec77882f302521784087813c8093013c046804f00e6013c00f804f09de00040078049044a01347ae81c2811b007c4ca408380023d72039c01f1139013e6f98073009e26ca039ca37147a005403981c7147e01fc3af8d910106227408d885d23023e2c449408380fe1da437b8ded066e46042548a8b023624ea039c0150a3a009c037c4b30071013e18d803f947a00ae0c38014804316544928029147100361a880dc80030034000806f00e618d40af81590c6603f459d8bad174500360378073007e17fc01585e7000205843198533001a00842f485fd0c02029c202857d14a6032c2c18030800301bc0398635007e17fc11d804f1e620004064815901f63f6400685e70d860c5201fc03f035a020c094802b00e601bc319816102b2052471f8820810700ac0378405014d00fe010807300de000431985ff0c6a17f40af8b11162e03f413389010aaa2c7439c80c2805701bc0008635007e1e9c015403fa3d201ba015c06f1ba201bc039815f005600e401086330c6a17f430081bb007e020c0468b4d15f2065443681ac811b00842ff85fd03a9020e0008b11162e0a34001403f807217f4300893709462502015c07302c201ba010c07300de058401f844d038e000431a8083005600848184083807e0234094809100e601bc0418159089a179c3618315001a0b4407181df23a2003a048c08d007212ac0d6408d800a01cc04986330c6a03f201fc08d00e601bc0488093014e101401f800517462e7424b81ac807f18cc2ff86350bfa180401f80fc8127057c0374091811a18041d6408d8c6614ca039c0d50bfe17f430080a708c200e45c783b1170e00141ce406f811a18d4191807300de029c23083e908ca10fc0f2870700790236039808d099a11140ef8e890b5e109a046c093012201bc03980010b9e1194166808c812718d404e85e90bce024c2be80730b4a07c4190409380de) (ReplayFast.packedGroup 6 0x4602009c08f0106004a02ec0250bf500f6034812b00c1002e18d803d01be002c18d812b01b5002e005831b0171002e0948f2d06ee01740058f85015e029436140af866604a479680bf040a13c40da8377015e033c0ef800f04890176171820509e20ccc0da86c1070900f6094800f06820d6460c803d00b9033601280db019317dc12840bd81d201cc27c807a81671374061403781b6037403f8627006d019e3788066815b0f5c22c403987ba00e2051c3ff007102861df80388137129c01c401389aa004a04bc4d70025024e20f801281231084009408f8302004a045c4790025020e276801280f313ac009403d89de00f203acdf30159019e728802a80a7106c070404b81b6030c05c8025018a03ac01d80d48087394402f403b8c4e00a6007807e804b039c07c802902163f942398091004a15fa014c0e7003e0014073810b0d6e03e42398029021e00ec1c78c19073204a406e804b01b500ee08780050072160408780050a76042c01480f90c5e037406d822d0ab61d0c37391068053136c041402588f2024a00dcdc30075003e30b8353017a003c2d78ec7076e2f942e785bd01c604142da839100f200e2007c00f0b5e3b1c32183b6801f16f42da800f17ca117401c85af0036010c04185cd176e04048f888d104de0894308810f001a00142c082e080371844007801917ca117401c85b5021e003400d80e7000a16040869070801f184400780e500e9003e308801f000a036c00780dd045a16bc01281790171009630886b701be036c00685a70422004a007c5af017e003a010c0db045a037200ac33700ee022c00a8021001a18a401480050bee169c041917509b60332010cc9106a2009400a832d23ae00540648c910146014c0e7832d06a243b200ac08b065a0cdc03b80a1011e005405980050b5e019c31680df01b60084078406781420054059800501160cdc03b80670c4e026c08c8068802b00340148629002a019e03b832d0192028415582af012e0b540458067065a032419380a10352020a050c35301160cdc07680a100ee089404d832d000a3fc406280c300fe037c06d80f10342004c27d80d081e3031407581a70171026e31385dd020601a404d86e103420442076c077066e022c01480ed002a03cc064866d01e103ce72a80d9019903c60098029002a03b404580d901920cb4193816f01f603c425f878f01b5019e72a80d9066e0c9c3188d9d02de1a9c03380f30339032613e800d005200142d387f1011601dc06480e7001a18a419b80cd818a03ac73940c984fa003401480050a7a169c3f8826f0116008c06c86988117022c1a880a7065a033437f85ce81170d44174832d014e033464880e3065a032400980a70216007c00280ff0212022c06d4109803e00142db811d021d022e315808b0456017a07fc32d0192029c00f8109198603fa045c08b049d04762c1805e823704ac05c4119845602c208ac1eb01a900160028a4c8227001445a408b800a022a075c00501d5014600280508223001415a410f800a294a086c00503a9010600280408217001445c4107800a1a32081c00510ed03f6002859081f700140a340f9800a176a07ac0050b7d03ce002814281e3001437c40ed800a2b42074c00521f1039e00290da81cb001440a40e1800a264206fc005144d0376002892e81b700144bd40cb800a28ca062c0051375030e0028a448183001440740bb800a215a05cc005110d02de00288a2816b001442f40b1800a2422055c005126d027e002894a813b001448b409b800a275a03fc00514b501ee0028aac80e70014565406f800a2a1a034c005134d019e002886e80c30014454405f800a239202cc0051281015e00288f4809f0014488403f800a219a015c0051179009e00288ee803b00144484015800a21e2007c61706a62a641db85b5065a40540218083099606f4065818a801b001452b400982fe004a003c473002500160e38015000e00144d58048800f0014197809d000a0cbc82b8015030e02ec0038027003a0b24140827f001213b40c0918703720cdc1a8800f09ee088c26a80610572195c20f836f0d8e017c0ae8a54801300ac0068015000a002403f87610e5e009c0c3840f001e0cdc8c2816f00ae0eac884402b801a0054002807f0ec21cbc013801d05020cbc82b8187081e003c19b918502de170c02b400f80fe1da437b800d02b6003a00ec015030e00141978321066e0072013c32f20ae09f40519073004b19dc2d886d080130024002832f001a0274088401d80fe1da437b800d0c7e003e01f89d4801323fc002c005010e071c00a800500123fa40274009801a003c0048720801f01fc3b4800d002a001413e832d0012229c4ea819b067e2b0a004c015000a460419b863e800b01ec00a8005001216bc6ae8069066e188c4be4009800a02ec003858712ed001603d8025005601fc3b486f7000a005400381d713d60cdc00e4005801e37f40128007044e01fc3b086df05f204a400280150fca02ec013803907a2016425a90d31c763ae4034841f05fe0c24004834e80b3003c6fe805900290096002801f001e009400a85af0c36357403483370c4605ea012c225017600542d789ed0ec21b7c17c81291e8237f42a187e5004e00e41e88355096a11cc27590d31c760924034841f004a0bfc05580c5001302d4004858a80b3))) (q (q (ReplayFast.packedGroup 5 0x24015846100ee08ec086851b1caa00040af8c9d1962000c07b80df01b6017c06582f9005a11b430680c101ba02e405686dd001a026438e853d0e8217941cd82f105de005a015c025003e007403b802704760434002800b020e0ec4657815f17d2037c06d805f01460252013c01d004e086c0c3801c804f00ac0ba802b004e00bc113801d00ee044a017c013003a01dc5b3802b01b2395400780450e961d6c2fd87810e9e00bc195818703b6003430c8034805b011400f8005003a002c17c86e30e7e02242d6810e805723dc00e40278056007403b800f0162189c0228031003e002c086805d003e002200ec0db00260044062803b01b200cc72a800f008a0144016806f143e00743138375004d00b60169095016d00ee06f80db003e0014019800f008a00ec0048627004a00cc02280c9045a0044028403b805a00240304033818a004c1cc8e55001e0114012801101be00cc024803b007e00f402685fb022a089c05d404d8942013201ec00f005e189c01e403f8942016201ec025007a425201dc00f00d200fc027862706ea07ac03340338022036c00f810d004a00cc022803b0bf50136313807a809325cc00780730c4e02dc04f80450d6a19cc00282250ad5009e37881eb1ca2009a022c01101ea007c03e403d8256045200ac2ef0089004600a868104de021c00280a5001a004401280ee806b3e5408740338236037a017c03d00dd008e3158079011900660178dd9043241cc8dd401380220124004c08b00220cbc00280a7004600640078009002604342d581390bee18ac32c873d08d602f409c84f3018e05bc15c82308027004c04180da8033004405380190b5a043c05380230022006404580050b5617dc197800f1e1e0024315877501021cc40198053002602c4305803500e20f4a01ac0a7011601344b94033805e00cc2a7803480a7029c0118005011600243158f0f00d6014c4b9406b8b2e13cc17b4053814e008c002808b001218ac863878100a601a2011c0d90022006405981b3004500d601a82810b4a111c035408b80220372011c32f011e001c1e284f3065e023c01182f5069a3a12041c01101ba013600484df0c56013400285ab045a032424285fa809b0044024c0490151004e00880ab001218ac01380a9014e012400980d9000a02040874013802216b40544009811e3c3c053800f00220064026800901261134009404d865e466416983248013020c008801900460cbc17a81fd036e0f7c01a83270012035c0e840238116024404b4011801e02fc008808f065e005419140118022005480a401182de01fc0268005018613ec05280fd0046004406f40a5802a) (ReplayFast.packedGroup 4 0xc062400f80220374014862701ea001400780210199003e0148003001e00940028001002a07a407583cd007200da00ac0f50c4e00142fb80030c621bdc02180c48017003c03f800b00060314313802501ea00142fb90d100ae189c01280050bee0004834800d80f2001c17b80da8017189c07a8003004a00142fb8001013a016405a8e730c1a33a40f4865d013e13dc3d9400380ee000c30c80d2800701dc0018001002a3f7c0058075001a1d6200ac0030002132402d83d1021e032c0508041062e3482005c00b1fbe0052005c003001e0004005801f0752017c1d78567194e151c5498cc5010a2edc1b687e8802b000c000800b075226b47a08241001b0cac046801900f1002e000856b0aca3c447ef813300a9000e002810f023a000c03b80f48007000403b810d021e001429d859b00460094426400180fa0074105801f001200ac000800302760ee48d2400380be007403b801f021a08ec0058c9d001200ac2308cb101ee00045de80150006036c016800c802b007c00e8077004e08ec00580010656002419e837b05f60962001c01f000a14f4031801d00ee08ec004802b08c204340058cb1001e01fc313851b1caa200406f80db01960be486f846d0c1a02b436e839b0bca1c5c17880148003003c00e800b003e0014013807f0c4e)) (q (ReplayFast.packedGroup 2 0x1b404d40058012004406e8007000a17dc012800d0052032c281801508e2031c313876f0e4e1834007849f022e1cb425e800b0676036c03285f70c621b9c11690ad01920bcc023838305de006c09f400b8022002a006c01101e9001e0088001000e0a6406e8029000a189c012800d0001003e004800e802b) (ReplayFast.packedGroup 0 0x37cc00880cb000a007c00980dd00060004061804b0252))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26520 : (runProg 6 (evenMask 217) (s26520,get4 s26520 0) p26520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h102 h107 h116 h118 h119 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4526 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z797 76),(R Z5679 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1845,Z6822,Z1845,Z1845⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z182 76),(R (R Z5005 u38 38) u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1067 93),Z5782,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u44 Z2147 44),(R (R Z6999 u28 28) u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3390⟩,⟨⟨(R u71 Z364 71),(R Z5181 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1375 91),Z6074,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2408,(R Z7409 u116 116),Z2408,Z2408⟩,Z3642⟩,⟨⟨(R u93 Z635 93),(R Z5375 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1663 1),Z6466,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z7810 u116 116),Z2669,Z2669⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z5711 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z6860,Z1914,Z1914⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R Z271 u38 38),Z5036,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1105,(R Z5803 u107 107),Z1105,Z1105⟩,⟨(R u44 Z2243 44),Z7070,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3452⟩,⟨⟨(R u65 Z424 65),(R (R Z5258 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z6150,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R u44 Z2461 44),(R Z7524 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3710⟩,⟨⟨Z679,(R Z5407 u90 90),Z679,Z679⟩,⟨(R Z1735 u38 38),(R Z6682 u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u119 Z2758 119),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R (R Z5732 u38 38) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z6891 u28 28),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z5115 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z5841,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2320,(R Z7143 u116 116),Z2320,Z2320⟩,Z3517⟩,⟨⟨(R Z515 u12 12),(R Z5283 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1579 u27 27) u29 29),Z6242,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R u121 Z2535 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩,⟨⟨(R u7 Z710 7),Z5609,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,Z6737,Z1787,Z1787⟩,(R u119 Z2863 119),(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4940 u90 90),Z88,Z88⟩,⟨Z977,(R Z5755 u107 107),Z977,Z977⟩,⟨(R u120 Z2073 120),Z6932,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3352⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),Z5978,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2358 62),(R Z7276 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3566⟩,⟨⟨(R u76 Z589 76),(R (R Z5354 u90 90) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6350,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2586,(R Z7716 u116 116),Z2586,Z2586⟩,Z3859⟩,⟨⟨(R u71 Z748 71),(R (R Z5657 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1823 44),(R Z6791 u116 116),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u57 Z2946 57),(R (R Z4428 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4532 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z802 76),Z5689,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6832,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5011 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5789 u107 107),Z1079,Z1079⟩,⟨Z2171,(R Z7029 u116 116),Z2171,Z2171⟩,Z3422⟩,⟨⟨(R u71 Z368 71),(R Z5192 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1386 91),(R Z6094 u116 116),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2430,(R Z7442 u116 116),Z2430,Z2430⟩,Z3649⟩,⟨⟨(R u93 Z644 93),(R (R Z5383 u90 90) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1692 65),(R Z6542 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2676,(R Z7835 u116 116),Z2676,Z2676⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4596 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R (R Z5716 u38 38) u102 102),Z877,Z877⟩,⟨(R Z1922 u102 102),(R Z6867 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z290,Z5056,Z290,Z290⟩,⟨Z1114,(R Z5812 u107 107),Z1114,Z1114⟩,⟨(R u44 Z2248 44),(R Z7080 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3469⟩,⟨⟨Z440,(R (R Z5262 u38 38) u102 102),Z440,Z440⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6178,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2482,Z7547,Z2482,Z2482⟩,Z3725⟩,⟨⟨Z687,(R (R Z5587 u38 38) u102 102),Z687,Z687⟩,⟨Z1752,Z6716,Z1752,Z1752⟩,(R u62 Z2781 62),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R (R Z5738 u38 38) u102 102),Z940,Z940⟩,⟨(R u71 Z2021 71),Z6895,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z5125 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5849,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,(R Z7161 u116 116),Z2332,Z2332⟩,Z3528⟩,⟨⟨(R u76 Z520 76),Z5294,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u93 Z1583 93),Z6262,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2547 121),(R Z7625 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3793⟩,⟨⟨(R u7 Z719 7),(R Z5618 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z6745,Z1791,Z1791⟩,(R u119 Z2869 119),(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4980 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z5760 u107 107),Z986,Z986⟩,⟨(R Z2078 u102 102),Z6939,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3359⟩,⟨⟨(R u7 Z336 7),(R (R Z5148 u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),Z6002,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2377 126),Z7293,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3610⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5358 u90 90),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6366,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R (R Z7739 u28 28) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3864⟩,⟨⟨Z758,(R (R Z5662 u38 38) u102 102),Z758,Z758⟩,⟨(R u44 Z1827 44),Z6798,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u121 Z2951 121),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4546 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5696,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6841 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5019,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R Z5794 u107 107),Z1092,Z1092⟩,⟨(R Z2186 u108 108),Z7055,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3428⟩,⟨⟨Z387,(R Z5206 u90 90),Z387,Z387⟩,⟨(R u91 (R Z1390 u89 89) 91),Z6114,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2443,Z7490,Z2443,Z2443⟩,Z3670⟩,⟨⟨Z654,(R (R Z5388 u90 90) u107 107),Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z6594 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2686,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4608 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R (R (R Z5721 u38 38) u102 102) u107 107),Z885,Z885⟩,⟨(R u7 Z1984 7),(R Z6881 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R Z297 u102 102),(R Z5071 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1128 u118 118),Z5819,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z2256 44),Z7090,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3489⟩,⟨⟨(R u76 Z470 76),(R (R Z5267 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1541 126),Z6198,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7578 u28 28),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3739⟩,⟨⟨Z699,(R (R (R Z5599 u38 38) u102 102) u107 107),Z699,Z699⟩,⟨(R Z1759 u102 102),Z6723,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u120 (R u119 Z2854 119) 120),(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z954 91),(R (R Z5743 u38 38) u102 102),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2052 u38 38),Z6910,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3322⟩,⟨⟨(R u71 Z324 71),(R Z5132 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5871,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z2342 u125 125),(R Z7236 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3545⟩,⟨⟨(R u76 Z574 76),Z5302,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6302,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2556,(R (R Z7650 u28 28) u116 116),Z2556,Z2556⟩,Z3803⟩,⟨⟨(R u7 Z725 7),Z5630,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1815 u107 107),Z6764,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2938 57),(R (R (R Z4272 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4991 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1044 u29 29),Z5766,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),Z6960,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376⟩,⟨⟨(R u7 Z340 7),(R Z5156 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),Z6030,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2390 126),Z7300,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3615⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5365 u38 38) u90 90) u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1643,Z6382,Z1643,Z1643⟩,⟨(R Z2634 u55 55),(R (R Z7752 u28 28) u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3874⟩,⟨⟨(R Z783 u12 12),Z5668,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1831,Z6806,Z1831,Z1831⟩,(R u121 Z2961 121),Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4554 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z5707,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u38 38),Z6849,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z264,(R Z5025 u107 107),Z264,Z264⟩,⟨(R Z1100 u30 30),(R Z5798 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u44 Z2196 44),Z7062,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3445⟩,⟨⟨(R u1 Z404 1),(R (R Z5247 u38 38) u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z6130 u28 28),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2453 u107 107),(R Z7499 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3692⟩,⟨⟨(R Z675 u30 30),(R Z5396 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1712,Z6634,Z1712,Z1712⟩,(R Z2740 u55 55),Z4107⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4624,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5726 u38 38) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6887,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5830,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,(R Z7105 u116 116),Z2295,Z2295⟩,Z3503⟩,⟨⟨Z484,Z5276,Z484,Z484⟩,⟨Z1562,Z6222,Z1562,Z1562⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z7586 u116 116),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3775⟩,⟨⟨Z703,(R (R Z5604 u38 38) u102 102),Z703,Z703⟩,⟨(R Z1763 u102 102),Z6732,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u120 (R u119 Z2858 119) 120),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4920 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5749 u38 38) u102 102),Z971,Z971⟩,⟨(R (R Z2056 u38 38) u56 56),Z6920,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,Z3327⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,Z5962,Z1193,Z1193⟩,⟨(R Z2347 u125 125),(R Z7250 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3550⟩,⟨⟨(R u76 Z580 76),(R Z5345 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 Z1597 91),Z6322,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,(R Z7690 u28 28),Z2581,Z2581⟩,Z3830⟩,⟨⟨(R u71 Z740 71),(R (R Z5653 u38 38) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,Z6780,Z1819,Z1819⟩,(R u57 Z2942 57),(R Z4292 u90 90)⟩⟩,⟨⟨⟨Z164,Z5000,Z164,Z164⟩,⟨(R u93 Z1054 93),Z5773,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),(R Z6980 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R u7 Z344 7),(R Z5172 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6046,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2402,(R (R Z7360 u28 28) u116 116),Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5369 u38 38) u90 90) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1655 u128 128),Z6422,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u119 Z2657 119),(R Z7780 u116 116),(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3878⟩,⟨⟨(R u76 Z791 76),(R Z5674 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u44 Z1835 44),Z6811,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4519 u38 38) u102 102) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4527 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,Z5683,Z799,Z799⟩,⟨Z1848,(R Z6827 u116 116),Z1848,Z1848⟩,Z3018⟩,⟨⟨(R u76 Z185 76),(R (R Z5006 u38 38) u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1072,Z5784,Z1072,Z1072⟩,⟨(R u44 Z2149 44),Z7002,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3412⟩,⟨⟨(R u71 Z365 71),(R Z5182 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1376 91),Z6078,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2413,Z7412,Z2413,Z2413⟩,Z3644⟩,⟨⟨(R u93 Z637 93),(R Z5380 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1666 1),(R Z6486 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2670,(R Z7821 u116 116),Z2670,Z2670⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z859 u89 89),(R (R Z5712 u38 38) u102 102),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1919 u102 102),(R Z6861 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R Z272 u38 38),Z5040,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1107,(R Z5805 u107 107),Z1107,Z1107⟩,⟨(R u44 Z2244 44),(R Z7072 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3454⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z6158,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2463,(R Z7528 u28 28),Z2463,Z2463⟩,Z3713⟩,⟨⟨Z680,(R Z5413 u90 90),Z680,Z680⟩,⟨Z1740,(R Z6702 u116 116),Z1740,Z1740⟩,(R u119 Z2761 119),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5734 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6892,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u119 Z3254 119)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5842,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2323,Z7145,Z2323,Z2323⟩,Z3519⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5288,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6246,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u121 Z2538 121),(R Z7603 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3783⟩,⟨⟨(R u7 Z713 7),Z5610,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z6740,Z1788,Z1788⟩,(R u119 Z2865 119),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z5756 u107 107),Z980,Z980⟩,⟨Z2074,Z6933,Z2074,Z2074⟩,Z3353⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1217 120),Z5982,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2360 62),(R Z7281 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3568⟩,⟨⟨(R u76 Z593 76),(R Z5355 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6354,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z7730 u116 116),Z2596,Z2596⟩,Z3860⟩,⟨⟨(R u71 Z749 71),(R (R Z5658 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,Z6793,Z1824,Z1824⟩,(R u57 Z2947 57),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4535 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),Z5691,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1866 u108 108),Z6836,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5012 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5790 u107 107),Z1082,Z1082⟩,⟨Z2180,Z7046,Z2180,Z2180⟩,Z3424⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1387 91),Z6102,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,(R (R Z7451 u28 28) u116 116),Z2431,Z2431⟩,Z3651⟩,⟨⟨Z647,(R (R Z5384 u90 90) u107 107),Z647,Z647⟩,⟨(R u65 Z1694 65),(R Z6550 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R Z7840 u116 116),Z2680,Z2680⟩,(R (R Z4079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4598 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R (R (R Z5717 u38 38) u102 102) u107 107),Z879,Z879⟩,⟨Z1923,(R Z6872 u116 116),Z1923,Z1923⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z294,(R (R (R Z5062 u38 38) u84 84) u102 102),Z294,Z294⟩,⟨(R Z1124 u118 118),(R Z5813 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z2250 44),Z7082,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3470⟩,⟨⟨Z459,(R (R Z5263 u38 38) u102 102),Z459,Z459⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6182,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2484,(R Z7559 u116 116),Z2484,Z2484⟩,Z3732⟩,⟨⟨Z689,Z5588,Z689,Z689⟩,⟨Z1753,Z6718,Z1753,Z1753⟩,(R u62 Z2790 62),(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u27 27),(R (R Z5739 u38 38) u102 102),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6896,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3318⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5852,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,(R Z7165 u116 116),Z2334,Z2334⟩,Z3530⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z5296,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1585 91),(R Z6286 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2548 121),(R Z7630 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3795⟩,⟨⟨(R u7 Z720 7),(R Z5623 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,(R Z6746 u116 116),Z1794,Z1794⟩,(R u119 Z2877 119),Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4981,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z5761,Z989,Z989⟩,⟨Z2083,Z6940,Z2083,Z2083⟩,Z3372⟩,⟨⟨(R u7 Z337 7),(R Z5150 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),Z6010,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2380 126),Z7294,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3611⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5361 u90 90),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1635,Z6370,Z1635,Z1635⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7746 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3866⟩,⟨⟨Z774,(R Z5663 u107 107),Z774,Z774⟩,⟨Z1828,Z6801,Z1828,Z1828⟩,(R u121 Z2952 121),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4547 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z5697,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6843 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5021 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,(R Z5795 u107 107),Z1095,Z1095⟩,⟨Z2187,Z7056,Z2187,Z2187⟩,Z3430⟩,⟨⟨(R u1 Z389 1),(R Z5207 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z6118,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2449 u107 107),(R Z7491 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3689⟩,⟨⟨Z657,(R (R Z5389 u90 90) u107 107),Z657,Z657⟩,⟨(R u65 Z1701 65),Z6602,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2689 u56 56),Z4092⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4614 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R (R (R Z5723 u38 38) u102 102) u107 107),Z887,Z887⟩,⟨(R u7 Z1986 7),Z6884,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z298 u102 102),(R Z5072 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1129,Z5821,Z1129,Z1129⟩,⟨(R u44 Z2259 44),(R Z7093 u116 116),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3498⟩,⟨⟨Z473,(R Z5268 u107 107),Z473,Z473⟩,⟨(R u126 Z1542 126),Z6202,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7579,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3756⟩,⟨⟨Z700,(R (R Z5600 u38 38) u102 102),Z700,Z700⟩,⟨(R Z1760 u102 102),Z6724,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u120 (R u119 Z2855 119) 120),(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4912 u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z958 91),(R (R Z5745 u38 38) u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6915 u116 116),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3323⟩,⟨⟨(R u71 Z325 71),(R Z5133 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5899,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z2344 u125 125),Z7241,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3546⟩,⟨⟨(R u76 Z575 76),Z5308,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z6310 u28 28),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2560,(R Z7671 u116 116),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u71 Z733 71),Z5637,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1816 u107 107),Z6772,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2939 57),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨Z141,Z4992,Z141,Z141⟩,⟨Z1046,Z5768,Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R Z6961 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378⟩,⟨⟨(R u7 Z341 7),(R (R Z5158 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6034,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2393 126),Z7301,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3616⟩,⟨⟨Z621,(R (R (R Z5366 u38 38) u90 90) u102 102),Z621,Z621⟩,⟨Z1646,Z6390,Z1646,Z1646⟩,⟨(R u119 Z2651 119),(R (R Z7757 u28 28) u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3875⟩,⟨⟨(R u76 Z785 76),Z5670,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u44 Z1832 44),Z6807,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R Z4515 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4560,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u38 38),(R Z6854 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3071⟩,⟨⟨Z268,(R Z5027 u107 107),Z268,Z268⟩,⟨(R Z1101 u30 30),(R Z5800 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u44 Z2198 44),(R Z7066 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3446⟩,⟨⟨(R u65 Z415 65),Z5248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1439 76),Z6134,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z7510 u116 116),Z2454,Z2454⟩,Z3694⟩,⟨⟨(R Z676 u30 30),(R Z5397 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1720,Z6642,Z1720,Z1720⟩,(R Z2741 u55 55),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4628,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5728 u38 38) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6888,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3211⟩,⟨⟨(R u7 Z309 7),(R (R Z5081 u84 84) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5833,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,Z7121,Z2310,Z2310⟩,Z3505⟩,⟨⟨(R Z491 u90 90),(R Z5277 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1563,(R Z6226 u116 116),Z1563,Z1563⟩,⟨(R u57 Z2509 57),(R Z7588 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z704,(R (R Z5606 u38 38) u102 102),Z704,Z704⟩,⟨(R Z1764 u102 102),Z6733,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u120 (R u119 Z2859 119) 120),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4926 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R (R Z5752 u38 38) u102 102),Z973,Z973⟩,⟨Z2061,(R Z6922 u28 28),Z2061,Z2061⟩,Z3333⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),Z5966,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2348,(R Z7251 u28 28),Z2348,Z2348⟩,Z3551⟩,⟨⟨(R u76 Z583 76),(R Z5350 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 Z1598 91),Z6330,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,(R (R Z7695 u28 28) u116 116),Z2582,Z2582⟩,Z3833⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1820 44),Z6782,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u57 Z2943 57),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5002 u38 38) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1056,Z5775,Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R Z6990 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R u71 Z361 71),(R Z5174 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1372 91),Z6050,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2404,(R Z7381 u116 116),Z2404,Z2404⟩,Z3633⟩,⟨⟨Z629,(R (R (R Z5371 u38 38) u90 90) u102 102),Z629,Z629⟩,⟨(R Z1656 u128 128),Z6438,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u119 Z2658 119),Z7798,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3879⟩,⟨⟨Z794,(R Z5675 u107 107),Z794,Z794⟩,⟨(R u44 Z1836 44),Z6813,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4520 u38 38) u102 102) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4528 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,Z5687,Z800,Z800⟩,⟨Z1851,(R Z6829 u28 28),Z1851,Z1851⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z190 u84 84),(R (R Z5008 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,Z5785,Z1076,Z1076⟩,⟨(R u44 Z2151 44),(R Z7020 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3413⟩,⟨⟨(R u71 Z366 71),(R Z5185 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1377 91),Z6082,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2423,(R Z7421 u116 116),Z2423,Z2423⟩,Z3645⟩,⟨⟨Z638,(R Z5381 u90 90),Z638,Z638⟩,⟨(R u1 Z1672 1),(R Z6526 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,(R Z7825 u116 116),Z2674,Z2674⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4592 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5713 u38 38) u102 102),Z864,Z864⟩,⟨(R Z1920 u102 102),Z6864,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨Z284,Z5045,Z284,Z284⟩,⟨Z1108,(R Z5806 u107 107),Z1108,Z1108⟩,⟨(R u44 Z2245 44),Z7075,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3456⟩,⟨⟨(R u65 Z431 65),(R (R Z5260 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6162 u116 116),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u44 Z2467 44),(R (R Z7529 u28 28) u116 116),(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3715⟩,⟨⟨Z682,(R Z5414 u90 90),Z682,Z682⟩,⟨Z1741,Z6713,Z1741,Z1741⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4676,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z5736 u38 38) u102 102),Z924,Z924⟩,⟨(R u71 Z2018 71),Z6893,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3256⟩,⟨⟨(R u7 Z317 7),(R (R Z5118 u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5846,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2325,Z7153,Z2325,Z2325⟩,Z3521⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5290,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u93 Z1581 93),(R Z6254 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2541 121),Z7613,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3789⟩,⟨⟨(R u7 Z714 7),Z5615,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1789,Z6741,Z1789,Z1789⟩,(R u119 Z2866 119),(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4943 u90 90) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5757 u107 107),Z982,Z982⟩,⟨(R u120 Z2075 120),Z6934,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3355⟩,⟨⟨Z334,(R (R (R Z5146 u38 38) u84 84) u102 102),Z334,Z334⟩,⟨Z1222,(R Z5990 u28 28),Z1222,Z1222⟩,⟨(R u62 Z2364 62),(R Z7285 u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3569⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5356 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6362 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7734 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3861⟩,⟨⟨(R u71 Z751 71),(R (R Z5659 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,Z6795,Z1825,Z1825⟩,(R u57 Z2948 57),(R (R Z4470 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4540 u38 38) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z808,Z5692,Z808,Z808⟩,⟨(R Z1867 u116 116),(R Z6837 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5014,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5791 u107 107),Z1088,Z1088⟩,⟨(R Z2183 u108 108),(R Z7051 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3425⟩,⟨⟨(R u71 Z370 71),(R (R Z5199 u90 90) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z6106,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2435,(R Z7472 u116 116),Z2435,Z2435⟩,Z3661⟩,⟨⟨Z652,(R (R Z5385 u90 90) u107 107),Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z6558 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2681,(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4600 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R (R (R Z5718 u38 38) u102 102) u107 107),Z882,Z882⟩,⟨Z1977,Z6875,Z1977,Z1977⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z295 u102 102),(R Z5065 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1126 u118 118),(R Z5816 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u44 Z2253 44),Z7084,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3471⟩,⟨⟨(R Z462 u12 12),(R (R Z5264 u38 38) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6186,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2489,(R Z7564 u116 116),Z2489,Z2489⟩,Z3733⟩,⟨⟨Z692,(R Z5589 u107 107),Z692,Z692⟩,⟨Z1754,Z6720,Z1754,Z1754⟩,(R u120 (R u119 Z2852 119) 120),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4720,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u27 27),(R (R Z5741 u38 38) u102 102),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6898,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3319⟩,⟨⟨(R u71 Z321 71),(R Z5128 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5855,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2336,(R Z7186 u116 116),Z2336,Z2336⟩,Z3531⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5297,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1586 91),Z6294,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2550 121),(R Z7641 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3800⟩,⟨⟨(R u7 Z722 7),Z5625,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1813 u107 107),Z6757,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u120 (R u119 Z2914 119) 120),Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4984,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z996 u28 28),Z5762,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),(R Z6944 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨(R u7 Z338 7),(R Z5151 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z6018,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2384 126),Z7295,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3613⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5363 u38 38) u90 90) u102 102),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1637,Z6374,Z1637,Z1637⟩,⟨Z2613,(R Z7749 u28 28),Z2613,Z2613⟩,Z3868⟩,⟨⟨(R Z779 u12 12),Z5665,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u44 Z1829 44),Z6803,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u121 Z2955 121),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4548 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z5700,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z6845 u28 28),Z1871,Z1871⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5022 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5796 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2188 u108 108),(R Z7058 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3441⟩,⟨⟨(R u1 Z392 1),(R (R Z5236 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6122,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2451,Z7496,Z2451,Z2451⟩,Z3690⟩,⟨⟨Z663,(R Z5391 u90 90),Z663,Z663⟩,⟨(R u65 Z1703 65),Z6610,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2719,Z4100⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4618 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R (R (R Z5724 u38 38) u102 102) u107 107),Z897,Z897⟩,⟨(R u7 Z1990 7),Z6885,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z5076 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5826,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7096,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3500⟩,⟨⟨(R u76 Z479 76),Z5270,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1546 126),Z6206,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u128 128),Z7581,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3757⟩,⟨⟨Z701,(R (R Z5601 u38 38) u102 102),Z701,Z701⟩,⟨(R Z1761 u102 102),(R Z6729 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u120 (R u119 Z2856 119) 120),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4914 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z961 91),(R (R Z5746 u38 38) u102 102),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6918,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3324⟩,⟨⟨(R u71 Z326 71),(R Z5136 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z5954,Z1182,Z1182⟩,⟨(R Z2345 u125 125),Z7245,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3547⟩,⟨⟨(R u76 Z577 76),Z5312,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1594 93),Z6314,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2576,(R Z7685 u116 116),Z2576,Z2576⟩,Z3806⟩,⟨⟨(R u71 Z736 71),Z5642,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1817 u107 107),(R Z6777 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2940 57),(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4993 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1049 u29 29),Z5769,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2117 121),(R Z6969 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨(R u7 Z342 7),(R (R Z5163 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6038,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2396 u102 102),(R Z7305 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3618⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5367 u38 38) u90 90) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1649,(R Z6394 u116 116),Z1649,Z1649⟩,⟨(R u119 Z2652 119),(R (R Z7761 u28 28) u116 116),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3876⟩,⟨⟨Z788,Z5671,Z788,Z788⟩,⟨(R u44 Z1833 44),(R Z6808 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4516 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4562,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z5709 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6856,Z1897,Z1897⟩,(R u44 Z3079 44)⟩,⟨⟨(R Z269 u38 38),Z5030,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1102 u30 30),(R Z5801 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2207,Z7068,Z2207,Z2207⟩,Z3447⟩,⟨⟨(R u65 Z418 65),(R Z5249 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1481 93),Z6138,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u44 Z2455 44),(R Z7512 u28 28),(R u44 Z2455 44),(R u44 Z2455 44)⟩,Z3696⟩,⟨⟨(R Z677 u30 30),(R Z5401 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1726,(R Z6646 u116 116),Z1726,Z1726⟩,Z2744,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z5730 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),Z6889,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨(R u7 Z310 7),(R (R Z5086 u84 84) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),Z5834,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2316,(R Z7126 u116 116),Z2316,Z2316⟩,Z3506⟩,⟨⟨Z493,(R Z5278 u107 107),Z493,Z493⟩,⟨(R (R Z1574 u27 27) u29 29),Z6234,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u57 Z2512 57),(R Z7590 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨Z705,(R (R Z5607 u38 38) u102 102),Z705,Z705⟩,⟨Z1765,Z6734,Z1765,Z1765⟩,(R u120 (R u119 Z2860 119) 120),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4929,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R Z5753 u107 107),Z974,Z974⟩,⟨(R u120 Z2062 120),Z6925,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3341⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),Z5970,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2351 62),(R (R Z7255 u28 28) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3563⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,Z6338,Z1606,Z1606⟩,⟨Z2584,(R Z7703 u116 116),Z2584,Z2584⟩,Z3854⟩,⟨⟨(R u71 Z745 71),(R (R Z5655 u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,Z6786,Z1821,Z1821⟩,(R u57 Z2944 57),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1058 93),Z5777,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u107 107),(R Z6994 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3386⟩,⟨⟨(R u71 Z362 71),(R Z5176 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1373 91),(R Z6062 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2406,(R Z7390 u116 116),Z2406,Z2406⟩,Z3635⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1658 u128 128),(R Z6454 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2663 u116 116),Z7800,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩,⟨⟨(R u76 Z795 76),(R Z5676 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1837,Z6815,Z1837,Z1837⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4523 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4531 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z801 76),Z5688,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1857,Z6830,Z1857,Z1857⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5010 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5788,Z1077,Z1077⟩,⟨Z2161,(R Z7025 u116 116),Z2161,Z2161⟩,Z3415⟩,⟨⟨(R u71 Z367 71),(R Z5189 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1384 91),Z6090,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,(R Z7424 u28 28),Z2429,Z2429⟩,Z3647⟩,⟨⟨(R u93 Z641 93),(R (R Z5382 u90 90) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1689 65),(R Z6538 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,(R Z7830 u116 116),Z2675,Z2675⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4594 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R (R Z5715 u38 38) u102 102),Z875,Z875⟩,⟨(R Z1921 u102 102),Z6866,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z287,Z5046,Z287,Z287⟩,⟨Z1113,(R Z5807 u107 107),Z1113,Z1113⟩,⟨(R u44 Z2247 44),Z7076,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3458⟩,⟨⟨(R Z436 u89 89),(R (R Z5261 u38 38) u102 102),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z6174,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R u44 Z2472 44),(R Z7544 u116 116),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3716⟩,⟨⟨Z683,(R Z5417 u90 90),Z683,Z683⟩,⟨Z1746,Z6715,Z1746,Z1746⟩,(R u62 Z2777 62),(R (R (R Z4148 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u27 27),(R (R Z5737 u38 38) u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6894,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u119 Z3257 119)⟩,⟨⟨(R u71 Z318 71),(R Z5120 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5848,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2330,(R Z7156 u116 116),Z2330,Z2330⟩,Z3524⟩,⟨⟨(R Z519 u27 27),Z5292,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u93 Z1582 93),Z6258,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2542 121),(R Z7616 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3792⟩,⟨⟨(R u7 Z716 7),Z5616,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z6743,Z1790,Z1790⟩,(R u119 Z2868 119),(R (R Z4212 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R Z5759 u107 107),Z983,Z983⟩,⟨(R u120 Z2076 120),(R Z6936 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3357⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),Z5998,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2367 62),(R Z7290 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3570⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5357 u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6363 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7738 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3862⟩,⟨⟨Z754,(R (R Z5661 u38 38) u102 102),Z754,Z754⟩,⟨(R u44 Z1826 44),(R Z6796 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u121 Z2949 121),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4545 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z5693,Z811,Z811⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6839 u28 28),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5015,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,(R Z5792 u107 107),Z1089,Z1089⟩,⟨(R Z2185 u108 108),Z7054,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3427⟩,⟨⟨Z386,(R Z5201 u90 90),Z386,Z386⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6110,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2437,(R Z7477 u116 116),Z2437,Z2437⟩,Z3663⟩,⟨⟨Z653,(R (R Z5386 u90 90) u107 107),Z653,Z653⟩,⟨(R u65 Z1698 65),(R (R Z6562 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2682,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4602 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,(R (R (R Z5719 u38 38) u102 102) u107 107),Z884,Z884⟩,⟨(R u7 Z1981 7),(R Z6876 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z296 u102 102),(R Z5066 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1127 u118 118),Z5817,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z2254 44),Z7087,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3472⟩,⟨⟨(R u76 Z467 76),(R (R Z5266 u38 38) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6194 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2495,(R Z7568 u28 28),Z2495,Z2495⟩,Z3735⟩,⟨⟨Z693,(R (R Z5598 u38 38) u102 102),Z693,Z693⟩,⟨Z1758,(R Z6721 u28 28),Z1758,Z1758⟩,(R u120 (R u119 Z2853 119) 120),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4909 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z943 u27 27),(R (R Z5742 u38 38) u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2030,(R Z6899 u116 116),Z2030,Z2030⟩,Z3321⟩,⟨⟨(R u71 Z322 71),(R (R Z5129 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5865,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,Z7220,Z2339,Z2339⟩,Z3534⟩,⟨⟨(R u91 Z531 91),Z5301,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6298,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u121 Z2551 121),(R Z7645 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨(R u7 Z723 7),Z5628,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1814,(R Z6762 u116 116),Z1814,Z1814⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R (R Z4271 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5764,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6957 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨(R u7 Z339 7),(R Z5155 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),(R Z6022 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2386 126),(R Z7297 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3614⟩,⟨⟨Z599,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z599,Z599⟩,⟨Z1640,Z6378,Z1640,Z1640⟩,⟨Z2623,(R Z7751 u28 28),Z2623,Z2623⟩,Z3873⟩,⟨⟨(R Z780 u12 12),Z5666,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1830,(R Z6804 u116 116),Z1830,Z1830⟩,(R u121 Z2956 121),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4552 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z5703,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R (R Z6846 u28 28) u116 116),Z1885,Z1885⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z247,(R Z5023 u107 107),Z247,Z247⟩,⟨(R Z1098 u30 30),(R Z5797 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u44 Z2194 44),Z7061,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3443⟩,⟨⟨(R u1 Z398 1),Z5245,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6126,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2452 u107 107),Z7498,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3691⟩,⟨⟨Z667,(R Z5395 u90 90),Z667,Z667⟩,⟨(R u65 Z1704 65),(R Z6622 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2729,Z4104⟩⟩,⟨⟨⟨Z35,(R Z4619 u107 107),Z35,Z35⟩,⟨Z909,(R (R Z5725 u38 38) u102 102),Z909,Z909⟩,⟨(R u7 Z1992 7),Z6886,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5827,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z7100,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3501⟩,⟨⟨(R u76 Z481 76),Z5275,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1553,Z6214,Z1553,Z1553⟩,⟨(R (R Z2505 u108 108) u128 128),Z7585,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3763⟩,⟨⟨Z702,(R (R Z5602 u38 38) u102 102),Z702,Z702⟩,⟨Z1762,Z6731,Z1762,Z1762⟩,(R u120 (R u119 Z2857 119) 120),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4919 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R (R Z5748 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2055 u56 56),Z6919,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3326⟩,⟨⟨(R u71 Z327 71),(R Z5137 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,Z5958,Z1187,Z1187⟩,⟨(R Z2346 u125 125),(R Z7246 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3548⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1595 93),Z6318,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2579,(R Z7688 u28 28),Z2579,Z2579⟩,Z3823⟩,⟨⟨(R u71 Z739 71),Z5652,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1818,Z6779,Z1818,Z1818⟩,(R u57 Z2941 57),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4996,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1051 93),Z5772,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2119 121),Z6975,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u7 Z343 7),(R Z5170 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u28 28),Z6042,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2401,(R Z7341 u116 116),Z2401,Z2401⟩,Z3619⟩,⟨⟨Z626,(R (R (R Z5368 u38 38) u90 90) u102 102),Z626,Z626⟩,⟨(R Z1654 u128 128),(R Z6410 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u119 Z2656 119),(R (R Z7766 u28 28) u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3877⟩,⟨⟨(R u76 Z790 76),(R Z5673 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1834,Z6809,Z1834,Z1834⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4518 u38 38) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R Z5710 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,Z6858,Z1911,Z1911⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R Z270 u38 38),Z5034,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1103,(R Z5802 u107 107),Z1103,Z1103⟩,⟨Z2215,Z7069,Z2215,Z2215⟩,Z3449⟩,⟨⟨(R u65 Z422 65),Z5251,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1487 93),Z6142,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2459 44),(R Z7520 u116 116),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3708⟩,⟨⟨(R Z678 u30 30),(R Z5406 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1734 u38 38),Z6678,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u119 Z2757 119),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4636,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5731 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6890,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u7 Z314 7),(R (R Z5087 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5837,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2318,(R (R Z7135 u28 28) u116 116),Z2318,Z2318⟩,Z3509⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5281 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1578 u27 27),Z6238,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2518 57),(R Z7594 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R u7 Z707 7),(R Z5608 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,Z6735,Z1773,Z1773⟩,(R u119 Z2862 119),(R Z4176 u84 84)⟩⟩,⟨⟨⟨Z87,Z4935,Z87,Z87⟩,⟨Z976,(R Z5754 u107 107),Z976,Z976⟩,⟨(R u120 Z2064 120),Z6926,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3351⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z5974,Z1210,Z1210⟩,⟨(R u62 Z2354 62),(R Z7263 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3564⟩,⟨⟨(R u76 Z586 76),(R Z5353 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1614,(R Z6342 u116 116),Z1614,Z1614⟩,⟨Z2585,Z7715,Z2585,Z2585⟩,Z3858⟩,⟨⟨(R u71 Z746 71),(R (R Z5656 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z6788,Z1822,Z1822⟩,(R u57 Z2945 57),(R (R Z4427 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5004 u38 38) u102 102),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1064 93),Z5778,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2136,(R Z6998 u28 28),Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u71 Z363 71),(R Z5178 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1374 91),Z6070,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2407,Z7398,Z2407,Z2407⟩,Z3641⟩,⟨⟨Z632,(R (R Z5373 u90 90) u107 107),Z632,Z632⟩,⟨Z1659,Z6462,Z1659,Z1659⟩,⟨Z2668,(R Z7801 u116 116),Z2668,Z2668⟩,Z3881⟩,⟨⟨(R u76 Z796 76),(R Z5678 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u44 Z1838 44),(R Z6816 u116 116),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4524 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26520 ok26520)
