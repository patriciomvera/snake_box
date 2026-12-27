import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 909828291207708714) (lf 57349)) (node (lf 8338730055520019054755) (lf 981868287690702872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 1008926169741606966) (lf 56630151012419) (lf 56630151012419)) (node (lf 13134604257418583777378) (lf 8781325793804024987656) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 9150422815860589019164) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058123378647646346) (lf 8412670170690432434248) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900334283) (lf 738675010679554060) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 3557007379) (lf 116557292929064) (lf 3557007379) (lf 3557007379)) (node (lf 11437512784544503578662) (lf 954875276826345512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 114912791199944) (lf 125359358771296) (lf 114912791199944) (lf 114912791199944)) (node (lf 7986798647) (lf 7674638250666331865110) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 954875280517398604) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 442420) (lf 141300197744817) (lf 141300197744817)) (node (lf 999919527894007962) (lf 134705745002600) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 7674728328156437577760) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3195205) (lf 7674728336952530599984) (lf 1597573)) (node (lf 126455045701766) (lf 8412616101106624823320) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436416071) (lf 7822320309438543102010) (lf 5436416071) (lf 5436416071)) (node (lf 61029942616103) (lf 101166076723208) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 116558702215196) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323595) (lf 8043735291414593568844) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693613) (lf 828753600296828940) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256632915856606773254) (lf 116557561364532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104749883086422042) (lf 1035951066443415592) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14698569875) (lf 909801899371872264) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 747687708432056346) (lf 2105581) (lf 2105581))) (node (node (lf 6375596059) (lf 1117009264881107028) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 1117002666804314164) (lf 5570601027) (lf 5570601027)) (node (lf 15101321435) (lf 909823889604427824) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 882802294994272304) (lf 3277083) (lf 3277083)))) (node (node (node (lf 565253) (lf 3260753) (lf 1044943977549987910) (lf 565253)) (node (lf 90068884532267570048622602) (lf 125354526933016) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455614661) (lf 123157785346106) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166999206) (lf 7674611221371986198536) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1302667) (lf 83571943735320) (lf 1302667) (lf 1302667)) (node (lf 8781505959783715651750) (lf 94561490010152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 126457528238156) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 7453340366678639755276) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88520954929289) (lf 119856096297014) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 14899888278) (lf 792716005641420822) (lf 14899888278) (lf 14899888278)) (node (lf 2105569) (lf 7674611231267590848538) (lf 2105569) (lf 2105569))) (node (node (lf 53328528777233) (lf 15033524320) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128323) (lf 1035951066443415604) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338129) (lf 1103509464806129726) (lf 6510338129) (lf 6510338129)) (node (lf 3408169) (lf 1044949473765949520) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1122313) (lf 3277151) (lf 8560181070686570725444) (lf 1122313)) (node (lf 1417261) (lf 918820090991247388) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 116561118134336) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 8781532959386884407304) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957257) (lf 85771235524636) (lf 5435957257) (lf 5435957257)) (node (lf 105564995961004) (lf 116553870131240) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 8634112170965712289876) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 747687708163620886) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 1035933476740448320) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 119858310889516) (lf 12953575583) (lf 12953575583)) (node (lf 1549304248956157976) (lf 1103489671583268896) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3178761) (lf 8191264180520473935898) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454617) (lf 702645108377616408) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 954873077803057206) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 6272523563778688778248) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 1071957877524906022) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155655) (lf 3277119) (lf 7674728333653995716650) (lf 155655)) (node (lf 125355869642914) (lf 954846689523843096) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027736546106405347334) (lf 1026943867054456886) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425509) (lf 6272586614173472079880) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1663115) (lf 3285391) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 8265042150715703230492) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 8412697192288196706376) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 828747003226963980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3557007365) (lf 94561490010123) (lf 3557007365) (lf 3557007365)) (node (lf 136902151184537) (lf 13690830888) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728595) (lf 9150639026026098540640) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 936849887629803542) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87971467575436) (lf 13690830859) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115557105825) (lf 1053944574500094004) (lf 106115557105825) (lf 106115557105825)) (node (lf 6241869853) (lf 101166210834470) (lf 6241869853) (lf 6241869853)) (node (lf 3227925) (lf 8560199065293870940192) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3162439) (lf 8560199074089963962416) (lf 1335435)) (node (lf 57727649128487) (lf 112160387203096) (lf 57727649128487) (lf 57727649128487)) (node (lf 4899528713) (lf 7822338323837052616762) (lf 4899528713) (lf 4899528713)) (node (lf 61029808136231) (lf 936838891574001672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453707914) (lf 3187075) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7449468967) (lf 119857237147676) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 116561923440716) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 828755799320117260) (lf 15906726061) (lf 15906726061))) (node (node (lf 711652314142883974) (lf 1105972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276699) (lf 1053967664244621352) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820741) (lf 1103509461182251016) (lf 6241820741) (lf 6241820741)) (node (lf 1941693) (lf 909817295017689114) (lf 1941693) (lf 1941693))) (node (node (lf 10805829787) (lf 1053962168901124186) (lf 10805829787) (lf 10805829787)) (node (lf 97322144410151951708749891) (lf 13690830900) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843423) (lf 134703329247300) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 1044931881579905072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 1044946176573243466) (lf 11074117765)) (node (lf 102815948431523) (lf 85765396955164) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614601) (lf 128655343566906) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 8781442887394336833544) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 83572212285464) (lf 1433735) (lf 1433735)) (node (lf 35737416622121) (lf 981879282806915112) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731147) (lf 8265123246295321624660) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 8191264172823892541452) (lf 16040911023) (lf 16040911023))) (node (node (lf 87971199107208) (lf 125353654517814) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738356244535) (lf 8265060173910305767468) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510256201) (lf 1071939182538899478) (lf 6510256201) (lf 6510256201)) (node (lf 17248821441) (lf 7453277323980437848090) (lf 17248821441) (lf 17248821441))) (node (node (lf 87046201075363972919820312) (lf 15301959780) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55531042086981) (lf 15301640244) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600452128) (lf 1103512763743715396) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162411) (lf 828759099599880230) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 8560226106682844512324) (lf 79791760605864921497911300)) (node (lf 59926672416781) (lf 10469408796) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385855918090) (lf 123158187999296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108541542600) (lf 7674755336560062316552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 864776899690758172) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 128649974431784) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 8412724223781565628506) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 120409073885339) (lf 1116998270033264704) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 104576584825608357357961290) (lf 1103503965234642976) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 747687708834709536) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079192) (lf 85772107743256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840311429) (lf 1117002666804314166) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 8781280757807751200776) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7674728331454972461094) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 8191264189316566958122) (lf 286739)) (node (lf 125355869642884) (lf 7822257240352062128152) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503794375) (lf 1117015860944044086) (lf 15503794375) (lf 15503794375)) (node (lf 128108474179749) (lf 7453178234893030866952) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 7822338307344378200092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 9150593976835685220424) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 8781343810401557757964) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981046451145162756) (lf 11543830572) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16644513944) (lf 1035944469373550632) (lf 16644513944) (lf 16644513944)) (node (lf 1745107) (lf 136354743648356) (lf 1745107) (lf 1745107)) (node (lf 1153058410180968632) (lf 8560199059796312801302) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 103364831715468) (lf 1008922871206674443) (lf 103364831715468) (lf 103364831715468)) (node (lf 141300197630113) (lf 1008911876090232884) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241820749) (lf 909818392448942118) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 891803996690890790) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3293511) (lf 936853188446388286) (lf 1597603)) (node (lf 1333122667058085896) (lf 8634031073187070640152) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 44535120437257) (lf 8043735281518988918842) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777123) (lf 828753600028393480) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027697860) (lf 119860458373196) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1067481769849749676) (lf 7453277316283856453644) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 204823) (lf 105562444922934) (lf 204823) (lf 204823)) (node (lf 855787295844221082) (lf 16643981352) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16376307922) (lf 1103469879031496716) (lf 16376307922) (lf 16376307922)) (node (lf 17248805055) (lf 7231871359099246788634) (lf 17248805055) (lf 17248805055))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1035944469373550644) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 111063023444042) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 909831589339938878) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3359067) (lf 7453367415764194721854) (lf 73735)) (node (lf 129204361715875) (lf 1026906483658653724) (lf 129204361715875) (lf 129204361715875)) (node (lf 128106595131529) (lf 8486403099391829803072) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 1071957875511640072) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695919) (lf 954846693215076376) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 11543085096) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448523) (lf 9150566961834990714964) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 738675011350642710) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 1138742) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 9150503889449974857772) (lf 34638576148511) (lf 34638576148511)) (node (lf 5704851481) (lf 1103492969715548186) (lf 5704851481) (lf 5704851481)) (node (lf 3227907) (lf 891813891624452122) (lf 3227907) (lf 3227907))) (node (node (lf 88521357631641) (lf 15704342539) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681115943860034904068) (lf 1117021358502264884) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345375905) (lf 1103509465611436106) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309867) (lf 8781442903887011250214) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900803497552822404) (lf 3424613) (lf 8560199086184591867974) (lf 900803497552822404)) (node (lf 1351139265060642828) (lf 954848888547098652) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 129206375243971) (lf 128655746220096) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 8560226073697495678984) (lf 1925227) (lf 1925227))) (node (node (lf 5570256915) (lf 981870490002604060) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 1026922976333217832) (lf 12550824099) (lf 12550824099)) (node (lf 12396576851988690042896) (lf 8634103167064992415834) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958565) (lf 6494019608349008805910) (lf 958565) (lf 958565))) (node (node (lf 8043618172539944263818) (lf 1026930675532202056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1441187619047604256) (lf 128654404042796) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066955) (lf 12349374587) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 7453232291282698944544) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 774702702281457688) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1117004865827602486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 6124994647185017716744) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 7674755353052736733222) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 936849889374634032) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 7527172385566955733016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 15704342582) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 7453205256490795139080) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098442) (lf 3539315) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 8043735265026314502172) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114947140) (lf 126457259802696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742821) (lf 792723703766319116) (lf 7315742821) (lf 7315742821))) (node (node (lf 30238247673875) (lf 9328574516) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576050203) (lf 1008926169741606952) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794259) (lf 1103469878763061256) (lf 1794259) (lf 1794259)) (node (lf 1007725) (lf 828750302701420570) (lf 1007725) (lf 1007725))) (node (node (lf 4228128799) (lf 1053958870366240852) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 954873077803057204) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332690034767) (lf 1103492970789290026) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 909820594223661098) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73733) (lf 3490125) (lf 936856486981271620) (lf 73733)) (node (lf 32438613270563) (lf 119856968712216) (lf 32438613270563) (lf 32438613270563)) (node (lf 7047094345) (lf 8412697184591615311930) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 7674593206973476683784) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647179) (lf 3539325) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 126454307012636) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027648652) (lf 123158993305676) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1648378493358686254) (lf 891813890684928012) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 2214797321) (lf 112159514787894) (lf 2214797321) (lf 2214797321)) (node (lf 12953559227) (lf 1116987273641361452) (lf 12953559227) (lf 12953559227)) (node (lf 14967005335) (lf 765688910721662988) (lf 14967005335) (lf 14967005335)) (node (lf 17181687998) (lf 6494019610548032061466) (lf 17181687998) (lf 17181687998))) (node (node (lf 14966579351) (lf 1053965465221333003) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1026940568519524404) (lf 14161633475) (lf 14161633475)) (node (lf 14967070879) (lf 127555697860712) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 936859784173977674) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3490139) (lf 8191264200311683235902) (lf 1122439)) (node (lf 8633859947400709554314) (lf 8043555121041219354652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 8265060184905422045248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 57731139051561) (lf 7453367386077380771848) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288473613) (lf 10201653272) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 123151745187880) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 13893198023) (lf 123159530176596) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 828747003898052630) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 12483387450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 8634031084182186917932) (lf 106115691405487) (lf 106115691405487)) (node (lf 8120967193) (lf 134701181567008) (lf 8120967193) (lf 8120967193)) (node (lf 3318163) (lf 8560172040397571784730) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954585) (lf 16643981323) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182403) (lf 1053944574500094006) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564843680) (lf 1103512766159634536) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506477) (lf 909828290939273254) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 10469425180) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314768067) (lf 8265060189303468556360) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288176133265261609034) (lf 6272568601973985820684) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12013756563) (lf 10469212171) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 12885426216) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085573325) (lf 9150639022727563657306) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 7674611229068567592982) (lf 2007269) (lf 2007269))) (node (node (lf 18143888236557) (lf 13422878792) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 112155286749236) (lf 106115691389105) (lf 106115691389105)) (node (lf 122060489244874) (lf 111061681217610) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162383) (lf 909828290536620064) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 8633850929201975492632) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1035944469373550646) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 7231799291609604079624) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 8781587019075087368230) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 1044936280029069354) (lf 155653)) (node (lf 125905692565667) (lf 1008889885857579032) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027628456416746422278) (lf 1035947767908483126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604255219359170628) (lf 5903651732698609958920) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1155211) (lf 3539307) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 8265006121918684200988) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058124478159274122) (lf 8486457146985404858440) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900137643) (lf 6125012663782550487052) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3557007385) (lf 123154362794024) (lf 3557007385) (lf 3557007385)) (node (lf 11437512784544503578646) (lf 981896874993221672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159329751244) (lf 126458870415456) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 8560081966206000955414) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638235) (lf 1008918473160097803) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744801) (lf 918836583665713204) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321755) (lf 127554355683432) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 8191237162221244547104) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3227973) (lf 7453376415266868084784) (lf 1335431)) (node (lf 126455515504774) (lf 8633977029991542095896) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729796874311) (lf 8265042167208377647162) (lf 57729796874311) (lf 57729796874311)) (node (lf 65427989127239) (lf 882795696045457416) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 774704907278172292) (lf 3449251) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243499) (lf 9150539909450900865052) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 8265096220299510841420) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 7453232280287582666764) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893331) (lf 119852807651339) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559987) (lf 1053965465221333032) (lf 105016045559987) (lf 105016045559987)) (node (lf 1744981) (lf 1103492968507588616) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 765702106941571098) (lf 2105533) (lf 2105533))) (node (node (lf 4228112407) (lf 1008926169741606923) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 954875276826345524) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 1103492971191943216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 891809494249029680) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 1071965575314260038) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 126454038577176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147973) (lf 9150593969139103825978) (lf 128106595147973) (lf 128106595147973)) (node (lf 1044962122311188646) (lf 828759097586614280) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433739) (lf 774702708119928856) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 94561624227880) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 128656551526476) (lf 7449747535) (lf 7449747535)) (node (lf 16040943823) (lf 7453367388276404027404) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715631349911) (lf 123154362794038) (lf 101715631349911) (lf 101715631349911)) (node (lf 12684992669) (lf 109962706092076) (lf 12684992669) (lf 12684992669)) (node (lf 14094483606) (lf 792716006044074006) (lf 14094483606) (lf 14094483606)) (node (lf 2105537) (lf 8191120065332397817882) (lf 2105537) (lf 2105537))) (node (node (lf 53330676293661) (lf 1035953267949748324) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1053965465221333044) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338081) (lf 1103490773510832196) (lf 6510338081) (lf 6510338081)) (node (lf 3424553) (lf 828755801064947750) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666164741) (lf 3318163) (lf 7674755369545411149892) (lf 22541666164741)) (node (lf 26941055131661) (lf 954848888547082268) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 9150539929242110165056) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 7453376393276635529224) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288604689) (lf 85765531074571) (lf 3288604689) (lf 3288604689)) (node (lf 12886352046) (lf 123151745204264) (lf 12886352046) (lf 12886352046)) (node (lf 16040845519) (lf 126458065109076) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 792723704437407766) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 12886007872) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 8412724198492798189612) (lf 12819325103) (lf 12819325103)) (node (lf 12691900407449651839000) (lf 909815093511405600) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3211529) (lf 8560199061995336056858) (lf 3211529) (lf 3211529))) (node (node (lf 864779649745649816) (lf 8043483061248158040088) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125907571875973) (lf 1008916274136809526) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 6493884492663606050824) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 7453340380972290916390) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3309887) (lf 8560172049193664806954) (lf 286727)) (node (lf 1026915284114751620) (lf 1008889885857595416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512067) (lf 1035951066443415606) (lf 13490512067) (lf 13490512067)) (node (lf 125909316706469) (lf 6493947543058389352456) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 8412616103305648078876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 119860189937736) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 7010456379322219577356) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5704687645) (lf 94561624227851) (lf 5704687645) (lf 5704687645)) (node (lf 12886417560) (lf 981901273039798312) (lf 12886417560) (lf 12886417560)) (node (lf 6107603027) (lf 136354475212896) (lf 6107603027) (lf 6107603027)) (node (lf 140754200461544) (lf 7453340372176197894166) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 103364831715482) (lf 13691347020) (lf 103364831715482) (lf 103364831715482)) (node (lf 106115288670369) (lf 12482723892) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321749) (lf 1103489671985922086) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 8781559994178788212768) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3211591) (lf 8781560002974881234992) (lf 1597579)) (node (lf 57727112241161) (lf 8043735262827291246616) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8043699252721969889338) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 1044925282631090184) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 8412724189696705167388) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 7453250294686092181516) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 425995) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 15301640232) (lf 105015911211163) (lf 105015911211163)) (node (lf 761941) (lf 693631316280950796) (lf 761941) (lf 761941)) (node (lf 140753864851644) (lf 6272640667264605274138) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 981901273039798324) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 134703463465030) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 104465954013246) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3227993) (lf 1044949475108126800) (lf 13221601413)) (node (lf 129204227498147) (lf 918820090991149084) (lf 129204227498147) (lf 129204227498147)) (node (lf 128106595147913) (lf 136351925076026) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755045) (lf 891813890416492552) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 837753102903230488) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 1008900880973791272) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 8412697198885266473044) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 8560199054298754662412) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 101165808427158) (lf 128652189450294) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738356244511) (lf 8412634126500250615852) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120967253) (lf 1103469879971020826) (lf 8120967253) (lf 8120967253)) (node (lf 3162371) (lf 7674638252865355120666) (lf 3162371) (lf 3162371))) (node (node (lf 87046201075363972919820304) (lf 15436144742) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 1117018059967332404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490641) (lf 1103509465343000646) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 7231916401692590342182) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 8781587035567761784900) (lf 79791760605869319544422404)) (node (lf 1351106279510458380) (lf 1116978477548339228) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416455883) (lf 9150593972437638709312) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 8191264170624869285896) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 188435) (lf 954848888546885643) (lf 188435) (lf 188435)) (node (lf 3959857203) (lf 442408) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 8634085152666482901082) (lf 53331750412361) (lf 53331750412361)) (node (lf 134155586912434) (lf 7231871356900223533078) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 120409073868947) (lf 954873077803057159) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 8634103141776224976940) (lf 35738356162593) (lf 35738356162593)) (node (lf 104576584825608357357961242) (lf 1103509462792863776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 792723705108496416) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 864774695634141208) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 954875276826345526) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 5682272789415183171592) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 8781532975879558823974) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 8560199070791429079082) (lf 548883)) (node (lf 1368103) (lf 8264979098121896673304) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 1035953265466703926) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041039229124) (lf 7674539163777948139528) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140365) (lf 8486529204579442917448) (lf 51132727140365) (lf 51132727140365)) (node (lf 1062978719843958954) (lf 6272613637970259607564) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10182981059645284696068) (lf 11543085067) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 136352328261784) (lf 1053958868151468072) (lf 136352328261784) (lf 136352328261784)) (node (lf 14698586323) (lf 136354877866086) (lf 14698586323) (lf 14698586323)) (node (lf 1007723) (lf 8781559988681230073878) (lf 1007723) (lf 1007723))) (node (node (lf 1302559) (lf 1008922874092453972) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 1026926274868150324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6241820701) (lf 1103509463195516966) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 909818395200405542) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 1044939579503476798) (lf 7158066364012550996100)) (node (lf 1333122667527872520) (lf 116558433779736) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 7047028805) (lf 8265096210403906191418) (lf 7047028805) (lf 7047028805)) (node (lf 128108608643271) (lf 7231871349203642138632) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 8486529180390187106332) (lf 16040468655) (lf 16040468655)) (node (lf 936861435992506508) (lf 8412724216084984234060) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768329) (lf 109960223064118) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295844155546) (lf 918828887084269612) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 134154714497220) (lf 134701181403148) (lf 134154714497220) (lf 134154714497220)) (node (lf 16040845503) (lf 7453232287984164061210) (lf 16040845503) (lf 16040845503))) (node (node (lf 12819095707) (lf 1026943867054456843) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 14227767348) (lf 13624729795) (lf 13624729795)) (node (lf 1827035) (lf 134704134553680) (lf 1827035) (lf 1827035)) (node (lf 3326241) (lf 891820489365307460) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3391835) (lf 8560172060188781084734) (lf 188423)) (node (lf 129205167055019) (lf 10469310492) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035209) (lf 109964048269376) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500754985) (lf 7231979435594699227144) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927837191354269830) (lf 1008889888475185176) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 91880723694654925561987088) (lf 3624304680) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027448519) (lf 8412724220483030745172) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 6125012669280108625942) (lf 1007715) (lf 1007715))) (node (node (lf 32437673631771) (lf 136348770959414) (lf 32437673631771) (lf 32437673631771)) (node (lf 96111964126363120197550110) (lf 8043735273822407524396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8120868889) (lf 909811795379175450) (lf 8120868889) (lf 8120868889)) (node (lf 3252619) (lf 909828290133966874) (lf 3252619) (lf 3252619))) (node (node (lf 106113677910173) (lf 15704612970) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 16643981364) (lf 125907571876035) (lf 125907571876035)) (node (lf 140752589668560) (lf 1103503968455868496) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326251) (lf 855785095410728998) (lf 3326251) (lf 3326251)))) (node (node (node (lf 109960357789828) (lf 3457381) (lf 8781560015069509140550) (lf 109960357789828)) (node (lf 97318390292645) (lf 981870486713974812) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 136352327729216) (lf 129207314784459) (lf 129207314784459)) (node (lf 59930565173291) (lf 8781587002582412951560) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10403111059) (lf 1008892087766876188) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1053944574500093992) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632502292496) (lf 125358956118106) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958549) (lf 828755799991205910) (lf 958549) (lf 958549))) (node (node (lf 8043618172539877081226) (lf 1035937874518523976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 9150638997438796218412) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245066907) (lf 134702926430270) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 7453250305681208459296) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 7084324427007554584600) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 981901273039798326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 6272568599774962565128) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 8191264187117543702566) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1044936280431722544) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 7822320290746845429784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528773) (lf 1117021358502264886) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 747687707224096776) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288719399) (lf 8265096193911231774748) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947084) (lf 9150620998433449492552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 909817294078165004) (lf 7315742797) (lf 7315742797))) (node (node (lf 30238650343447) (lf 105557411659787) (lf 30238650343447) (lf 30238650343447)) (node (lf 32439015923739) (lf 1053962166686400552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728707) (lf 134701181370376) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 7010483408616565243930) (lf 893021) (lf 893021))) (node (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1008916274136809524) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 909820591472197674) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 936842191987933226) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 999906881764573252) (lf 4630585349)) (node (lf 58827831877675) (lf 8412724187497681911832) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416009) (lf 8634058113476532584506) (lf 5436416009) (lf 5436416009)) (node (lf 131407143526599) (lf 6494019600652427411464) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 9150620974244193681436) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 909828289194442764) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 270361) (lf 116557292929078) (lf 270361) (lf 270361)) (node (lf 12685107373) (lf 1008900880973873196) (lf 12685107373) (lf 12685107373)) (node (lf 14161600663) (lf 909804098395127820) (lf 14161600663) (lf 14161600663)) (node (lf 140753462083774) (lf 828755800259641370) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 14966841503) (lf 1053965467436007520) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1053962166686400564) (lf 15235375299) (lf 15235375299)) (node (lf 1827023) (lf 909831586185822270) (lf 1827023) (lf 1827023)) (node (lf 3260711) (lf 999910178957279306) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3539291) (lf 8560199081786545356862) (lf 1237127)) (node (lf 8633913991695816810634) (lf 8412490002516081475612) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1044945627757707400) (lf 8265096213702441074752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500509225) (lf 7674728314962298044424) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957261) (lf 85764591550475) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 426024) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 9150593983432754987092) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7453178242589612261398) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 954868683447631936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 116559775957036) (lf 106115691405471) (lf 106115691405471)) (node (lf 8120770585) (lf 1103473178908606496) (lf 8120770585) (lf 8120770585)) (node (lf 3449251) (lf 8781532969282489057306) (lf 3449251) (lf 3449251))) (node (node (lf 106113677893785) (lf 16644137080) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111747322053) (lf 12482723894) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589553824) (lf 5534653800828964536328) (lf 140752589553824) (lf 140752589553824)) (node (lf 3522861) (lf 936849888703545382) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106507) (lf 3539303) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 1116978477548355612) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 112163608428616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609002) (lf 6493929530858903093260) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14161240211) (lf 10470121500) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1026930672914726952) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573321) (lf 136354072559706) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007253) (lf 8781415873493153955862) (lf 2007253) (lf 2007253))) (node (node (lf 1946378253) (lf 13422362635) (lf 1946378253) (lf 1946378253)) (node (lf 106115691389089) (lf 116553870131252) (lf 106115691389089) (lf 106115691389089)) (node (lf 122060489244826) (lf 134703731736650) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211535) (lf 1044936279357980704) (lf 3211535) (lf 3211535))) (node (node (lf 15235080355) (lf 94568200896536) (lf 15235080355) (lf 15235080355)) (node (lf 43435608825923) (lf 1053958868151468086) (lf 43435608825923) (lf 43435608825923)) (node (lf 8634112179769926238370) (lf 7453160220494521352200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 8781695105466144456742) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 7453340383171314171946) (lf 286725)) (node (lf 125905692565637) (lf 10200973336) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 14630469686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426180) (lf 738675010411118600) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1269899) (lf 3162479) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 8412580074508629049372) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 116561655005256) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 6272586616372495335436) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5704491033) (lf 1105960) (lf 5704491033) (lf 5704491033)) (node (lf 11437512780695877238806) (lf 1008918473160097832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123159329751240) (lf 9150621011627589025888) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147497) (lf 8781442895090918227990) (lf 8121147497) (lf 8121147497))) (node (node (lf 103914386186381) (lf 1026932874555457612) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 954865381221548084) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241869909) (lf 101166210785318) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 7453376406470775062560) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3260741) (lf 7674755358550294872112) (lf 1597575)) (node (lf 1035923583015338118) (lf 109961363914776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 109963645616186) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 891802895300214792) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918820095354028164) (lf 3473785) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7449468971) (lf 8265123215508996046876) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726117) (lf 7674593209172499939340) (lf 15906726117) (lf 15906726117))) (node (node (lf 10671562903) (lf 123154631229492) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559979) (lf 15033172008) (lf 105016045559979) (lf 105016045559979)) (node (lf 696403) (lf 909801899774525448) (lf 696403) (lf 696403)) (node (lf 2007277) (lf 792723704705843226) (lf 2007277) (lf 2007277))) (node (node (lf 6375596055) (lf 1008926172627337306) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 981896874993221684) (lf 5570650179) (lf 5570650179)) (node (lf 15101321435) (lf 909823890007081008) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 909823892758544432) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 936859785516154954) (lf 11074084997)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 8634103149472806371386) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166769830) (lf 7231916385199915925512) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1695883) (lf 83572212269080) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 837764092583575592) (lf 26941189365801) (lf 26941189365801)) (node (lf 5302214727) (lf 9150639015030982262860) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 7453376395475658784780) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094462601) (lf 123151745204235) (lf 101715094462601) (lf 101715094462601)) (node (lf 864795044787617948) (lf 7822338316140471222316) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14899789974) (lf 909809595953266710) (lf 14899789974) (lf 14899789974)) (node (lf 17249018081) (lf 8781415875692177211418) (lf 17249018081) (lf 17249018081))) (node (node (lf 87045020344130017658339344) (lf 15301927012) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 15033172020) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 1103503967650562116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 7453250308979743342630) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79790579942186610048679940) (lf 3342687) (lf 8560199085085080240196) (lf 79790579942186610048679940)) (node (lf 59926672416811) (lf 981870486713958428) (lf 59926672416811) (lf 59926672416811)) (node (lf 99739700883462732043010058) (lf 119859653066816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 7674737322161552801800) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5436088337) (lf 85771235541020) (lf 5436088337) (lf 5436088337)) (node (lf 12886352044) (lf 125351036895272) (lf 12886352044) (lf 12886352044)) (node (lf 1712209) (lf 128657088397396) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 909817294749253654) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 12885426187) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 8634085127377715462188) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 909815093914058784) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8781559990880253329434) (lf 3227913) (lf 3227913))) (node (node (lf 1008894837821505688) (lf 8486204919017992585240) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125908377247941) (lf 1035937872303685686) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 7453115184498247565320) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 7305793449980110340134) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 7453376411968333201450) (lf 548871)) (node (lf 125355399856260) (lf 1053925882802389016) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893181639) (lf 1053965465221333046) (lf 13893181639) (lf 13893181639)) (node (lf 130307766132933) (lf 828747002958528520) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 109961632350236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458688525) (lf 8412724213885960978504) (lf 51132458688525) (lf 51132458688525)) (node (lf 1071986469458690250) (lf 7305604284502109274124) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5704687621) (lf 954857684640038923) (lf 5704687621) (lf 5704687621)) (node (lf 16644571321) (lf 1008922871206674472) (lf 16644571321) (lf 16644571321)) (node (lf 5704933443) (lf 126459138850916) (lf 5704933443) (lf 5704933443)) (node (lf 140754200461496) (lf 7674755344256643710998) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 846764701413228684) (lf 981901276328181844) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197695665) (lf 918839882200645684) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 909818392046288934) (lf 6510321741) (lf 6510321741)) (node (lf 3326229) (lf 792724804888559654) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3227975) (lf 8781587024572645507120) (lf 1335443)) (node (lf 57727649128457) (lf 8265096191712208519192) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436416069) (lf 8265060181606887161914) (lf 5436416069) (lf 5436416069)) (node (lf 108203214755541699262988326) (lf 1071946880395362312) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 139275) (lf 3375485) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 8486511165991677591580) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323533) (lf 8265123241897275113548) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 8781415867995595816972) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 1138740) (lf 2214797335) (lf 2214797335)) (node (lf 102816351084699) (lf 15435874344) (lf 102816351084699) (lf 102816351084699)) (node (lf 696389) (lf 1103466580496564236) (lf 696389) (lf 696389)) (node (lf 17248936159) (lf 6494001596149522546714) (lf 17248936159) (lf 17248936159))) (node (node (lf 12819112095) (lf 14630469643) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1008922871206674484) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 111063023394890) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 111063023779914) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 1044957171689521246) (lf 13221798021)) (node (lf 129205167038635) (lf 954848888546983964) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498697) (lf 909828288926007304) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433759) (lf 900803497418096664) (lf 1433759) (lf 1433759)) (node (lf 26941055115281) (lf 1026915279751708712) (lf 26941055115281) (lf 26941055115281)) (node (lf 7449731143) (lf 8634058127770183745620) (lf 7449731143) (lf 7449731143)) (node (lf 1007735) (lf 8781559983183671934988) (lf 1007735) (lf 1007735))) (node (node (lf 101165338640520) (lf 1105974) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738356211743) (lf 8633995055385167888428) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510256153) (lf 765696606900404250) (lf 6510256153) (lf 6510256153)) (node (lf 3187075) (lf 8781442897289941483546) (lf 3187075) (lf 3187075))) (node (node (lf 87046201075363972919787536) (lf 15435874315) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 15435874356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 936859781019861066) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 7453277330577507614758) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605869320014209030) (lf 3375461) (lf 8560289157077627813956) (lf 79791760605869320014209030)) (node (lf 1351139265060642858) (lf 837755296490635292) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 129206509478091) (lf 125357211287616) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080093896) (lf 8560199052099731406856) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 221203) (lf 954848892238331932) (lf 221203) (lf 221203)) (node (lf 3557187619) (lf 136347495350312) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395977) (lf 123159932829786) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 7453232285785140805654) (lf 2007157) (lf 2007157))) (node (node (lf 6862900449933387776138) (lf 954873081225707592) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 125355869110316) (lf 175926223028272) (lf 175926223028272)) (node (lf 104576584825608357357895706) (lf 96768030105648) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 909817295420342304) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 1053925882802274328) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1008918473160097846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 5903633718300100444168) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 7453376409769309945894) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 8781559999676346351658) (lf 548899)) (node (lf 56628540153895) (lf 8633941001194523066392) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 15301640246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 8781343808202534502408) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 8412634117704157593628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 125357748158536) (lf 59928820162573) (lf 59928820162573)) (node (lf 1071985919098699946) (lf 7010483400919983849484) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182981059645553180676) (lf 11543863340) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1531963) (lf 14227767336) (lf 1531963) (lf 1531963)) (node (lf 14295916739) (lf 136355146301546) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 6125039693076896153626) (lf 1007707) (lf 1007707))) (node (node (lf 2214846491) (lf 1026937272601968724) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 12885426228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6241755165) (lf 1103489672254357546) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 1044926384021766182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3162443) (lf 891820490707484740) (lf 1089541)) (node (lf 1400875) (lf 9150539907251877609496) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 116560715481146) (lf 4899512329) (lf 4899512329)) (node (lf 131407277777095) (lf 7305658325498614562824) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253963) (lf 3473789) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 125354795368476) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027697804) (lf 8486511192379956658252) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503516619794991923246) (lf 8781442889593360089100) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214797335) (lf 109960491499574) (lf 2214797335) (lf 2214797335)) (node (lf 846779546229620890) (lf 1008900880973856812) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16376307908) (lf 90169349726220) (lf 16376307908) (lf 16376307908)) (node (lf 17181819102) (lf 7674593216869081333786) (lf 17181819102) (lf 17181819102))) (node (node (lf 14966579355) (lf 1026943869671735392) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 134705074077790) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 909834887874822212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3440987) (lf 7453376422963449479230) (lf 319495)) (node (lf 129205167022243) (lf 1116978477548240924) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044949476249747652) (lf 9150485886046581620800) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500738633) (lf 7453340364479616499720) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 1035911486239457304) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 116553870114856) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966989007) (lf 8486511196778003169364) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 6272586621870053474326) (lf 1007667) (lf 1007667))) (node (node (lf 50031738724379) (lf 954865381221548043) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 8265096202707324796972) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8120967241) (lf 1103496268250480666) (lf 8120967241) (lf 8120967241)) (node (lf 3260675) (lf 1044936278955327514) (lf 3260675) (lf 3260675))) (node (node (lf 123705863954589) (lf 1117021359777448042) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 954865381221548086) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709957996704) (lf 1103509466014089296) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375405) (lf 882806693175001126) (lf 3375405) (lf 3375405)))) (node (node (node (lf 900803497552822404) (lf 3539301) (lf 8560226107782356140102) (lf 900803497552822404)) (node (lf 97318390292621) (lf 1008892084880850972) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509461699) (lf 7822338331533634011208) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076801067) (lf 5682272791614206427148) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 12013723795) (lf 1035913685531148316) (lf 12013723795) (lf 12013723795)) (node (lf 102266595197074) (lf 12482723880) (lf 102266595197074) (lf 102266595197074)) (node (lf 12396644407632502259728) (lf 126458467762266) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958517) (lf 7231889371298733047830) (lf 958517) (lf 958517))) (node (node (lf 1286173) (lf 1053952273296474184) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 136350985551916) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610245001371) (lf 134703329083460) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 7453277327278972731424) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 7822194189957278826520) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1008922871206674486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 8560199068592405823526) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3457347) (lf 7453340386469849055280) (lf 1204357)) (node (lf 95668720124038) (lf 8043681219631762702360) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729259987013) (lf 16643981366) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273482311) (lf 765702105733611528) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 8412670146501176623132) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939107644646129676) (lf 128656283091016) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 936838891842437132) (lf 7315742765) (lf 7315742765))) (node (node (lf 84022336846697872777953286) (lf 112155286732811) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909034) (lf 14630469672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728659) (lf 134702523547656) (lf 1728659) (lf 1728659)) (node (lf 1711434936395595868) (lf 7305631313796454940698) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2080595991) (lf 14227767307) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1026930672914726964) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 134702523875376) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 999892586771234858) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106501) (lf 3211601) (lf 1071964475802632260) (lf 106501)) (node (lf 90067113590792198824411146) (lf 123155503644696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 119859250413626) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526567) (lf 7231889363602151653384) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 116557561364487) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 128653330300956) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 8634103159368411021388) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 1044936278015803404) (lf 16040943847) (lf 16040943847))) (node (node (lf 204809) (lf 116553870131211) (lf 204809) (lf 204809)) (node (lf 12685107357) (lf 11543167020) (lf 12685107357) (lf 12685107357)) (node (lf 14966907031) (lf 909804098797781004) (lf 14966907031) (lf 14966907031)) (node (lf 15973728446) (lf 7231889373497756303386) (lf 15973728446) (lf 15973728446))) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 14630469684) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 1103492972131467326) (lf 1826975) (lf 1826975)) (node (lf 3309863) (lf 1044946175231066186) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3162463) (lf 8781560010671462629438) (lf 1368199)) (node (lf 8633913990596238000266) (lf 94568469331996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044949476249747592) (lf 8412670166292385923136) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835916005) (lf 8191237149027105013768) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731785) (lf 85771235426332) (lf 2214731785) (lf 2214731785)) (node (lf 105564995961004) (lf 136347495333928) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714443) (lf 8634103163766457532500) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 8781343815899115896854) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897477251082) (lf 981890281211904064) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575611) (lf 9150539918246993887276) (lf 12953575611) (lf 12953575611)) (node (lf 1549291054011318296) (lf 1103478676466827296) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567))) (node (node (lf 123705863938201) (lf 702645107438092312) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840344261) (lf 918839882200645686) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 5682227753418909384712) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 999900283486847014) (lf 3178801) (lf 3178801)))) (node (node (node (lf 221195) (lf 3359083) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 8412553052910864777244) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634004080183119200394) (lf 8043735289215570313288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288167125515646877738) (lf 7453160222693544607756) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 945853788618670227) (lf 1116978478823964700) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 65424633159703) (lf 1053952271081603112) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556937) (lf 8486529217773582450784) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 7231916392896497319958) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830093) (lf 13422911560) (lf 2214830093) (lf 2214830093)) (node (lf 141300197744825) (lf 123151745204276) (lf 141300197744825) (lf 141300197744825)) (node (lf 122060489179290) (lf 111061681266762) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244303) (lf 7453340377673756033056) (lf 3244303) (lf 3244303))) (node (node (lf 12013887651) (lf 9150359763266782461976) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 14227767350) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 7674521149379438624776) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 7453277332776530870314) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3244351) (lf 7453367404769078444074) (lf 548869)) (node (lf 94569074278532) (lf 864774695634255896) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736542807803314182) (lf 1117012562409111606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604257418583777348) (lf 6125012661583527231496) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 1400971) (lf 3211631) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 105563585773596) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 9150539933640156676168) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 6493947545257412608012) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5704687641) (lf 1138728) (lf 5704687641) (lf 5704687641)) (node (lf 11437512784544503480342) (lf 1026932871938015272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123159329734856) (lf 128657893703776) (lf 123159329734856) (lf 123159329734856)) (node (lf 1693419988264583272) (lf 909828289865531414) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 103914654638221) (lf 1053954472319729740) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 1008908577555300404) (lf 106115557171361) (lf 106115557171361)) (node (lf 6241869901) (lf 134702523793446) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 7674755349754201849888) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3342661) (lf 8191264192615101841456) (lf 1204363)) (node (lf 26940786663433) (lf 9150485864056349065240) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047028807) (lf 9150485882748046737466) (lf 7047028807) (lf 7047028807)) (node (lf 65428391780423) (lf 909817293809729544) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 918828891447050372) (lf 3539321) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243495) (lf 8412697168098940895260) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 8634031101774372962380) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 6494019602851450667020) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671546515) (lf 126452897726516) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 1035953265466703912) (lf 105015911276715) (lf 105015911276715)) (node (lf 5704933445) (lf 1103496267042521096) (lf 5704933445) (lf 5704933445)) (node (lf 2007229) (lf 855774099489144858) (lf 2007229) (lf 2007229))) (node (node (lf 6375858207) (lf 1026940571136852058) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 1008918473160097844) (lf 6644392003) (lf 6644392003)) (node (lf 15101321423) (lf 1103509463866605616) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 936845490522816560) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 999910180299456586) (lf 13221568645)) (node (lf 129204361732267) (lf 136349643374616) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035271) (lf 125356808634426) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071983720075411622) (lf 7453277314084833198088) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 83571943850008) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 954857684640038952) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989323) (lf 136353133035596) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 7674755338759085572108) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715631349897) (lf 123154631229494) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 122059885166742) (lf 1103509462121775126) (lf 122059885166742) (lf 122059885166742)) (node (lf 17249018049) (lf 7231916395095520575514) (lf 17249018049) (lf 17249018049))) (node (node (lf 87046200935750735069642768) (lf 15301640203) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 1117015860944044084) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223393) (lf 1103509465208782916) (lf 6510223393) (lf 6510223393)) (node (lf 3522857) (lf 7674611237864660615206) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 8191291225207982391364) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 1008892084880834588) (lf 59926403964941) (lf 59926403964941)) (node (lf 99740291179273090748661770) (lf 8412724209487914467392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 8560181037701221892104) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5436219409) (lf 864776894657298443) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 126450682740776) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 136353669906516) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859763) (lf 6494001593950499291158) (lf 1859763) (lf 1859763))) (node (node (lf 120407060603027) (lf 12886040640) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299262110) (lf 123156845821996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909840411) (lf 1103496268653133856) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 8781587012478017601562) (lf 3260681) (lf 3260681))) (node (node (lf 1008911880453079196) (lf 8633778871607937433624) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747289221) (lf 13422362678) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024035) (lf 7674476113383164837896) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 7453367402570055188518) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 7674755355251759988778) (lf 155659)) (node (lf 1026915284114751620) (lf 10200989720) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 15033172022) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132901) (lf 7231817306008113594376) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 9150485866255372320796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 123158724870216) (lf 59928551710733) (lf 59928551710733)) (node (lf 1071986469458690218) (lf 7453178237092054122508) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10182836931263069306884) (lf 1008900880973791243) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 136352328261784) (lf 1026937269984591912) (lf 136352328261784) (lf 136352328261784)) (node (lf 6107586627) (lf 128658162139236) (lf 6107586627) (lf 6107586627)) (node (lf 136905574121656) (lf 8191264178321450680342) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 103364630364300) (lf 1008922873824018516) (lf 103364630364300) (lf 103364630364300)) (node (lf 141300197695649) (lf 954868679756480564) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321693) (lf 1103492970520854566) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 101166211170342) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3260743) (lf 909831590682116158) (lf 1597587)) (node (lf 1333122667527872550) (lf 8412670144302153367576) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 57729796874309) (lf 112162668904506) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118569510) (lf 6494001586253917896712) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 253969) (lf 3391869) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 8412697194487219961932) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7231916387398939181068) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910025) (lf 136348770959412) (lf 1677910025) (lf 1677910025)) (node (lf 855787295844221098) (lf 15704342568) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 134154714497220) (lf 693631316683603980) (lf 134154714497220) (lf 134154714497220)) (node (lf 17248936127) (lf 828753601236353050) (lf 17248936127) (lf 17248936127))) (node (node (lf 14966595743) (lf 14630871130) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1026937269984591924) (lf 14161584323) (lf 14161584323)) (node (lf 15101321375) (lf 134703731900490) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 127555698196584) (lf 3244321) (lf 3244321)))) (node (node (node (lf 882795696314450053) (lf 3342681) (lf 1071984267011932264) (lf 882795696314450053)) (node (lf 102816082649251) (lf 1008892084880736284) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455598217) (lf 8265042170506912530496) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498665) (lf 1044936277747367944) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695903) (lf 954846692946640920) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 1053936877918584872) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 119860995244116) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 5903651740395191353366) (lf 974947) (lf 974947))) (node (node (lf 101165808427144) (lf 442379) (lf 101165808427144) (lf 101165808427144)) (node (lf 34638576148527) (lf 112161729380396) (lf 34638576148527) (lf 34638576148527)) (node (lf 8120868937) (lf 909811794976522266) (lf 8120868937) (lf 8120868937)) (node (lf 3195139) (lf 855785094605422618) (lf 3195139) (lf 3195139))) (node (node (lf 87046201075363972785569808) (lf 15436177510) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 97926681115941660810297348) (lf 15704342580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490593) (lf 936859781422514250) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260715) (lf 7674638259462424887334) (lf 3260715) (lf 3260715)))) (node (node (node (lf 83572078723204) (lf 3391845) (lf 8781695121958818873412) (lf 83572078723204)) (node (lf 1351139264859291660) (lf 918820090991263772) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 120410282221763) (lf 126456722931776) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080077512) (lf 8781559980984648679432) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1812127763) (lf 981870486713761803) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 918836583665713192) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 9150593986731289870426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 7674593214670058078230) (lf 991349) (lf 991349))) (node (node (lf 8043492070650799079562) (lf 1008916276754251848) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 126455380754476) (lf 175926223028256) (lf 175926223028256)) (node (lf 104576584816600607743361050) (lf 16443179172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 10200875032) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 13690830902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 738672811387830280) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 7674737338654227218470) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 909828291610361904) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 105563317338136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 15435874358) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 738678308946051080) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9150611991234194735176) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 7453205258689818394636) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 1116987274916986924) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 1117009263874179112) (lf 34638576115739) (lf 34638576115739)) (node (lf 14295916691) (lf 134705744666728) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 6272613645666841002010) (lf 1007675) (lf 1007675))) (node (node (lf 2214846487) (lf 1035944471588290644) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 918844280247222324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1826911) (lf 909820591069544490) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 1071947981786038310) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3195211) (lf 909834889216999492) (lf 872488965)) (node (lf 25841543503907) (lf 8634058094784834912280) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729259970569) (lf 9150539925943575281722) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777063) (lf 7453232278088559411208) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385035) (lf 3506557) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 9150611967044938924060) (lf 12819226795) (lf 12819226795)) (node (lf 1062962225558880396) (lf 8634085144969901506636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1648378493627121710) (lf 882806691430170636) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1677910025) (lf 112155286749195) (lf 1677910025) (lf 1677910025)) (node (lf 855786745484361882) (lf 11543150636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967005383) (lf 747674512212148236) (lf 14967005383) (lf 14967005383)) (node (lf 17181819070) (lf 8781397861293667696666) (lf 17181819070) (lf 17181819070))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1008926169741606964) (lf 15235342531) (lf 15235342531)) (node (lf 14967070927) (lf 134705745166440) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 909835987386449990) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3473755) (lf 7674755366246876266558) (lf 581639)) (node (lf 6862972516324592599178) (lf 7527046286976412385308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936859236700815496) (lf 7822338327135587500096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500738601) (lf 7305793433487435923464) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 1053925885017407512) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 119852807651368) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730831) (lf 8634085149367948017748) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 6493947550754970746902) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 12482723851) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893667069982) (lf 8412670155297269645356) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510157849) (lf 1103509462390210586) (lf 6510157849) (lf 6510157849)) (node (lf 3293443) (lf 7453340374375221149722) (lf 3293443) (lf 3293443))) (node (node (lf 106113677910169) (lf 16644104312) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840311491) (lf 1008908577555300406) (lf 125907840311491) (lf 125907840311491)) (node (lf 140752589668512) (lf 1103509466953613406) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457325) (lf 891813892429758502) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109961364447366) (lf 3359079) (lf 109961364447366) (lf 109961364447366)) (node (lf 130304007577771) (lf 1026906483658768412) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314800843) (lf 8043699260418551283784) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 6124994649384040972300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 1053928084040663068) (lf 14161207443) (lf 14161207443)) (node (lf 169332575739954) (lf 1053947873035026472) (lf 169332575739954) (lf 169332575739954)) (node (lf 114912858317001) (lf 128657491050586) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 7453250300183650320406) (lf 2040053) (lf 2040053))) (node (node (lf 2214830107) (lf 13422362631) (lf 2214830107) (lf 2214830107)) (node (lf 106115691421857) (lf 102258474139700) (lf 106115691421857) (lf 106115691421857)) (node (lf 120410684874907) (lf 134703463301190) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 882806692772347936) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 8264916047727113371672) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 1026937269984591926) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442819) (lf 828744803935240200) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 8781559997477323096102) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 7453367408067613327408) (lf 1335429)) (node (lf 1035923583015338118) (lf 8265042148516679974936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 105565599039546) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 792723703497883656) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 8634031075386093895708) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 136352864600136) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 6494001588452941152268) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256524826167014998022) (lf 116553870114827) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909018) (lf 1026943867054456872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14698569923) (lf 1103489669972656136) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 7453205266386399789082) (lf 2105589) (lf 2105589))) (node (node (lf 4228112411) (lf 14228217940) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 13422362676) (lf 5033730115) (lf 5033730115)) (node (lf 1576312652513787934) (lf 1103489672657010736) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244315) (lf 101166882258992) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 909835988728627270) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9150593950447406153752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028745) (lf 8412724206189379584058) (lf 7047028745) (lf 7047028745)) (node (lf 1071984270166999238) (lf 7453250292487068925960) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 81605370723245044590002182) (lf 702645114081869848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 136349911810076) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 125358016593996) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 1071957875780075532) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214797321) (lf 116557561364534) (lf 2214797321) (lf 2214797321)) (node (lf 12953559213) (lf 1116987273641377836) (lf 12953559213) (lf 12953559213)) (node (lf 14899888326) (lf 134701181485078) (lf 14899888326) (lf 14899888326)) (node (lf 2105593) (lf 7453250302382673575962) (lf 2105593) (lf 2105593))) (node (node (lf 35736342732825) (lf 15033171979) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734143692867) (lf 1026943867054456884) (lf 46734143692867) (lf 46734143692867)) (node (lf 1843297) (lf 909831586588475454) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 1071967772995338314) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3211615) (lf 7674737355146901635140) (lf 1630343)) (node (lf 8633913991695749628042) (lf 864776894657495068) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 8634031095177303195712) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 8560172030501967134728) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473609) (lf 85765396856843) (lf 3288473609) (lf 3288473609)) (node (lf 11879694508) (lf 112155286749224) (lf 11879694508) (lf 11879694508)) (node (lf 14966972615) (lf 125358553464916) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 7453205264187376533526) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 1008911878976176192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 8265123224305089069100) (lf 12953575599) (lf 12953575599)) (node (lf 1549304248150851608) (lf 134702523744288) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3383707) (lf 7674755346455666966554) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454621) (lf 6346382606463792283672) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 12885426230) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040483) (lf 738667313829609480) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 1044936279760633894) (lf 3211569) (lf 3211569)))) (node (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 102265050841116) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456714) (lf 8265096218100487585864) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245291) (lf 5903651734897633214476) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1946361875) (lf 105562444922920) (lf 1946361875) (lf 1946361875)) (node (lf 11437260579116744491030) (lf 13422362664) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008921229322191048) (lf 8634103170363527299168) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 7453277321781414592534) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164982626875817996) (lf 954875276826345483) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691323553) (lf 126450682740788) (lf 106115691323553) (lf 106115691323553)) (node (lf 120410617757850) (lf 134704134389840) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260687) (lf 7453367399271520305184) (lf 3260687) (lf 3260687))) (node (node (lf 15235113123) (lf 954846689523826712) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1117009263874179126) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280644) (lf 8559964864919107715080) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 855785095679164458) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p34288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48060ba81e2a3ff121428051fd8542446a41bc8ab106d47ee04382ad01a511fe044847e8907022424151f9907613d28fbc05d055e034a8fac43109dd45360cf807d229947ce06882dea3e30bec892514d81de0bec8a651ef848600440ac4781806e025a35cc0bf0f02218c44586b8a3db45fc3e651eb84fe45223c1c783017d47a613082de82670144099811ea3cf033416f51e5a2fe20fa8f1c779017d224e45888930db90d4e18c8352a3c345fc3f051df80a2019c89bd1370ec147761b582d8a2bb171427a512580a2457443187bd042e00440029124a2bb01443b4879722b920264448808a3b7033417151d986d2098416e51d78716475613f82e4a3a703bc0ce807f06320bec0ac91bd22a21e7a898c39d097e005c05f91310e9d474643187d0a39f034428251c9833e01f48e451cd9136208a419c80d1065472e1bc82e2a3930d4c0ac880b10c61e8a13dc04904f6471e0f88206a38b1dec05f51c3a30207128e0c05101aa024c03391bfa2fe1dc28dec0ef023908f603f823ca3770b2c1b951b9859631c23fdc8b10ff546de8a887aea36b22243e751b3908a20343bb51b1847e46be04991ad8fa2218c3ba51ab84fe0b7216bc26105ad46a6041827f22dd2a7e4508812946328c40818107153d28c6518810b13cd469e13f82de843b0abc10e51a58e0e1c7444f88b1115d468e3f587c5911e1f128d0c8870d75467e11f9127a24e1f32429c8b110a5467637f8707060208a41b6510fa2a21f323fcd10f0ff1228645188a0a3371e0405f50ed8f9243b4169516b83da45ac88d475f86da1d7c3fc519983be0e5a8cbc2eb05ed4656325908aa3271e1c4558762a3230504037518f89ae034a8bdc6f522f5463602d81b70251462e0a3837b03c545ee175917aa31308fc8c3c0bf22621f2a8c2c8a90f91460e44d87b8a3031ebc8bfc89b0ec945d602a822722e945f6029811ea29b014c8a6517b85ee435c18f517991761fe2889c6f505ee444c38351778f96455c16a5175807201928b9c8ab0edd424e36e871d212622428b8c7790f9202fc0ab8242a23f1b7488f886ca2df0124051516d80fe01540f6915f22d708fc3dbc7b722d322ac3e5516783be0e628b2c05522bd452e041804301451d66021818e8e9b1ed43de874d0eb21d84418914a8efb1df405f514ba29601a28b1c89b105945863f182d4a2bf07b410c515d80ca000c08e515b808a43028acc09305a61dbc8abc8ab0fbd4556044915389a2034a8a7d14f017d454644d8792a29f1dfc870811ca29b02fc3be87538ea61e4c09047e38eb21f8a8a5c007080945260248206a28f22a43c7512b80a644aa8a2c12b00dd450e0329119817e44643b05141857644fe02e821ca27b22243d0513b828a150a89cc19d023944de3a6878f023d44d645487b4a26722ac3ce4829915220a2898c8ab0ef544be3d581c6a25b0da425d81c5017e44643d54171810a05c2895c0ef225302fc3be91278ea61e4c08f47958f2a22243dd5125823a01943c788a90ec1448e3d6912191561e1a88fc8bb112108460438210a1a70224869511d8eb21ef2108c2b704b50826104801f042105ce0428172a23707b410b417381e605ca88cc8a90ef101d602c8074a22f00840188206a157011c85548ad915a1c723fbc08502e514be1fc854287b71bec1ed852e8ebb1d743fb50d7a1ae1fe20fdc1f903f61baa88ac6f70cc21c2a889c89f0fcf22c43f348678e3a172443388ae8ebf1d7c40751118092082a887c75f101e0dba886c36f0606442e40787f191761fc2433c8b110cd1fa637d85110a611d6e3f4836f0eb6204a86bc8bb0fc9225638e90d70fd1214644a86dc8f4b214445d87a4a21303e4375510791762142882c75b0fea0c0a881c33106660bc412c510191461fa22fdc02d005e17ea87fc1ff0572096287ec2b704ad43ee15a8258a1f3007401783eea1ef07cc0f8833484f307c413c8256a1eb0d7419850f380b201ba859c3b3216543c604484d90766120a877ccbf198e192c66050ed91521f72875c33b0669200e4548802a1d31d0c873c33f0e55439621c84211ccd00060038003000212fc2108403023e438e41790e191121e5286fc41521bb18cc37550db818a032c01950d98e3a21c486bc8a3116543560f981f50dd5434e26d8482a1a306ac0a081e2a19f138c06950cd8dca1502388c7470e21432e25e84f2a19306ac0a081e4a18f0164862c14700dd430e26084f30b3e20ec42ec8a910b9031e06381e6a183016422980728e1b1bdc38650bf8b9a135428250bd819a079a85dc05900e542e602c845100e542de1c582e2a16b13bc41488a9107542ce04484d908f542c62e8872a8b97172c39550af8e921caa852c089075a4292856c4d300be11041d58414a147134c85150ab80b2113c03950a980b2134c2248414a14f01642278070a14b127c268847aa147112428250a18e3a0db445788b11021427e35786e1213b0d0c395509b86821caa84cc5870e2a118c34d90978ad2425638e8851212722ec45650918cfe423e15c825aa11b07dc12b508b8dde1c1c3009089913e21be458886ea10f09b438e87d7111e22d2842c6af0e55420e38a858708c615ba840c5830ad541fe27d80d2a0fb03ec0b7507b8dca190c31f82bd0439145628a8517006541e638b82ef06920c72112c1f7056a089283bc215045d) (ReplayFast.packedGroup 6 0x37c6c7807f053a3e4c857817502b21e7445587df05b142be04180a5014607940f186af050e42ba038c11f00e23d247e68ffd00fa067c18c82a703da090c3e888630f4647bc758882d248e3dd40bc9214a48f016c0d58141025120b603e80e9105947be411901680e3047c03891ef248e1e4c8005247808a3e62037c05b00dd48ee26084cb201e112480651ef80b647bc91d92471ea63ca40a2804500dd492e1318ebaa48f0a740f69215247f05dc91f524380fe0c6412187d110c61dd48ab80030125480614e9200a47f05ec74b523ba47648f64118f52a47707b414e9209242b03b48ab5209904605dc7bc520181c60dac16951ef80b606ac0a09208a35f08fc3e587d11156218c3ef877505a6024c1b49200a33f098c74d515780fe067c18c923f02b101c614e8fc51e6601fc0cf831900e23dc407191571d46098c0bc82410fa2218c3ba87a32485455e4118fd8a10b01fc3d887ad111222ac3e7879d23dd208e021879380b648521e6d1570f9501c603f805b03560504094802d004e007407480711d460364131803d02f60b5e8d7824080e3016c0a080711b1e0b5c86890c9229602943a4833f21090b5e20b807f02ea05643cf87a11136222441187cf0486090400a800504c23e4c0538485041e17f41ee83cd1fcd047e08f82d71fc640747ab90051e160a6c03e81ed06a63df40718793228b3b041318179047e1f444318775007a024a3c9d02f1eae0d4c077819d00fa467c0218059228a1e4a8cfc043010636f4130914b014e3ec4039818b0e520d041868207041217bc33183dd0c251e4e0f6829b00aa467a1a9cfb1008a431c81742d785ae3d247e68ffd1dfe01f40cf831901de015415381ed05f648f216bc2d7248e0d4c79f8ef71d5603647cc87931ee60dac0bc8135033e45248db81c48f27011491d4353853a01fc0f683531db639f40cf831901b2098c12187d110c61dd43d18f070f263b7c0bc92438126000c0ac4793a4263b921abc36906150d4e0f6807f053a068c17d924306a63a3c78f826306d608fc3e588ab100a0d5a1a9c2fb034607b403f829d0632090c3e687cb113622ac3c9880522920d4c095836906d649261858f78a487490c862d0c5008a3ca2921c2fb034607b403f8055053a0c649215247853a3f147998eed1d4601fc0cf831901de098c8dec2410fa2218c3d1882d82f605623eec4cb0f1f3fc42248fec85af0164021882d237a3cfc77b9145033e010c14e91490f1e22a43d587dd24763dcc071836b038a05d416b914aa477431c80051bda37a3b6c92291c92476038c78f52458086490602c9144a4770bec0d181ed053a472478f836b2482226c91d524180fe1ebc3e681c5047e05d4130914aa47701543c9922ca393010c862c059218a3d4a8dec1ed00fe015414e819f0632090c3e687cb113622ac3c987b90f5a20148de80e323920bec88d82d106a5472602180591e0e431476f51bd808601648a2819f22923c1c90c8edf06d605dc0e25149833e015417d91bc905b010c02c8fc51e663bb40cf8053229202cc0738ff123921f3490d889b025620b403890a7082e11247f38fed073a100a8e4c0e31ee23bb4077831900fe010c14e824122d60b3c0ba91c9218e48d290dc0ef22df014c8935149808601648a28eed01de014c0cf8fc506320a748a48175224e45aa8a4ceed01de014c0cf831900fe05643cf879d113622ac3c987ad237a48d47c99213240a3dc208fc11f1fc640747ab8e551e1604dc89bc0ef033a1d4e06f8055226e45d2090d21b098217143bc88a9107613ca08fc75302423f347e28e371e663bb403f8319033e03bc8a4815902ea014414e916b0f9a226c3c9811ea2d701fc041824104c245bc7c95149863201fc14e87a111121f3c121824103d609848a48f9282430a9c09082fb1db63bfc6fd8ef700fa0c640f682430f9a226c3b2916aa47301f40ba80ed02b145ae06f813d22e9048615381211c223d2476d80df044e068c91d4753a4821d4c8b58fcd1f8a38dc7998eed1d460a7403f8319033e03bc13182410f9a226c3c98051023f04dc08f516b85f648e476d4753a48245ac920807d033e04847e68fc51c6e3bb4751829d0632014407782630ea60902090c19f00fa015415381211ffa3bfc18c81ed248703bc91ec2430ea71d4c3e64121854e01540cf807d247a0c640f682430f9a226c3c987b92236089c6fd80ef024148f6153819f1dee38fc113923ca4833f8c80e8f57200a3954760829b00fa07b411380df04c645dc11f516b9e6638447a48e8f1e7e0154153822700f6098c8b5523fa36a090a91ec0df247704dc89251b5a36a1e8291cc07d054e0bec77f8dfb1dee39f411380df063207b413191770485202e431880a900f0a9c02a819f06a6446c3dc889b100d48de80b82271c9948d67ec923385f63c1a918c04521e548be454879aa45b03ac096811ca45711242a1522983de489e15e913ea44b06ac069522380620fd2910c1250a85487e20885428eff02fc3bf888910c2166a8c3d1870485423e043908ea14f011c853407380b20114039521d89be191a90dc0e7098202fa90cc043218d485e3bf80bea42b05140375213808a431a908c17502b1483e0d58540a3a701548e9520d889601ca905c4d501a54826094801d2321481e15982e28f1722243c5520586d60712901c8290ec1)) (q (ReplayFast.packedGroup 6 0x213e406884e908b20344224827901a209a431c863111521864448860909b222442647b191121ec23a7c8ab0e9d208645588208e3b22e438e48af916e1c7244cc8af0e39225e45a871c912322cc38e46dd91321b7240ec8970db91d5e44886dc875320741d440178eae005a3aac755002d1d463a880168e9f1d3c00b474b8e96005a1a6c0dd00a20d327fbc05523f928de0778053227120160ca8804905b010c879421d80ba08723efc6f5232d1f4602c91908f9706b48c547c9810e43fa3dcc08721f51ed604390fc84f3021c13c47118dee1c423cdc04d217111ee044847a8157020c05540a78106029a30ac6f90c2911f6044847c89030224240422180ba088210fc05d043d088e02e822284bf021c12f4257810e095a12cc08704b1096e043825a8f1f021c846425d810e0972385c6f70e1514c637d85308f0f021c848441580be1052094c05b025101de02c8076814b020c05240a38106028a054c0830151184e37c86128c331be430c46178df2185a29ac6fb0a6914ce37d85328e1f1bdc387477b810a41f20b7c08502dd05b6042816c844b017411247798e821caa1e6c2bf231d047e02c84bb01a60afc7fb84c3099a1e3a038c11f00e23f8c80e8f57200a0a6c03e81ed079a3df40719145203a0f347be8f57200a36fc6dd806f0eca39523b7d0ed047d1d9611380e3032a07b403e829b00aa03b409c8177007245d43b087630eca22a4455889b0e961e6c3da87c90f0e1ebc00b880502b6457c88d823f0222071c2f2850f06361c04132858b212501be03783fd828a40ba037c04300dd0f3680281ed1eae01f480e829b079a3b0406c8263007a05ec8d843cd879a050c81743cd9eae02fc72a901d01be06ac80281ed00fa0a6c02a8dbd00b604a4016801d01ee03d48f781750afe0f3405e86eb027a45d43b088a90f9245c411f8a3704c217ac1078fb0879b04f401c822701be03b40f6807d053601546df8dbb22ea1d843b188a911561d2c3cd87b50f921e1c00b815902b6457c88d823f02221794287831b0e0209942c2909285b31aac39540bf80b6010c8c84071823e01c416c80bf1e923f347fe8eb100fa067c153831903da090c3e888630f4620b480b916b05af016c0d58143025102fe14e80bf05ae3ccc7088e8f1e7e3c7c113807b04c607b411f83cd24010b5e0cf82d700aa0ff471f8eab1ee6037c113803706d605e409f834da386019216bc07d053a3f1471b8f711d460c6406f8179006e098c16b40bf817e3cfc75587791c7e06ac02d8129005a00747cc813d02f63f1471f80df00fa00e48ba876311561dbc04980ff84c2081a05fc1ab053a016c03f80bf1e663844747803900aa07b406f822704c608fc3e687cb0fa2226c45588630eca1ee43ef87750f7a446c1698093025603fc1a68129005e485205fc07f03560a7402d819f06320e3c0f682430f9a226c05f81290256050c86140bf853a01fc18c81ed04861f2c455877b0f9a226c3dc87650ea201540cf802f01d2455c8de80df044e02fc8af84bb0c3605ec01c801700d2100420b84151d8946f60bd8de4871f01fc751826301da46f216cc11f05b23d247e68ffd00fa067c18c82a703da090c3e888630f46405c1c7916b900a3dd2518c13f038d201603e80ed02ee05621c7c05b0356050c094801d01d203d419b8a3085b301c408f838f1e7e3f1471f819f05b23dcc1b58804941b17dc019480581be04e40bb91c322e90b6616c87798286400216cc1ab1b323f14041805b0252007407491ef02ea0b6409e80df00aa067c03e829d22ea1d8445487790f3602fc0ac84bb0692034c50687e18d8a0b0216cc13d044e037c14e91750eca226c3f082d88faf1fac3cec88f0fad0e3e038811f071e1e741fe8e111e3e089c06f829d027245d43b2889b0fc247721fec05b053a01fc0f6831904861f2c455877b0f9a226c3dc87650ea2067c02a80ed22ae05dc70c80df044e00e405f915f002e01a425d861b07360ff420b84151f091e7603f829d1e663dc40cf831906d62014455879d0f96090c8b58011242120164028354a49f04e40bb87a1a10a07121c7c07f053a01c408f87a103da0e3c09581432186226c3e6824306323d4a861c7651c9a1ef606f9174871f07b40d5829d00b604a4016801d005e03a407a83371462384406f822700721ef41c78f528f7b07b402a807f034e3d8429e8f5d085201a43b088a90f6a1f2488d835104850e3e0d58d5123de061c7088039044e037c0f6805500fe0a74041805b242a090c11f8261014e3ca4242838f03d216fc9288f5f249e0d2488d90c30f7a3d84431853d0ed23d742148068a4a312b4858524f9c2204f450b438f871e1cac926c6ab041548560f6805500fe1f343e5889b11561d443b287b90ef6005c034915f017e0ff420b861b097610547ae51ef8106029405181e3215e1abc19f828c9463020c18c915702ea029405181e503c61abc3a4833f0e561bec36f869314622e223d0c071023e38dc79987a102863f623d0c319033e06ac14e805b025203a43d091ef1fb11e8601c80df00a206ac03f836903c605d40ac879f0f42226c44487650f9e0904165813d00c947be074801d005a0c640cf8d8f00fe0a7404191ef045a3fd47c990af02ea061c0ac87a111121f3c1208261014e082c35586090e561a4c1c78c70a3df03a400e8319033e) (ReplayFast.packedGroup 6 0x47d68fa800aa3fb12b405351f583da0a6411f87cd22a202bc4168141028e0a3e1df8f06823f002c0f6829900e2047c1478e9704c647be11f91d10eea3a5c91f91f4851f07b414c828f1bca098c11f91d10eea0d5a1dfc0ef22f90d5e6f291bd23e90a3e14789f924260d5c8f7924b03da01fc3b78369077d0d5e0a08ebb04c607b414c8356a3df484c0d681ed00fe078c1b4924b0edd27e60f6919f1fe90efe0d689f9031e1ca419e83bf0d210d5e11f87cd22a20d5a147c1ed053201fc130823f0ede1f341b491510516484c8f7818f051d47d601e8092a3df484c0f6829904c208fc3e6915100fe1dbc1b48343051f43441ab428b851e1ca4145411f801607b408f8e1900863fd4130914b014e3db48f1c18b0e5247760398207041207d41ee861322b612c28e1c20703ea1a4a87fcf85089201ca08fc00b00e2047c87f8e4ca38345743538e590a6a46c62968ce4a35b0eac22183f2a32f01241438187014543fe0768d251a42348c0f68055053201fc1a3837b203a098471380490146029c0ba818721fe050c6fd819d0f2a0bf417c91971cd212b4255872b1cb214d439780410a5a1a440888c5f0f0a0dbc89a874b102245942f283a11125465e89491918982130c73587331cdd457e353872aa1ff348c0d681e922b21de280ec1ed1feb0a648af411f80e2047c90c8a369fdb43643024a3784c2452c02180a7030e36bc51b86a7165d28de395872f0d222cba3cacff70f2a28da6c7c2bf01a50efe15f8366823f002c0f68299047e1f348a89219008603b43e8811f1e0d0d5e783823981da047e0ce917c801701c487f8f7106ae047c71b81390016047c71b822d1fea3e4c07182990092363c1658051032a01fc0bb80ed007240740e282390f5e1eac3a5917f0f120e6c0338111082e0efc2918fe70c220fca6c7cf931b1e3fb28abd1070ad13fb60768049032a455c8c2823f03d6464420b8435085210ec7f68fe6a32300e407680670ec6448410681110c2214b47f3515780721d843c287ab00ce04442a481c69b1f3f640ba80491b1e028c1bec289050e1cac1be9156823f047c7ec518b8126001411f411f8276047c005438f86d20d9a005c29901c63a8c1318179032a01fc1c780ed007a024c3b8876d0ee61e2491791850f620444087815b047e071c28585850fbe002c3f2886b1b1b441c2cc8568823f020c08f882c86af43fc7b883571b1a38da7f8c19502ee00e41a64fed9fe23fb48bdc61109560eac1f84ff38956029a6c8c23f23da01926c6c05101c606546c88d8d053201fc0bb813901da00e403287610ec61d9c3b4922f10d644843d887e302b604440e3850b0b0a16642b49107115a099416a4357a1fe3dc40388ff31d4605e47ec83570312237408f51778d520a428b5c093116f46b411f43579d46098c7b880e3053200f41ab88b69fe73dc4041882d1fb2047e09580e3032a0a6403f81451dda014c0778f9300e6047c89447dda2de08fa08fc11f03763fcc26087dca1ff01c487f8ea304c603648b58e37006e3f648b6812b02863bb40ce80ef22eb05ec049877122e345448be516d86f60c2a8b5cf9324263f628afd177047d0ec638e881906dd0ebe1d883af0dd545760248289095e029a8acc0490512029c3538a44a1ff01c46c790c31c6e43fc1168f931fb23fd41bd915d030e45640248289014e12bc3538fe70a6a46e42968b58a2bb0dec02480a305120a1c8acc72b22af1c2418650ffa1fe3f628a6c4c309e1451639f870ca1ff430c71b80df00e245140a190ff1dd945161bd81ad03c607a40c390ff1dda44e68c680f5066a449e1b382bf22371d042d48734a1ff00e4076819d025e43f603290fb8ec243b68a3917ca1cb0bdc18090df8fe21f92861d2191fb142460bd907ca11b05d405150818a0a4944280507d81da22ca090c0e7024140760ca924e91770694893476f85321dba45cc2a3248522de03d9158916b017c86f474d80ae1d32459c2a322ad22c607091f4915713048ae48a9854e4532451c07b2381226e0cb922c9133017c9064133832e04ca3c0c07b0f01223e150916c911b1c5c8bd488b88764392034c05100d10196028806480d70144035406780a2019a036c05100d919f6389867c8cf71c4c33d46798e2619e22b6c7150ad915a638a85688c071bc430146058de218120acc07d02b1085e02a8216812f01ec04b409b80f6026a11fc07f047d056e03e815a82bf01f40af440780ae101a202c0570809024e03d809288cf0204233440380ae100a204c0570811057603e815c8437015410d421980aa086208ec05302391196040846488d30204234409580f6025204cc07b01310bde37a82f6848701fc12147078dde1c1a18ec717063915be38a856e8ad71c542b548898e2a4202190c71706410c7e38b831e848301fc12046078de2181a2ffc6f10bfd1806378860090a3228c42847f591461fd23e1c8a30f8521c64518870910b22c444c475191361d42425c89b10951e2644d878890d722a48f1474b91521d2a41ac8a91109206e45488349033206c40c4801903620023f7c81b0fdd1f6e40d87da8f8f206c3e347a990361ea2434c86b10d121664358858907321ac41c47a790d61e9a1d4c88f07512206447888090f3223c43c4873911e21ca3abc8bb0ead21f645d887c90ef22ec43b480d901a2232432c80d10c9))) (q (q (ReplayFast.packedGroup 6 0x8a47b14fbb8086098405180a723c63ca27c2c0e71fe93d8e8e28f63097e112c7ae47bb8532010c030800b061e04840f681bd01c608a441690bb025605143dd823f04c2028c053818b0e5212c48ee84511f791eee3e687cf22a21ec43dd4f1380860c3c0058f131f0a098405384ad1f5a470c7c2804304c2029c2558535236240da7c4c52d02213e16071901c9e2707b40de80431e260984051818b0e521c8c0f68f1304c23eb48e190451eff06f42e385db1a0d3c4e0718ff49e2343dc103412180e2002c090830e9b1f1cc43954357810601fc18985c7233621ac8e887ab047e071c130908c862712ec26084bf098639ac7318e6f0376017c6c7412186ae04ac071819503da015414c807f062605dc0768e27009204847348d23047e098405384ab095a470c7884751838e1ebc3c491830ea245942f287be9e23396429a852d1625348e0ca87cd0f9e45a48a8913d0f6247140ad81c70b3239ac3998e6f099a45f4731853d1bf50486071829900fe348c11f8261014e12140908e6b0e6639bc261919b1e1f218c35b4d23a2d246448e243138256020c0ca81bd03da0a6402181451a4608fc13080a3014e05d40c5872923ba3b9407683131f7212ac7da8f0d808214b408890ed0f090c4e13080a7090a038c02a829900fe04841898fbb0e663efa691c0e3032a015414c807f0f9a1f3c8b49151230644f43d891c522ca12ec3dd817701da071c0ad85991a4606ec8be8f0e9a47016406982bf22fa3b94789915b0c423c423ddc19502ee03b40e385c722fa3c321abc13b03da0a641ab87bb047d2856020852d01da27e61ce89f382221e2c3aa47bb84c206f44168e270092028c0c58729238627b21abc0e3032a015414c807f0f9e45a489e87b1238a20b40bb80ed038e056c2cc8e271cd64564399869113d90c3e00581ed053201c408f830f06ae3a5c13180d923dd0d5e114822703da0a641ab8ebb04c603640bd860f807a45aa1abc2990f7608fc8e8877506ae039c06c860f1bca3a6c8ad8eca86af0d5c86392130f9600d48f68e9a8f77098c8cf92131bc9183e73492131f710c3e114822703da015414c807f05a238647b68f791f12010c41690bb028a456c3cd844b1dbe3e1c7bf8f8501da067418742d1844e06b4307837b05a204ac41681e303d2061c3dd460f845207b402a829900fe48dc7d6904900861f4485d915b0f363c1c2259045206e03b40ce903f061f039c020913085a3089c0f6830f06f606b414c80af05a20b34073823f0f9a454430781471c4e4804734460f905a078c0f48a1513e6348c73481870d5242c2187c37b035a089c0f68299061e051c0a18d231c4e37ec024919701da06743078e69241a05d44fc8e6da26e358a4fcc04901da0a6415f89f9047e098405391c10d2246e24fcc19d22dd183e0ce82271c4e08a47368d23062639bc15f919700920dec0d6872f06ce1cac87b82890c1e083a189c055053201fc2619128861f0dec0d6882d03c607a46918e27030e456439587450625047e00581ed023e037c18789f91d2e46d61318ff4a26f0c541b34d9184c600dc6c849f9861e047c00589f9025646d40958143229a098c89b8e7ca29b07b414c914ca35f1f348bf87bc93f3002c0f6811f00e206b48d7830f13f146be06f829900fe098c01b91aea3db05d404951b583da0a6475d8263229b1ef48f6823e861f047c09e830e9b5f1cac35582089acb0c6c8494d6382b246d4121430f861e047c7b680491aca358c00581ed00aa0a6403f80ed0f7a00e43b08763226a46143a59121042e459411f82430bca1c046d7430f823e002c038813d061d43fe86a820ea15f13843b7c3ab08290c3e3b7830e9f17037c21d914c9b5f098418d80a302ea1efe08787bf02211dbe6d780490ede44743b487bc8edf07b402a829900fe085c8b287010f7a1d843b19185224208fc12182610e2e0c6c051817501da00e4087874b02221bd43ef85e50edd36be7d68143226e3b92187c1ad061e43fc02481ed00aa0a6403f8dad1b5e36c485781751f1543fe7d6830f835a0dec0f481e302ea061c6bc91590e821cac37b830e9af307b402a829900fe35e46be8f8b81da1ef401c8c5f8ec21d8c89a91850e96448410b91650486179408781110e020c6c3dfc7df0edf14341dfc7570fc9047e00581ed00fe01c408f812b0f7e0efc74b826301b21dbc1b49248877f04ac1df80d913f345b475d43bf825607b403f89f91bca098c1df49f9825648c44fc47bf823e1efc9228e18946f0d9c15f87348f7f01c408f92451c4e39348cb81ad02560dec0f487bb826244e46fd43bf8ede0da41858e4c823f047c06c83bf1d2e37943dd92131d751eee06c828b233e3aec0a389fa877f047c07380b3015e002c14c8071010628dc70c8f8700b23db462f91650f761efc870880d0d6a3e2c15f84d701a606dc1df4c5fa2b63e2431290fe877f0efc76f4a3781ce01c451b8d231cd2389c02491972422098416780a7095a12ac39583831cb214d42968c5f0e5e1a42908c071001628dc71380e71cd202bc0f68299047e1f348a892011c994836052925103cd480669181ad06f603b4900919722b242c40f45201828645f46fd51f5862a35ee0688366946f010c073807123ea098416780a71af6484c51b4d7b84c2452c0c38d7b1f7212b4255872b1f6a14d41c1852d18c1) (ReplayFast.packedGroup 6 0x4847c24001827607b414d80550ea208a442980011a4600f401a8ecb1cfa051403a845100823b0a000c055053607b411488530006065407189f90002098c3ee40019d963a6c8ad8ec7000600d40ca81bd247e01047618611000241c47628ec9235a14dc2984853832a01f407187951bca3b2c74d804522b63b1c5978e7d028a463403a80e910a52cbe8ad8ec7032a06f407785c71f7648fc0e3485388a2112c76191311d891d463a88853165e348e01e8de4965f06f491f8189007a39f40a289dc90a71d440f681bd05361e546f28e7d028a48fc0c489dc8ea307b4071829b00aa1d444fc885303da46d402090ab1d8527e6077807d01c6379413181791a4608fa429c195007a01047638e9b1d860004762844500e51d4607781ed00fa06f414d80550f2a379491f87511d3601cc85584491d863b1429689f88f2b038c0bc87528ea31e5417e82f901de07b40ca807d01c606f414d8055247e358c38b87531a763b1c2e387508ea7098c8b5411f8016018408f8f3f1d1e3c7c0f6826301b21d4c70882271fe91d4e9098f28823f002c0308071061e3aac7b9811f1c7e04f408f8e3f044e0dec06c87531dee050c1854753806e01943b082d1a28e08e208fc37b028e0c2a005cf3300163f12030c071068e020c030811f1f9a3d247fe8e4700aa07b4150807d05a23dd40ca80dd02721d4c812885304563e948148e27165e3bfc02d81b701da05dc6b1831b1af621ac25d80d3057e40ac26784cd204e14f48114e27809200ec80f84ab0c2211341f88dcf80620832597c0ef027203740ca91df00fa06540778139142a2cbc7d24dcda1da35ee3c287ab021e07146bcc2f70fce20441b64b2f886a10a480f9023111f01248bd4853827203740ca807d054207b402a8083068e223c03287610ec648bc89a918510d644847fb9165048612ec1778701165e3bfc181805b036e1fcc0698853057e03b40bb811120561d2c0ad850d099e16142b44b2f81de43f2447c2a103da015401a803b203e12ac0538261047e223c3e691690c3645fc8e290ad00da0ffc811475381ba065401c81770876019c3b387b10627171c0e342d19e9201f47fe82a103da01546d181ad06f60b4477f819d01de04bc01c83130ea608ac7d290290092465c90681751ac60c5450a8d7b21012856223844d2046407c1ce89eda2fa43843aa475380fa067418980ef054207b43a990fb00d51d4e1bd81ad1b46105c3a98175030e358c8fa90808ea727b4025875293db02942558753886a407a189c2a100aa020c81280e10626019c3b0886b1f7e12fc02f9022862710ec812411f80c201c408f8fc51c7e037c79f807d053601541a380ed00720c4c7b9819502ee04e43de87610ec61d9c917886b22421ec4402815b021e04440e382eb063a142c2c285990ffe21642b443139e7e03b41688ef7033a04bc3a942d186f606b40a181e903c6061c89c41219ec612fc02f900c823f01840388fbd00aa07b4189811f044e384418782d102410a1e14482870e55048609d82991c2205dc07680e31c4e012403f8d23047e098405180a7095a062c1a091c32371047e7de806100e20d1c08f8121226d0d5e8bc88ac82430c4c08f8fbd024204fc6bc8049229a098405384ad23862cba08fc11f21190c4e7de81ed00aa0a640308071062604ac4f682271c4e38447348049061e0654073835693db0c4c7de806100e20d1c08f91370626047c0958fbd024227b40248d7893db038c0de812b03da35e47fa82610146062c394872323863dfc6e68dcf0ec9047e0958fbd03da0a640308071068e047c7088f1f02863ca476d914d009200e43de80eb04c21d843b180a3230a44840ba8a1486273ef40f68055053201fc030808300e227b41138e271c2239a4024830f032a039c189886b23361eac8e8823f04c20b2c05181750b8e072a4f6cfbd00c201c41a3908d13da44de70881ed053204e401c87bd0ec21d8c7949135230a4484024821722ca08fc121870104c2223417780a3063e05d43fe810f0fea03ac18149eda11a3ef409089ed009204e46bc49ed827e07b414c8d7913da46bc11f8261014e1a9c8e14d7982ee35e2846cfbd03da0a640308071068e047c7088f1f035a0dec0f481e302ea061c89c80391db604bc07587bd0ec21d8c8c29121142b090c3ddc88d021d018602187bb00c23f347a48ffd00aa07b403e92191eea20b4095817701da42ac85d901f0892010429689f9204501863dd804300e2018479f8a151ee60654879812b028a3bdc0bb80ed1e1a42ea838c5c3038e3eee8db917c9e1b113c7869006942b010c0d6837b0f96051c0f4818700ea173489c84490a89018602182991f7a07b403092191e3e43cc09581451f763b6c075823f032e45ba030cfbd03da015403f87bb008601841878121045220b485590bb0256114c224906520e205dc50a501d8a5a01044fc4fbd80163cca3ddc059010601c43dd8fcd1e923ff48128055054201f47df882d0256051c7ba819501ca3ef27dfc4c11f7e06ec8134fbf8976130c06982bf20551eee02c808300e21eec7e28f3f201e015414d807d01ce3d8c416812b028e3dcc0ca8fbd82ee171c7c2c86b225d3d8e2608f63037640427b1c4bb0986034c15f90148f77010c03f82990f763ccc7af805503da039c41690bb218e051478f8edb032e3eec11f8f8522d2)) (q (ReplayFast.packedGroup 6 0x2c0f68e2700160004465806f11963c2c15081ed205e369490d823f04c2452c0c58385870a0b926d8c8a9001607b46d88e37a0fa39526d8c8a9001607b46d88e27a0fa3b026d8c043218e22a40058da3a05e232e0f6907c9153000400588a91196279491f82e303da0a840ba914b04c208fc3e788091b4a0da46d18dad82ee3df26d1c2a11b430c641aa48cb915205d400582a103da01fc02a88cb1caa379418c819f0106090c3e6916922a247148a484bb1bf6365e02d92249197002c15081ed00fe015400080591b2e3b0418c819f04861f348b49151238a452425d8e7d0356050486880d311960e241994d97854207b403f80552296010c130823f0f9a45a48a88d9721a2431c81791491e0d365e021808300b220b43e881d701a612ec8e28d3b833e067478548a982ea002c00088a913ca0a840f680551b2e48fc6d282b302ea01fc8a58d3b04c20a0c14290a3047e0ccc3489169238a312418c905d099a41526cbc2b3054207b402a8da11b2e3b1a6d0cda5056605d415081ed00fe01548a5826105060a1411f83330d2245a48e28da31b4136960cf81951ef9368e261905d063231226d0c1771f0d366e8a891489af705d48a589e582ee3862454c0010566033415081ed00fe01546cd81e713ca17344548e551cde39ac18c819f099e461a454c001056603340f385cd21a234ec7608ecd1d9239f426788a89a77010c85d84fd0149279606681e303ce0004159807f13ca365c69d8e551af639ba69dc5bf0566452c0218261050a42ec052823f082e12143e984b1108a111427784c3097e41ca4f2c00120ae39a47638d3b063243440a38283050a48d419989e49b370b6c1c58ebb229639326cbc07f1d823b346bdc319033e130c8c34d3b9cd2452c76347a3890a0252005c0010f46002a3cdc2a50ef9002e0058e371f8a3f8c3cd8ea301aa34ec7c980371e66279c3b080670eda0254049826113ce1e140769091022207ac1e18207009a3f9a69dcf330f3605ec7514d238b9a079a597c7430e6d1e6e000879b0f470ac48e58fd88f373ccc7e287a31ee23f8c1518b2f001638dc06e83190f360da400091d51f251e8e59780011f8a3ccc3d18fe318bf0ac41bf82e28f4703b43d188b2965f05d400091a91f2528560dd836693f3279c3b080650006001445949e786320a8c917918501fe0044121438187021caa3d1c1eb23d63e4a07fc319033e0562005cf330002002c7ec8ea31f8a03fc7f1876586f21d9207fc17b01da0a8c18c819f212205640f587a31f26474402280ff04811d9615882e2801700047998fc521863dc47ec800b0eca3f8a4f2c69117b10d6e1ad80d285030a0434981f50bd608324f0c2b10376482a4eec1bb00e123762f88692903b14441ed438f871e07123d0c5c709dd1e6e0ca87a08f2b0e74201476586f20ac48d58f9280170c641518195008603b40bb8d6303d63e4c13f8206800300040059016879b06dc02d83cc8c13186c20a44e9838e02548b987ac801700040059000861f0ebc1f94133806e05e41a6411f802a100a04cc3a9103901c615f90ce80c317ac34940358f121dc2005c0011ea601c4095800b03da0a6c0308263047e474406c807f00aa0004187819502f21e548cd8751006a00fc7269037214e411425f903f088a01d2038c0011ea6002c0f6829b00c2098c11f91d10eea1f3c3d880d900fe0154000830f032a05e43ca81c723361d4404c803f0b7e12ec24284e9206e3934822844f09fd01860008f5300023aec187800b000201847268dad1b621d92030c0610086002c0008f130452010485d904908a240da030c043061e0654071800b03da01fc14d805500023c4c11480ed21763eb482484530f36112c8229037226240fa000c07100c200047e68f491ffa3ac408f8f750c1204cc7234645a45e056a099c2a103da05e43a8826704c200dc09c80d71f4a065403e80551b4636946d0834701da09a46b1822b063640a46bd9147245e1d2c435815b02663bfc322806707f610d4811901f009a184429d90fe8c8b035c3b1876722e61ec404a81c50b0e4282304ceb11e923dd40bc80d7031200f409d8fcd054206540f680ed1ac60c6c7d28045068e35ec8a39185047e0984304917d1dfe05148c689e700ea278401682150416279432f84110d7a1912304c9dd028a45f477f411f9ffa3d24758811f1c8e04f415081ed02f61d4413080551b4a3684134822b1f4a40a46d188dd1dfe0b5c016801d01ee03d410586090dd523760bd80ed00fa067401b80d522e21dc43be8095097612143a99025142a14023a9c43b23bd1d4601b80d522d509a60bd80ed006e03540f6807d0542015462f8064823f484c7d2400180c201c4005829b023e000479f8e8f03da038c0be803d0ea5000600087511d5604e401b81791b2e366c113819501c60d1c03287610ec61d9c917917322421ec40498095038e09a42c6871d100203b4402810f10a70bac18e4751853607b43a880370f291d4669d8d3d0ec9000609d80011d5638fc0bc81bd0ea23bdc0a2818913d11d460008eab007a03bc0008eab02f238fc0ca80e300aa0d1c3a882291f32404c8ad900f0b8e071c3d787ad0f124544899810f1136056417487df21ae0c723eec49101291d460008eab02f238fc07181bd053601540c488dd1f3201cc090c0ef032a01f4786900f0b8e) (q (ReplayFast.packedGroup 6 0x5f40a943c19e3e3a3c01b82a103da01fc02a817d0ea209840a984170f5a1eac8b9886b012a12ec24284e70a023d7a08ecf571ea63a3c01b82a103da0e2c08e80670ec246141e0823e823b3d4c1c58e8f006e0a840f6811d1db6143c1c6411d882e0a840f6807f00aa0bec075811d0f221e5c870874f223a485c1cd83fb043612ec3048f5c900f0e2c0a189ea8803354479480ff1ea50ffe3a085a90e710e1603380f1a37e0252001c06f00160a840f680010006067c6d28d3b1f6240bc1c5838d23ae05d41ff8ec0800701bc00580f104560a840f6807f00aa000400183851f62416c8178ec1006e10047be81790ea20984104861120a2054c3d787ad0f5645fc8b9886b00ce025425d841708621214280905688030e2c200450f82ea0ffa200c17b07ff1d441e0c26105c90e16000800b00de000c15081ed0632090c3e7913d070a48fc200438580160a840f6831904861f348a89149000201bc0018269070a04cc13ec38b071a063c13e82e4871b06ac1e04385a1223a6a134d0911cf9000e0018dbd1f6240bc07fc27f0092029c07f83851b5d03fe1c682e480070a840f6807f00aa0c6412187cd0f9e45a48bf9151227a1ec440491c5229209a41ff850f01fe000c0338da106d2475420b84bb1eda071c2df84eb0a0a3ee23b7c1b90251143e0ba91a902ee3db21ffc3ff02ea100607680fe87ff06ac8d48fad07830e2c0a181e284d30c6477292392351054e0e2836905c903c6037800b000203c408b8269033e36fc6dd82a103da01fc02a80ed007201943b08763226a46143a591211fee459412185e50e020c6c0a981110a1a1b743ae830284d3002c03782a103da01fc02a83c107fe090c38b8319063636ec760803700ca1d843b1913510d645cc8908ff722ca1c04917826887ff0a8403f80550f9a45a48bf9183238a01940369165097600ec01b841707fe186c761876f1d890f06000800b00de03c41e084011efa36fc6dd850e8b331a9c349450f854207b403f805501da00e40bb80651ac61d843b1831b226a1d2c8908ff722ca179438087be8803020c02d82a103da01fc02a81ab01da00e40328761226a21ac3a591650976100406990550566417429e84cf20b10f0615081ed00fe015418c89f9048605d43e69169235245fc8c191c500ca01b48b284bb0076105c1ff861b1f6a1dbc7db426981da05ec3a5815b012a04442f284010a1e0f0404c4133a1223aea078c2a103da03c4785831913f2090c0ba87cd22fe019477280370b3103c61508d3b224a0bec7d88dbf1b7603c48ea82691d8103c61b480f11e1627e4403817524660e2c76f81331dca16668d48e7c81e30da4150912505f640bc1c58ff11ef901be005800100de03c42cc489b8d861cd22ccc2b105030a0417143fd8d2623da140c3791ea503c6078828086a737ec726828f836e0de42cc831504861f3c89e88051c32050c0f481e3067a44e2140c7651c9905760ae82dc81e30ac4078808b18be0a3c0db838f06a6062414081951ef10a06150805903da01fc02a8fad008a3de41fe87ab038a0da416e8261050208fc47b916901a612ec8e243fda30a226a1a9c353071f05148c6801d21e50a3e62f82a103da0ff41478353071e06ec78380ef1ef241c482347cba28e44ba1c7cc5f03da0a841fe828f06a601643e58f07003600a415882a103da03bc6b183151f5a3de41038261047e1f3c3d8838e8f970ff415882a103da01fc02a80d3097647148b48243062a1f2a307c5eb0c250d4e0bc8f78851f022c158837905ba48fc130860e81e30a840f68353051e03c474b8195247e03b46b183151d7616660db82b106f20d9a078c1b700b20ac415081ed00fe0154041882301a612ec7bc819501e2466c90b817523a21ec40e291d9047d0a3e15081ed00aa0ff41478e7d1d7603bc158837905ba098411f923f1ac6166418a8a151d910a3e1fe8765051e3c1c041805905620a840f6805501de358c18a87cb0376411c2cc889ba3d208fa3e5c2a100fe01543e58f78851f1d941fe82a103da35ec130823f0f9a454414747cb81a644b41b3459981de22ea1fec195033a3b7a1a9c353017e3aec0a090c7003a46321a9c35302ea0ea473e8043218e3c1a1d4c1ad06fe0ac415081ed033a03bc7364353835a0ac43e58f07054207b402a819d01e23aea0aec261047d03c602c807f0106452c069826109764622037c00b000201bc7ab8e1101e23b6c7949231028a3d4a078c0f11d1e431478f81991aa6353c15081ed00fe015417d803d02fa226c07587910f2e43843aa9173224245a488e921723160254088821b04ce16441e0850d0bca10041d4889681e3431478f80f11e52010c13f91e3014d03c615081ed2296098411f87cd22a203c491e8eda81e3015417d889a80df002c15081ed00fe0154000806f06a636946d883fd1a42349472a8e19063222cc45c89e7210a090c00180f104ce1db40e387cf22d202542c6913d238a22b46c6815c87fb0b0c2cc8fb124620ff41508da503da3c2c0778d6306363c2c0778f7d1b4a00f46e64db1811648fa1a9c1ed06a6424472a48a985660b721a9c3530b3307b4848406f80160a840f6807f00aa00044548db11b4a01bc72a8de51c320c648e98083210a090c6fd81c70f9e45a402d913d238a057425d85991cd606e429e80d31cc60acc2668e6e80df) (ReplayFast.packedGroup 6 0x14ca70cc0a102d2063a6e6c3e50a6536fe1f085349b7b1d242e9467d912e220433e4dbb87ca185a6d8c24d21d536be2f5868c9b5b077c1ca4da588e615e26d1c1690af536862f785ed006527e62c789f89b37144c2bc4d9982d2364628c857a9b1b0cec39548cb8b0a232a54fca9f06dd07560ea80d29af70afc3654d638fb609ba6a9c881112d35461a3836e9a7709343474d25915a0bac8bc83209a4316cc39c4c5f849a0cba506c2eb0641281e040807f13c927e603e807b13d7070c0bf49e58bc219f2465c50b0add22ee04084c910d522e604180d291670bd4428c01d040d208e1a080d301060632404c04b0149201e8b9882a8f9f038406a80df1d6501a6202920300d11d960d7920a8a1f05f4049450d8df20832275c5f10d19139e90180668803010c05243b78566135c36543b58b620ea628c8578872306c4079816c871b1abc25b43898ae61dea1a9c2b105bd0d2e02390b885f307b415087bd0ec2461412187170ec6448401c82a901d61bcc37a81128553089c15081ed00a201fc01c87bd01d61d843b1874b226a46148908ff722ca090c38082f905f61794446831f02261ff42868850851f037c11382a103da3642140c5190b4215e213ec14f025109a615081ed22d501863528060842f05b40b880fb0af104ce8b99169231501be2fc8a0c801716a42e94003876e0ed437540018002000c005806f1c7e037407080d51ee6403c7558d991f3246a402480ff8242054a037c00b000602bc0378f7301ae0394755900f1ee63cfc07681772002010c41190bb1e1a3bda037c00b2002484c7cc400b8006000403780d500161004747400b800601bc06a80dd0162002c00080ff1d2e03b40998c5f1d8104ce0f683191166090c0ba87cd22a24524134838d026503fe001806f000203fc06e8c5f0eca3de20e4c3af07dd03fe001806f01ba002c0f680af0162000407f8f7d063203b46b1817523523db207fc00b03da000c05780b1000203fc8178fad063203b48d481751ac503fe07681c91b7a03fc7d841c983da0c6412187cd22a24524459817523520e34772415382a605761c883890e55054e0c390b105c60b9406880a10a0502b6269841480df000c000806f1c2202b474780d7218a3c7a056d1c903263ca2037c00300160004056806e82430a148fe40ad83da02c40568121237a379406b8e1907520d4a090c76502423aec06b8f7882431d94158837f024243440c7834305b9048675d817b07523c1a056c0ad1c9a02c405780ed03da0ac41bc828f1bf645c405887cd02b902b604182b103da02bc058805918be1d947bc812113c202b4823826105c605dc11f83690f9e1ec42e181c882433de40729044815b0ac48a5818b06ea0b82037c00b03da000c058800100de38dc09080ad02a5064e8d4827f03160d04172415381da22cc76080d71ef902b60f680ad00aa010c85d88cb1efa03b4072905721561124828901d20a904860058001000602c40378da3001607b40008003016201bc71b838b243204840c7834305c904860a3838b23b6078a037c1ed024248fc6d6831904861f348a8914900de48244f2412182ea05ec0a981211d7602fc726412183da04840c9415383da0e340c992191d82054c73e419383da39546fd815386324524887824282433aec8a58261047e1f348178d9b1e0d01be0bb8ede80070004001806f0eca400208ec2b106fe0b72037c0032002000c802800b00de000408e822b202636647cc80ff1d563cfc0cf82a700aa03b40bd812122923bdc79f8d991f3203fc755817b00fa09f47b9821704c2054c0bd80ed006e01f43d787ad0f5645fc3c49173226621ac033810f022202540ac815b03261f7c2c286a30786126441c87ec842f00dc4518093082e1db43b9886b0f6212ec0c981c7201e16fc2824121806e1e44870917322421d9c04980950222019c13083c304121844803411d9e7e401408e8eab006e01943b1917302f6024c04a86a300ca1d8c8908761245e067c16180ed021e0d2c0ac411da00a3cfc153819f23e23bdc08e80ed007201943b0922f226a05640908349042e07ac8f58f988243201c7f88f72823b05d41c681771ee501be0018f3f0016000471f806f20020ac41bc838f023a0b7477b8eab04c20674077803d22e9047662f8f7302ee0e3c77b80ef033a016402a8083008642ec0909071055240444ee901480df00040018e3f001640148008f3f033e0b0c0378eab01da00f40bd811d050245cc89091330126025408781590d460d2e3ef87d704d90a060cf82a700b201f402a8791238a452425d8ef7028a43cc03b801b2476034c0dc9010823b3cfc0378eab02f603b40cf82a700fa015415990151f3201cc91881451dee452478690e1201e130c90b406f81da067c0218823218e42ec77b8f73229205dc8a38f0d0f560c4c807400380160004037800305620a0415081ed023a1d941a58eba87f7110c20a434b85620b8c158837f1ef205e48f48750832713ac27384e8823b0ac41718379234e3eb2001c06f00160a840f6800100063d5c200811d032606640d381a31e3e3d8476d83fb0ec24614121834b06a23d4c1c58143140d0fee747803700ce3d4c1c5814307f60f062e681e8823b01bc00180010016100408e83c087f710ec7af43c19e3e3a3c01b82a103da0f0403387610ece46143d8823f04c2))))) (q (q (q (ReplayFast.packedGroup 6 0x454402987331bca34bc4478fd109921df40708d431f9d223e8be90e10ece037c786806500ce132425e822d082e3fe47fd888f1f2d34be7e58d2f1fd5379601c852d086a04442ae81750b7e079a697c0df15ef132478646b7859a1b9c37481430a8606b41bd854109be017c3a782a906fa0674077812b22fa1e44899815f028e1d2c890859705ce34bc89381e702ea00e4088810f0b0a142c2b488550743440417b42cd835a0dec37481430a821ccc2a184df00be1d3c37382a906fa0674077812b22fa1e44899815f0aca378c34a81470e9614c445c879710c644848b49151059a0d8c0d686e3224e1cc40f38175030e1cac44387cf1cb1057e0d6815f02b60c540ba912703cd0b3602f81ad09be22e41588297033a01f4029874f0e66051c1668e3b0d6e3922166c05f035a137c45c82bb052e1d3c1bd8733028e0e843be80e71bc238e47208e7303da19dc11f82cd059e2bda6f0c4df1a850e8639984c9097a39cc1d08e2c8f9f01047c4474f810e0adc069474b825603bc0ce917d0f2e218c3c8913300fa06b43998d4502ea1fa40ac815b062a15941b3829705760ac43a7874b0f9e37a46f08de31bca1ade33b84c90d6d378e87890b31a9f1a9c34747cf81de06748be90e10ece00e406f8067082e42fa3a7d17d0f2244840298e9f1d4e378c75a803903da04443a7852d07363abc6a787cf088242fa6a7d17d21c21d9c78680670986132474c84171d663ac4026849f07dd35160d685a903cd1d2e8be90e10ece1d2c6f48de701ce3d123a5c7cf00721ef4033843b1d490aa61be837b0dd2050c2a08543028e1d2c17891410e960c8c19381ad1bb61ccc0958d2f1eae0aa415886dc9a5f06b402f84df06c622e2695c43513e714b42ae474b80a606b46ed873307f204ac37182e706ce449c15d82b1056e16cc39881e702ea1fa415481870e56221c3a58d2b05f23ce47968f471e9201fc0f680eb007227ca695c0531c2238247038e0f01d602040f6804113e714b41cf89f28e97129c85942f981be03ac01c8d2b0f7a1d8c89082f91f123cf217cc0df01d634ac3de87610072014c03f81ed05f202643a58f65073e3d6a695c0391e6219d621a852d1a8a019a04cc07f007203ac02987130cea19dc7998d4f0f7a0bf40f687610ec61d2c89081110a5a149404c42a99d0a3a1c6ee8e911a5e34ac7418f130551376e07c83291a9316cc3fb46dd835a35221bec1ad06f61ba40a185410dba0df473d82b11a930d9c2d4832306521e021bec6e90286150c02f854109be051c1bd81ad11720ac46fa837d01c2350c7804d45a32604426a1c1ad1a46061c2e686e31b1e3506256850287431b8c02491970e620a1c8fe872a86fb050c374854300be06b42a084df11720ac415d8ee7028e37d41bd837d00721ccc78282b71de20a5c09582e7068e35041d081e701da060476b437d8dc61ba41158f031dc64354024837d040d35060a186e90f9b16a42a043a180fe07b402a8d431a8201943b091350e9645941cd85e50c361c04310841506063c0c3f9844311260e8477e46dd82861ba42a0854309be017c3e682b705760a5c0d6837b0e66051c09583471ec6449c2d9873103ce1fa436e8ce181f21fda36ec1750dd2150c1738ce1030e37fc36e4ce19bb639e41d28e768dbb05d437485430a82137c371872b0dba37cc76a803919c203b43b19121022214b477a88878756012c25780a70d5a0fd236ec6e90a86150426f82e7110e00e41d28ed301da338436e876299c300e47b08067095a105c27f46dda2420444770852d22ba3baa1d2c03900a2089c3de81ed0ec21d8c8c291352242459438083030fe61d743f387fb074a090c3ef810f01da0c7a1d2c07f0ce21c4c2f190f119c219dc6a48edd0dba03b41d2874a99c3351476d86dd01da149408848878dd2150c2a084df0dce38046f881ed19c237f426188870ce219dc8788dfa910f1b8c37486b7110e45a411f82611bde4354024924d014d33866708e009bff1ba42a1854109be1b9c37180e701be38046fe8df31bb637c43958ce1895a42cc27f86951bf6104422384410cee37fc6fc86210a5a33823e6c1ad06f60d9c19183290f993d8e19483230dd2050c2a1805f0a82137c1b187cc9ec31ef4033843b1ddd3d763a787629eaf16843c047cd86f606b445c85a90f03063c0f34775807a0a64131878104821f348e8917f0eea3c1c049817b1bd51e06131867121e21e0470086771bf51e0601e8f070ec645cc3c08093091205ec76d4f4589863c32789c6710cee43c47474f0d80a644a2785c03d01d63c1c3b087690ed646148a387e3108a45f405d819d1e1a44fc7854f0d844e0b547a2826303da08f216acf8b05aa1214244826321663cfa785cf371f16121424490b31e653c1e21d80669dcb03ac0bd8159833a45c43cf81589dbf20d48a3918501d645f405d80bd033a3d3476f82430d7607b430d821f1e593b7e338867721e23d22766c7410e693b2e266861f080921fe26c887e9d9306cc19582b706cd3b1e19587b49d8b44044094ec381420642760cbd31d472b6c32b8bc89d370e644f085da9d2f177c3004e7d90ee21b2737c7470e5539b6331870a84f30ae413c4e6b8e8e39a6184870c90ff0ecc20a43f790e221fa1f6c3ed00420fda731c04b094a39561d683ee9c9b0ba43f782f69c6f144c2984e278a26) (ReplayFast.packedGroup 6 0x1da63a1895c8ea7256401380c10252045c04180850ed21d4c4a487a30e46063a4a4c027018204a40618083010a0d9c48bc341116f076c0c648b380c22522447c98d0a96269241ac9990a9626ea3d1c7a30682076c1ca47e3927e152c4a347bf92b6152c4af47bd810602140ee818c8f4725444b38083010a1db40de81888f031dd42a5895b069224fa3bac95f0692251a3b6c6ff05de0d248864753804e0304094876912b2030c3a587290e460d0c1a083670ea51da60418085028606223a9c0890036021c386895312d2245c1a48fff047627548e18faa8e97020c042818e8dbb020c042818c8d77030c16f44e78e2a2212234c7470e190fee0be8e8a86fb0abc1be43a78096029a18ec69d047622b48bc831c874b07f40ff86ea86fb07bc10f4323814e0d0c052430787560fea17fc5c10b8e3e0a17ec275014d0be60d680d285ab0e2c17242cd835e034a154c4d30a0109a60f8825682bf06b4158837f06cd056632a8c9882af19443258c9482674224383409980b60262077c5e10c0902ee3a780d3010a0cd204dc3a3098a10a427384028133017c2a2409789c21cd2047c2ff0da20c1a000c37b00020c2a006c03709120252000c6e70dd206b40a381430a82150c26f805f0e66376c3a782a9011616cc6f18099000238447048e15007a0a9433b800d05aa0aec1588e071c1607b406c8263116e025a006c4df090a12242458e130176383a000c12b028e050c37485410a8606b41bd87331bb60aa42d986e709be017c3a78de301320034173819d01de45f43c8913302be00f438a819d01de45f43c89173011606b426f805f0e9e0dec04781331c7e46f4772809b062a08ec1b382bb000104ce0ce80ef22fa1e448909173106e3b940bd8111062a025404d86f306ce02cc06c82bb056238ec717823b05fa119c1d387be811f06b426f805f0e9e023a05dc5cd088213fa047c0ef033a01ec772817b062a0d9c14b82bb0562023c71d8e3f01b21184786408fa2fa1e448b9916900f6023c0498f0d04c61184723408f811e03647238e2f08c607b411f400d835a137c02f874f06f637ec7008df31bd600f4076817b054a19dc264800d1bfa173405d8133090a122c27f84411bf104ce04a809b01b209846fa82b105b902ee3b8876d0f1220d408886bb0a5a186c8568df8801b132433b82a501b6122404a876d230a206c2338469001a005445d81570485026637386e90286150c0d6837b0a821ccc26f805f0e9e0aa42d98de3028e04ac01b80d5013202ec0ac8269026612241668f06826700dc77f82b102f610ec09942cd8ec645cc06a803702f60252134c0d5006e1b9c37485430a821ccc6f182691df63bdc21d84c30912019c8f284f084d3139406a82cd057609a2166c26301aa00dc0bd88871ec109a637485411bb61ccc2a18367062a1dd20acc2a9013202ec0d6837b0dd2050c2a085431bb6022c2d9826902b10a3e285909884d3035401b86e7035a0dec39984df00be1d3c6f181430dc60b9c3748347052e0aec158828f1e0a3bfc7738ef102f619dc1b182690f463b8a147c12b059a348c0ba828f1dee0e9477642cd9df23bbc0bd83a4851f035401b812b02ea0a3c3b8917f00ca019c1138417217e3bba147c0d5006e137c04a80930916098c77a8ef908820b3205dc6e70dd2050c2a181ad06f6150439984df00be1d3c6ed85b31bc604ac76d8edd1daa19dc6a2874b06ce0aec1588ed3051e3b5a04cc2a901aa00dc0d686e90286150c2a0837b0256026405d8489097a3c1c3b1876b22e6211404a817503ce16fc21d84ee85ab0dec37481430dba15020acc3670b520c8c3c040bb82b2035401b86e7035a0dec39984df00be1d3c6ed85b31bc63cfc7b2843b00ce1d843b4876b0fc6211405d83670b520c5417881e71e163b7c0ba813385ba098445140bb9e7e0a9406a82bb05623ccc7a4822705a9026609586e9028615042a182a902b21b9c0d6837b0e66137c02f874f1bb616cc6f183f905ce0df405d80bd1a8a05d43a5836705760ac417c81331eca000404c8f4885f30fe426f8f391e563d0417c87bd08821d8c8b982cc8267035401b875302663d3479b82630f7a221e8df80928267035401b86e305ce1ba433b81331e5a3c9413487a3a1aa0984459413381aa0fe417c8263215a04cc30d91a08ea73d9c79a8f4b0cee0a3a3a5c3230116063a1bec0d500f60df43a5877122a21ada3a5c0d5006e137c166841700ce1d848a386b781d645f21becf5f1e823d9c07582a515ed056606a803700a201ec0d684df00be1d3c1bd87330dce0674077917d0f22438489991730ece057c0338565082e378c166837d0d6e1d2c1b385a9062a079c0ba81588e970a5c1589217204a132481646b7806e0354077819d0ea50df606a803701de06748be90e10ece019c21d803701aa03bc0ce917d21c21d9c03282270f2245cc772817b062a024c1b3826305763f1a166c0d5006e348c2e684ff02ea1e8a154c1ad0dd2050c2a1854109be017c3a7837b028e1b9c1be82a900fa0674077874b0a620b3435b812b00be06b426f88b9052e34bc158917d21c21d9c3cc884f0f22448444787bd1bc2221c6f290209a5f038425e8f0c910f1b8c4438d2f232e363a697c05f035a137c45c82b11a863e9a447c03900be06b426f88b905620aec14b812b22fa1e6442787912242)) (q (ReplayFast.packedGroup 6 0x20c0438029010a16240aa82ef0e2e3cec7448ed904ce1c74400831f05f644fc7974357922a0234084834f11f60f6c4cf823b0d3a0bbc04180870b260d5c0bd8ea887b72454046834f11f61bbc38b8089010e0f6c4c989bb0b2601844da86a10e3a1fbc3ef892487b724540468109069e23ec041808507b626641a8898101223a240aa88fd13190f6e48a808d02120d3c47d8083010a0f6c33d898701223a2447e87a28cf71d242a9854f11ae25d41fec1e109fa176a1edc915011a0d3c47d835113160424041808501223a240aa88fd135d0d46044808700c2020c015801b0d4e23da1a7c8ed138102360418085011a0d3c48b808d11f50d3e4748559117d0c761a086dc811b24543778717021204042c7854b011a22cc49f871d11c21ea44a081550a22163c2ac8555119224d41ed8939012205fc0de814a811b152c0ba85bf122a042408082ef011a1a8418e835112be223c0aa834f13490d460808109122a152c377858f0e2e0234350871d10020bbc1a8831f02aa24621a8c8e111ca040408489150a960c74046834f868e17f408080c3003600a404287430e6e1af410f820b07f90c76377858f011a0bbc37f85bf069e238418e855510690c7638b86a1115a21f4177823b0bc20c741ab867b068e055435987690e6d0d3e38b86a1115a02240428999047617841ab875702aa14242bf898c811b163c2df86ef0e2e02240418079010e02143df88af10d215642aa808d106a01844ca897111c214444d383db02aa26140488e88811b0bbc2c7823b063a3cec7798ea920020d441a7808d02f244ac25e84c70b9120d60ba8083010a20d44ba88e10a221e8c1ed892f1d111efe0448083010e1a5c351869d0f7e2724030899907ca12da084c101116e2564084891491ef12dc25a84fd07e504264a980c3005244fc084895083831ab437c872a82130de41c58083010a062447d88f703820c640844953867e2526041808705220a2c35688bc928f1804498c8730fd522de45b895891db0d04041808511d924be04889869243241c32b89c887fb0ff479341098106021408481c091eb078418848d1912a1f7a45bc8d1116e23d248cc8e1135d23d613080c30a720b7c4af88f491ff178430048fd811202142d2857c91ef251c0bd89470106021c0bb8e9291eb26bc47d815511e91e8e3d188f691db077c0c647bf8112021c34e86a10f7d22de1a08083010a22dc18848d191a223a61a0874a91a31fa446848e18112021447448d18612231647088ed118a042c46848ed820a040c49048e1917e238408388ec91eb020c04380851d023c8c1318f2491d3144c2bf475383b60c4229cc01b0052081a1fecf2105f63b42084caf705f63b3c0be8e7482030304013812912b21d4c084810107fa257c29c8309125e23f44d8877582aa223229cc3fd021211a44ed43fd820204243a98959004e03040948117018600a41b383fd05de23a43ba88fd05ea238429c83030fe618c63f382f68a731bdc38088f50e7e1cdc39c870b0a7218c437548e9a28a23f4042895f136205547a748e582aa26ba1fec027018204a447289530eea1c343a2895f03ce0ff44a0477582860702080c1090ea6256401380c1025204ac0618029010a0d1c4af895d11d205544a483ff03ce1dd44b486f70e7e1cdc39c870b0e1a14e429e8145227e0bd4375863115ee015447f89311232070c7018f1d0852040247fc34911fe08544b04af78106021478a817d1d0525a64a9834912d125263a1894886af1c5c0438085064235341ab49d5867e020c00d8087005243a4286c50d052525260608027025239a408489da91d3239447e834911d22524734495d936225043b483490e1a0c244ae49a9912e21cc2ff49478106021c0428e8502fa3c5a479c29111e3030c17148bd803600a410648939aa619ea3f1cd230e0d1efe4c3806113091e8e0aa89a88f031c5c442431d8e2e0c720e0c083010a1e040e043fd810a2394498894702aa070c78d41098182009c4af81290fd204241fe83fb111d1e060bb817b1d290ff64ac875311e2250437f82ef022e25741a4876d060605dc18f87fb0fe5042606087e90ea62564061810906ce0ff41ff87e287fb0ff41ff878087fb045c1fe815501060214745817d0eda0ffc3df43fd8dfe0bbc37787170112021c47688e90a1616141a483030fe61fec449888520f2177434b867307f904260608027025204241fdc74903c2252a0e0c3fb1e3504263f4875312b204243f187e90f46350c37f82ef02aa045c4ea8085004e491c16b80c10fd204a40958089010601e41a3834f06a2152c2aa88bd0e861ce429e8e0d1ea63a247a8803901aa019c262911882131fa43a989590fc61d0c06080270fd204a409580c3005235140a2913f0f4634bc0aa87e9022e2bdc1a3854b117a248439c853d0aaa0406044808300f2021c04281090202363c73f8e8f1d0637747428e8d038223ca6c7c08900f2021c042817d1e2e3c7c7018f151e3a0354479c06703da0e8c7ae47a38f4623ca6a2cd430f46055404180851e3205f47444d4391e634be4c9810b1249348e3ae88a695ef1bfc177815513ab0c7c88287fc934b1bbc38b85830a9623b40aa8357063d252e2d485d691670224043869d0d4222cc4a549678a0a12d23b4c3490ed1257e044808512b714642bf49498e8623a23d1c54b11d9) (q (ReplayFast.packedGroup 6 0x12764418697010201ec03f89b90d521a9448789b304de1f543ec9107107212741de83c9132214cc03e80810a12144c2b789a29c2b077c2ec4d638cba1c2a4c4c1ef227d220e44186ab1311220e4e3869700f601fc70a89890d4e27444898a071ac6220a70ac6af1311384e1ae87369c23193c3508e96855f0abc1114e0f805a00741064e0d83de0882056c0030159382e23d80609c1317ac3528614880f0e74203421989ba0ae434486ca800b001410c421b83da086a703c5190b6614fa701c5b31b2138063a087389bff41248278677200537f66fe8d0f0d3e330a6fec69b0d3232fa649ca4114520f245194b9d884a10da545cb9d1902042c5454157992e055c6494887806e221a2b9c0fb0ae501c602c80709bf7010c860420b83e2082a6fac6eb075e17d62fa80329be718d44c247b983ee1ee2443c0d5110e01926f8c0fb0aee1fda6f7c1b306560adc07983670fee14644b0853e9bd73e441138fa29bd309341464de7885a124401f80db097e0e744ca882b22c6208441f83cb0a9a13ba6f2c04708a201d20f2c1e5122e078a6f1c69f0bfd249637e85df124a1c1a6f0c2e9212537760c080a4936b00f44da4ddb8aea05ba6e6c6e10a8d363e10386169af31d042ed400b8e82002a6a6c1970d6d35260d2917c9a8b127c8528d439c6e0fba697c7e907dd10de6978431086e41d2697d05f087a41824e9c1870e55272e0be80d70129271601e817b022126de3c4879e936b05f42744035807a035c01a49ab8dca14ca4b6c42312d921962cd88650f31269e11d9078934b017c02d86e50a8d268619e816e8c0f24c430349119222265e2d48098931f1af439b4911922226f24b9c4170cdd24462df891092db107472d49638bc21a64300494d8bd218524a1c6e50a8524ee337866d0bd2185a499c5df0bfd244600c85550a9223344d0403582fa00d2480c5111b992356239868c91831abc05084b89117067489540698d42181a01ac095006a0442002c015000a01a2403c9b712010efe3b088290805017640380948033241446083bf09ca017c02c805d00321174330898e818f0ba46bc401980ba0efc02f80590032008c063820d12f2108421d8e24818f017c02c80c7111624cc10a89a512e5031e32e898e80bb0efc02f805d004a006449d852312da031c39f870b11aa14b47f283f30c22253246ac0190046198c106894c818f148c272870300be016401280190046235422e84570cc60fd410689b50e120064011820d136a0c2c095896301920b8c25f80e11286017c02e805b0a86001c42685610b8e265c1658f691222427c063499780ba3e324b6c73f0e1625b433188d492db016402e80190046083470d494d80be01747c8494380be017402c8421087638d21dfc09911820efc49dc8cd133524a602f805b0a850efe02f805b0a860efc46ac9790a9226f21dfc73f120a1c2c46a89290cc225344e585b3077d24a602f805d00b225b43318e391fde10a44bc43bf8e0214243798929138a26ac17485df0e2a0efc17b48d5934e24ec46a89430a9223344cb48d58cba235249dc61b042a250c2a488cd1275269e4d388d58032008c10680c905c6274c11388d51f4d2bde10a894c934f197433189a693a7016400c8023041a38a446ac8d5131f253410a89ca92df24c417b490386164512460d14506122304481496d8196274a481c8d911a7017402d8059026204f46f848c18e8e1c2c8a283091182233602f805b0a22150a460c8c10cc2240c46988cf0a922332481c9030aa215344b74903931e155c4b648c19182240c4a1854d136f265c10a893a9287250c10a89b69207240c2a6890093a7198c28248d58196198428248c790420f2a460c8c111aa231a4e4c3431d8527060758f0c91ab085446a49bb86ba0ce41cb49b580ba3e3a4d8c2271f3d269e499821512e5269602f805d0e9b17a4321450d8e4e1432003c767105e1094201800700cd08663a6821893331b943748200932b0e7420d8402931b010c03a4987a1b610524c2c4e1082926062f8869492eb12944b8c3ad08f525a6076817b02b515ce2b987f692c30d746a4495f83f644fa4aec33d0e55254e0c080a29283146c1dd86ea927f15d4859421b8542086a406c46b07691f4e3e9880d0d6924e62e9809920fd24d61ff911b057e16a43a086fd0dfe305c4a8894d0d8e034c0d685d6925f137434283bb08f9215e4408856924b227c43785fe8f4b1e940bf491986721caa48bc74921cd24562f085fe91ef1ca4390919891d306b43a748e58e52062a13cc5eb00c209e434643db8bd20f6a470c6150c26013472a48dd8bd6091c34748d786861abc050829087c70f4c1f1803291a31a8416582709193012c05548bf8112021c46e47a3821211a43d148b78dea2342459ce311faa107c7eb488f90ea1f1c11747a3818600a489f8109018a022404387a30cce01843658951120e273c4e98215106b3f0c7ec86771fc11e8e3d180c3005244fc0848951120e273c10a8fde8f47042432487a30e22241c4e7865313b51efe3a3870a8f4719240618029227e042438889db120e196c32b897d13921da62f486dd8822190a33dc3a111210236046895887b7197c30942678e02178c849408d811a099c4ed4357811202142be434f805244fa133c10908d102364a8810102122454046834f06ae23ec48c86ef0186) (ReplayFast.packedGroup 6 0x2f1c2a48bb497372e6c71f855517312e6e5cd854f17592a4e2aa8c4c947f2fd42a78be2944f28fc51385491469261e0b280851986261c5498fa292cf020c04480c512cd3ef67ce832e9f73160c6684edf9f723e8a744c08500523d6a127c0cb1dbe141425840c99d1203241278fa29b1f00c401085ed1b1d3eee26d84dd1ec52eee38a871317753ee606482589f6f2b6c32d8b9e9f6b194c5e64fb186620ccc0438f9c9f5b165c7484fab810a021c1994fa58a221baa7d1c33d1f3a00cc0b28f5a9f3b0bc417980329f3317bc1004f918666021c7c84f9786ba0e5267cc7150e2633e277acef5096d3e4e15682589f231d0c1ae910306663e2e15c87369f131c8439b4f87865e12743754f838222448c0e34f81915a441c8414f7f875a11f2661c6f919852dc65b8869b0d3a2d3a662cd150d3a2dd25a8ccc50d361a745a84cc596e61a8c6624f7d96e21a6c6584f798d3a2d9a7bac43909313dce15e864287b71aac1ed4f718df21aac4ae4f6d8eb63c527b3c89122023c5460c4c1b9e2a306a7b2c88510220dca69ac0911a6937d601982f11be9330e17885ef0dd52dc666186a316e112061d684809ec71cfc39a4f619a1e1a845b84f5fa116227c36c86308da31b444b74f5d8d423d3a7adc33506620adc12c4f578dce0cba7a9c595149d3d467a88ba70b2a299a7a8c58d0b1e29827a7c6f516d53d3634d869919493a26744825896a72d4c2c18b549e971bd477d8bf69e933d242c1858915353d26664858f153104ce34c81331229031e16580c6954b164c5524f47a1b22452418c86310613d160ed81909d1317bc7444f378fde3cda79dc5850b1633aa552c5850b162a9279cc6f321293cde36882f69e6b16142c8858b19593cce17383349e630d9439c4f2d8bbe1bf48ca4f2b85d21c043ab4b7f8dfa2dfa793c54b17813c8e2bb86ea9e3f03340f14f1d9e2a3042726c33d02d2393278dc4110a7d3c6638086f10c964692782c6fd1e093c5617482f69e2714b40774d53867a354a5a5c699169539362bd8cbd8dc21caa5b5ce4d0e392d365b586a10d3e2d325b5cb6b0d4632f25a5c69d0d362d2a549c05b0a8d2a465498f131522163454d4f138b1e16546514a938b22162c2c98a929e1701240524f0783860ec24f5c54b14e90dc63d4881903860cec875832f02a20d1c4f5837101160b0c1484cb38d361a646594f058c961c1a781c69f124919f634d867c9e030ecc26c847c88ab1154023845c9dff43ac77ec32f036605ba77dc7130bc21a6477cd0d90c013bde2688504964f196c3288b269deb120c26884b89de73bcc646855b14753bce2aa855914413bc6017848287cf0f9c2994eef8dde1bc45e54eed8e7e1ce2775c0cf02513b9e016802f04be03442414edf804a3b7a772c6f70e8a1caa4f2c69913c93b8e0e880d29dc30ef432489149dbf032c2414edd8e861cd276dc5e90c8d3b6684a88ca9daf0eec1d686129dab07fc0f886149da7152c2a78c8e87b70f741ed4ed183623b3e079816e9d230d747484ec389ba3ad64a084829d671c048494eb18fca0bda33ec5e30cf93abe01982f31d5314743754ea7809a0832752c65721153a7e010820c9d3310447034e958046032412f4e918e861ce2737c6f71cdd099e17482669d1b03340f44e8b941a435c3ef4e8983e2185a743c3dd0c2d3a0e02684b89d030fa473fc2050c2d39ee55f810b19cd39de0d480d29ceb0fa425c467d8e2619f2547c5490a962a3a739c2ad05c5391e3788e469cab111c32386669c9306a40f34d698b82171c6b44e478e261a647234d258e2e3492723c5e10cf939061c8854685ff390429682fe9c8314b483385c31f012e2638b8713171138fe2a4854b174138b65e48699179d38660dc827c924b192c49249b581ae26d2286c7250a19001e070800692c306d44b04a3181ba28c25cec4e5173901c604180709bd31aa46f449c581da27124b6c42b12d909e639482789bb707742eb41598c9605623eec0db0fb936be15882f89afb1d044a5450f807a143a69ec33d1c3122ae07288aa914700dc4514d39836a376a4e5c03d1395237635488dc81df1a6407749b9867243d2487c6a51b5d15ce0da857291071cfc38547c98e8a1c323c7c04321750e260da8388893b1a1c3e4449b8e7e1cda137c2b50f1d05fe49586f50d2e020403d807f121e1aa4489826f0fb6126c0bf8d3d0e3905fe24d890f1256220c03d80810d2e01fc354891304de1f548bc89b912ae441c338848500fa127479f8f9902fe01242cb80ab0ada05a44d6449d8936243c352892b00f6020434b807f0d52244c13787d522f226e44ab87db0dea09548888d7d0e39126e487892b00f61a5c03f86a9122609bc3ed86f50d06126c69c871c8937243c34186a5125601ec040869700fe1aa4489826f0faa45e44dc8957220e19c4394807d02fe165c2b689ad0aea3c8c87b911082ff020403d8697110601fc489826f0fb220e424d84e50faa45e44dc89570f4e1f6c24286f5136612740bf8e2d135a1c5438e417f80fa01ec03f88f9015605fc02485c51f3938ee3908734800b18a40024e2f82d215f2716c7291aa705a4503c57b13a31ba419a49b980fa01fc50649b38e42174a487c9d1121e24aa4d1c4e313230ae4069490f8dea243c38986971226225c03d807f0f3a09ba487c7130d2e1ab44e38d53140d)))) (q (q (ReplayFast.packedGroup 6 0x23fa33dcb9f0aae281227bc7150e2633c212cc2f1064e0962065cbb90e7e1bdc4ae8697018e0cf427b8903103a08244cc815102d2032c1b1849b0e720ae42cb832f05ce19ec6778e898e2a1c4c67b4cef8b161bd4457889110b2440465b8f768cf71bd46668f330cf52d368808f149333220c39f870d067a3a2227bcbcf17721cfc37b895d0d2e031c3898f5b02a205a4481881d1106192410480cb06c61ce42cb84f70de6162c6778b4c89ef2ebc5d586f10b063bea065c8830cc21cfc3868085067a088c7fd80cb09ee16ec2068ff11ffe14fc0a281431bde146c4cc819108ae012c7d14ffb91061984365849b065200647fd5001842a18aa7ffc73f09363ff627187389ff7058419e80ba9eb71cfc5dc833d1206220c3868e8981923fe474486e905e20bcc2a1805f088e102c22190f10966020c04f80329d130cf47448f5b066a0cc401182b706ca3fc40694ff98286062a7fbcff5067a3a247ad83350662008c15b836501a53fd62db846b0af93fc62dd8feb881a15127f3c4f701a53f9620686ca9fc7220c17b8649128d3f361de85349dc314d477088829f9719244414bb98dee1cfc063833d0d621caa5a6cefb17712d2e5a58b4c9f8f1bc477d425989360ae412c4fc5857a257a7dbc613009a081a736c66311050b3e2ab8c86818f1fa416780c7178a2ecc39f8e6c9f5b1acc2cb8f629cdb15247368b9e9f230ae45974f7d8a361baa7b8c4db08fd3d9e890882a8ad7441c2b542cf81920b3a43ec04b031d0b3e06387e9059e1cfc7b888831622198c32e8b710dea3d9c389871d0fde21f47bbcf15180921f637a87130e3a1fbc7bb887d19c6152464c487d88c61bd438988ad10fa22bc42c871d0fde178c33c86b31ec6165c2b486db05ed3dde78a8bee9ecf3d9c38a8cf69ecf2dc437a8f669eeb0f8c3094f338b06333a167c0c70e7e3dc412786f50fd2341c38982cf1ee2032458842cf8e3a1fbc78a8c0e858f0b3c16392169837306c66c4d8f8b1a162c5d14c4d86ba3e4260dc59119712fc626d847c818f03240634ba18e2622125a8c58d1951229645288790c55031e0638bd3018e20e65e287b98fd219f62a58bb284cf17a44e840c7818e363c33e826719f51266913863e84cf33e45a886f50fd22c4445788391802142c60d82670f72118c84c85c10a5a12623dcc6f516a222448808f1517e1099e3f48b1119f2300460d850b0dea2d444578859067a32ec5d0909902a2165c3dc826698372d4437a88912202306a600c7e919cd19f6063867d0fd22c447be8c010a961fa46674c018dea301c44891011e2a300233ec0c71b1e3dd42a58d07049e142c38a86f50fd22c4419e88af115a216443e8cb908c6420c0a88c4d0cfa1b3c37f86fd0cf2302c359865f13a3104431f467d8dea1c5445788590a16420c0a890990b2e118c4489101115a0cf433e8f150f72302a33ec5e30cfa1d5c11a8f328f73313432f84110c8614fc3dc89d09eeb1fa45888ca70dea1c5444891011e6b3c545fe4edb8b860dca706c7e919b12c4679a8b109b1f363c3f48b9a9b333eb42b44d8f818e1fa46c78d990a963f1a6cccd0b180e3cd437a824f0e3a1fbc78a8a3e9b1f1fa46c78ca7162233346cc8f4f17fd36662aa8c849b1f329c5888ccd0dea328c66d8bf518fe332466b86ff08c622bc4428839113e363c3834ca7994e1a8c34d8b58994f329c34e8b449b1f10cc7ba4cefa12a32da675c01f194132de2858888974332ec5d08cef21063422650c0a7031d301e38a871319d52c46588858d0b063282588cca30b0e33224d2cc750b1a31fa127c24f0d361a745a4424f996e1a8c5b240c7818e03262d98d98818f1aac12783dd1b1e3dc43a1833d0fd2341477a80830192269430b8f11040e3f140a8816100460d1c1b180d309ee12c422f8b11198a33e45e980c7162e301a588c6ab049e0f747b88d8f1a0a3bd404180c9134a185c1038023067a3c440b08fc506c6034c27b840d0e5e1cc40c083db1c1a1d0c3f48b11061a14b47bb90391faa40ec81a903d0b8a18a46814b119f9a2ecc30986491621269619e86e70bde0cbc7d1873113492c4676d9112849f1fa45cd8b11049e380c7db8cc519f23f2a7dbced31623093c701833d189a2c424c3c3d70c2d093e35589671ee205a4682824f07ae261c7db4c919922289a7e8c54b0a9e154c50f4edf99ca1a745ad4987867a1b9437385ef0bd2261c76f8731065d3ede0b487e916223edc6628cf917363f2e58b8fca9f6f05a47698b119a0a3dc43a1833d0d561fa437c8fd10c9218541038fc503de43541a3872f0a12190458880c717692c467e88ccd0dde3f347db8edb05ee1f943ab8ce50bc6320c32d8b109fa3339c7e78bb2999b1c543898ccc9f9f3b6c88986ff17f93b6e1748bfc849f05a4355824f1db5301e3798891115a440488388cb1e2a301a7e6c6ff0dfa2fe276dc1691a0a1aac76d86130c3217bc1034edb82d234140b0833d1ee21aac336893b040e3f1417881ef06c61cbc76d8413017539d6355809f1ce934163558021013e0fa477a426799f21bd46088d051742099c6844fcb9e9e3efa7e3c549193d32462a6855119213f168e3820705e20cba7dfcc110a922fa271fc58519d9313637385ef1eb52c5e2c5858519dd2a4e5498c5a818f2ffc6318b17018e2d725d0ccef0a16336a5cdcb9b1742) (ReplayFast.packedGroup 6 0xe7420d90598a5a0f2a82bc4d109460294010847aa0ab17ac3475047a08e204281ec199207941462f88d3aa0930d248224331867a0cc2823c7fb208b0bac18f503f85de0c0281ec0dd038a4604033441f883e41a281dd0d91bc5392e71886291c9540e617783490601317e19d8c5e9f2f34ec1268f569a771aa469d4007897e001a6a6c12d1a993d263a18f96871b02841c646798d3219e270ac7491c292a965528f489d031abc74049158d3224526ddc6ab1b7501c60dd80709bd30cec6f4450f81ae143a813c73f204d3fee3568ffa9ddf1bd47775035826245c2817c6ef233940b6029914e886310c401d8066911701f4445502b85b6034a814c5871121409e39a82bf0e711cee3648736876f0edc39d50258e6e0ae44ad833301f205ba54fca9f0e0d11ae2358578a0470acc166501f86c20d7c06948f78e820d7c39b82b311ed3e5e19c8f96a03b345434d8cc6a037012c0c450178d1e40561378646a0273ddc16f50118106022425b500f810a02242bf500da2661d8a627c34103be06424d2c9a50b16164463c4a3f947e313a803c5130a2e1fda802c3490eb53fee2f782030c293b5676a825e9fef06a43fb4ff582ce063a7f9c1ad03113fc601981651f613efe0ee85d7031215cc298426d847609b27dbc5a11f46060c2eb4fa38b4236427c5c085010e0cd279dc0891e753e060dd833099bb059c66e4f77855a0acc3474e0d8bd618547068f61809a184a3eec03f0fb93d6e37381f31f6d3d2e0d880f302513d1e0d987f690a300b44284f3b875a00ca509cb0d042a3352508ca130a962842799c677047d2f861dc847a947f28fc2aa8be08eb71d6c17b4f1d89be1052789c52102ce3c4c5f8857e9e2715e42bd847d02ce436a770c1630af52f865f08be30a962fa2734c03900cd390e07581971e1926c671089b11f1d38fe0dd85449c1b17ac34991c70c2937d60258ff29923048c28e8546944f135427f421f857a087a50fca1f1436156463f4a1f8aa6152c50f42cf9922289c1678cda9bc31a6c62c4da39c9e406c1138fde9a4b14542984d098322063c0e887f699ff028425a4c558dea3492627cfbf17fd2a4e5498c5518c615246354a939526153c2a58c4e875f0bd41d74c1b819e07a2503ca071f9208ac7214b519836162c5a84cef8dd603d42a14cdd8a4215ea503c229045a38c2012c3430bd61aa4126868f004a05a45038733066500962f586a9049a1a3c34984dd19de11ec01280890686337267cc3430ef133be67785eb0d520934347920711ad33c68c287aa99bb1b14069836519b933be37c86a921d10d6e1ac835a99bb05841994ccd8d52245a4a5c74903be252a63bc65715a1174e063833d0b520ffc04c836506c61d2c2e942718a16161413846078c0e0bda606c5430ede14fa603c64b179922560b4857e8ba71d0444a81d58ba6176c2d681d48cf3178433c464d8c9a344a5fdc6550cae2bfa5e1cccf0b0e32a257cc65715f12eee0ee8d7c8ad71d142d4856b07fd2dce1ae83fe96cb1d240ef85da8ad71f246ed916d0bad09c62b588ac81df03bc1384b578e8a445259dc7451cd12cd619e836502c20cc258cc3c9078e31da4adc3631f160cba44ac4f901a5215e2a58cde8adb19e442b856c8da31c4c2c38f808beb1b4430045f38dd617cc2fa40c78fd2031a065c45f12b5031e44a80c71632032c6698bbf019233a460480c719fe1c4c3778b630d3a16145b54b1981962254063854b1632032433d4b19975e2fdc3778cdd0e262d5c34e8b6a8197225406380cb1a2122565b9889501922c6460386f117762d9459a8b5f0d3217842c2850b16761bfc6f04bbb8d422c645b980c9180e2eec5e18f3b1e9e30325ddce3f0d421bc444888711e252dce58c8cd8912b2c640658d090d32336c0648b17180e1bc45e388951e392ce607384f096332c642a58b38967f1b9c31f4b399632162c06486f1019633e45dd8b3916e61a6444891011e2a2cfa5ddc0cb019233e458c858b0de21a84448910117a63c5460e4b598b761cd258cc0c9018e2d647998ccd16322eec5bd8bfb1e96332e32b8ae097771bc444891011e2a2eca5dcc55914652d660658ce69643192c32b8b2096331a8434c8b58943b0f241e38c7a9333455c43640cb8196031c68080cb1a0e032c0648bc51c1a33b434c87130b0a3d3c60748af960a161c58c47db8b162eca302c15103150f9e7b0869d0d322db21eac3bd0c090e862c58b5284b31c4c7a340ef8fb621d2065c6f7018e0cf439f8bb912ba1a5c0658c4d1d2202140a8816902ca05842cb80191cd604a4077825907aa222474483a107cd22262c58f3287431bd4457889110b20e842a48cce8cf7162c2c18cca87cf0f9c2c5858318f90f9e37a83e70e2a22bc44888590743222436d83a087cf28740838c7c87ab39ac33d42598dee144429a83e711060f546fa866881df0d747ff849b02d21cfc19e870b0cc21b2c7c882b3065e0e5c37481810a86111c22190f10965032e5dc873f0dee257434b80c7019609645dd86f51d1203bc60a8cf30b062daa077ce8913321bd438e88910fde21c478a8c1917ce3b8407783c717f92eee34b8bbb177a2f3c5e48b9f0b061bc444888711dc215245d94259867a05a47fa8ff70dd209642bf8da3066602242dc83630032034a4ccc58319ee30147e588ff9e2a24c447f496f92de)) (q (ReplayFast.packedGroup 6 0x34fe56c88990292196437b814f061a1c7c2eb853d0bb613540dc85bf00b604ac15e841715f615744268767127235ac694803901ba019a49cc6f90dbe1c9c38f86f70cce24e41cb91f70566191a49cc6f90dbe1bdc49c82bb1ca9226656c812b057a1c7c37088990a5a34fc6af8db71b8e05148558d470bb637546a6819722a21ebc15a8175151211142a14d5f95b2226429686e11a66112c228913b1b512a2637b86fb1736042c5478ab10a9e2a2269fc6f90df61b846af8d6b1ac2051402391ad0a8534ce37c86f70cdd226656c812b057a379c44c8d811ade051469f80eb1a9a1e443cc9121109e46bc3c78d33007a05f408851af882e114c2ae85c71afd226656c812b057a1b840398417113236dc0a28d471a9a1e64427855d0b8e48ac6ea489980e601148ad889915b204ac20b8451235e05146d48db31b56171c25f855d132a46d64148846a35f1b842a14de78dc2357c6b58d59028a011444c854295b32b6415e91b500ee379c8d751b595b204f437b83111a3946c62088666a35f43cc91880471ae9379e41692311a663604229844b1afe379c6bb4ad995b21bdc5234ad98df628cc2a58a3d12522b647b951aba40641c28d1c4a309a214028d0c6a10be93dce1ff911b001635f415f8f73231d467e0ef85d6a33b447c2ff49398e3e277415f8938a3370ffc88d800b06be0d848c74dd3a2e6272a4dac19b13692a2663f810b151135a6901806a9acf35a46e98d66a33316fc28150b5897e42d48384dd38b86171c6e9445b88b611748cbc4ab10112ade22084471b8d270e37c86f713862ada02ec0db20e2122402e5195a2e602525e5c6f90dee2f2c0858ab6a32734a42218d1ea323068c35b518b8bbe26a28c4cdb7088636a2218c0e1086116ae0ec85ab0bad096634c8258953f1bfc54f47659ee624a4370876501a53dce37081af241d2bee494871f0bae176c2d5907e95b31c9c37d874b11892aae2a5855314792a2e66f864b19c5270e37c86fb153a152c55546598dc61c9c32c49298dc224a232ccf8b02010af68c482bd1386153c2a9865913dd288656c810b149d196651086490df21bdc32c911094431be45fd8afa93870af437b8b308cb31b7c37084110a8614fc31f8643024a288215ed1890df21bdc4e18657057a3b040838a46857b195c32c82bd1515376e271853e857b192437c86df0dee1b844eb91110822150c29f863f0c86049427182bd069d2a2e37b8c9e9387462437c86f71386153c68849c38c921be436f86f70dc2270c64b8f730a8614fc0dc91930c7e190c510c4e3057a46424e1d1890df21c9c37d854b0ca6154c4e18ddb0a7a3dcc5108c8d151607740c8878f0291376e6ed8f738822464a6edc6f90e3e1bec5108c8d1bb62a2a4e1c6f9192a1b8429f85430372192436f918b09aa270c7b991938df21bdc88849c380b61be436f919101a6190c4e1519180b60d3a8c5c6f90e3e117422a87d10bb634028c4c6f90df6462466f86f70df6195c67351898df62c5282dc04120b515b634d84630b0e15b28c3c6410c8e104433751838d5245ee2f8868ea0031c048005175a34608ba8b8c1af1d2118ae1748701042a0bdc31588770fc945be2f886bd0d1d45b637d909c9c8339042c0516b83ee191a8b2c35d0725457612490eaa2b31af431f4f739ee618fa8abc031227d454e3568614a047138c811514f8d7a3d8a8a6c4731c5d45262de8738a273138c26d84ea9f0306d47c0503f8d7a19027d4c51917c13e5610a903e9c5738ac7ca82271f51072e2e281caa26f1ca40c64023806200a4011801f067a3ef289ac6fb0e553e0e07581971f0544c602180a6a25f012405349998b0a142c2f083c91bc6118c4cc4f239e460cd2896c6a9049a0ccc19786e701f234e434946198d561862895c7270315001626680048f07066407287829ffb3ff436551298572097a893c701042a40e23afd07906921d7a892cfaf1f3e08a47c74d4b8e86407c39c4d318de6164c4424d2d9a62352c0be8d2c9a6305ec0bb8d30a22344748888b30a23b4474595864b1659447632986571a194446688864f1a25443e32c8d10869f0d3c069510d8576257a882c0370125440e2f586a51eee482a87fc3a504ad43f626d857512e143ee0d9832b042d43d626d8970a1db0e943da42d3a3c20b4a873c767109a1572202c3a3098a101286dc03700cd3dfe2688f7e863f0bbc18f43d9809a00cc1ec90c29d0b01fc03e8e84a1b344cc3d643af806200bc1d74777904e1dda189c045041a081c3568612856b039418941f783ee0ad489f47a188421e82418c8310d6941563529054a1af11cc2bf50cf8b4a15ea7afc2bd044517d67af86cf0be93d7e7af8706a18f0134911820ea18b12f427850c3809a083a5b4c4db08f52d76374854093ef430c4fb854b13e927f65ae8b690a9a27f2861c5590aa62d5285cc59b02b644cc42f50a188f215e284fc04d1e7542662518502a12b1d1438543a98b660ea2820c6290c4241023b2c76509a614fa848c253048a031a846c1a9010a454a844c537074942160fd8220a10700e4076817701ba056c8068066a103069435b507d89962652839c4bf1329044e3c89121022541c626283a308050e16076819502b5096e21a848b070907fe12d825703fe1a32834c5c3033628c2833c0f31a7119d601c8674a0bb0e0c1bb872aa0b7) (q (ReplayFast.packedGroup 6 0xaf46db812b021a36cc07080670ec21d9c414884d011e0ef4296855d0b8236d408a853d08ad045637c86f70cd614f430d84071b55023e0028ad90286050468e812b007204346d980e100ce1d8441482bd011d043656c8005021a050c0a08d1d007204ac37c86590eca04541048d6e822b0a5c1b487270e3e098416d83931b3a0aec06f8d8700ce089c169410d8cb2001456c81430282347401c82bd1b6e001c095810d05320d341fd8db301c204540e743fb95b200140a18141057a36dc68e834d053206ac00386f90dbe1bdc3b280d107f6045406f8d9d056647dc72a8504822b05d40028ad90286050468e803902560af433a806700261d8c3b38821224221341e583cf022a157c205c69f0be90fee37c86f71b521134337434d8df21bdc4b9429995b200140a181411a3a00e415e8db7000e04ac37c86f70a5a25cc0e7cdb7039e36cc07080670ec220a4047cdb70df21bdc047866e839f36a43b2844d239d043600281ab000e079a047d1891b5612fc204861b0ccd001e49480070dc21f32003c6591ee5001600387750a5a2b6444c812b057a1be437b86fb000a082468d8d591b0235d401c80dd011e2e6c20b8443089a019c6bb8d7f0ec21dac2e384bf105221145e38bbf08123c0c3d0408f8e3e176c2268d32800b1dd42968ad91132052402d814f057a1c7c37b830d0cb200142ed85d709aa06e4815853d0e3e175c0dc805b0df21bec0478d331b8e36040268dcf07e5023e38f8727111a0e5a002cad91132052437b814f000e1dd409582bd0df62e6c0478005178a05d40a486590dee053c186852b0a5a016c393871f0e4a1b842a58bcb0246049429f810d1a5a3b3c2d8902b072e37bc148410d8dee2b740ba86f908b6043414c8d75235201241068d9f03de073a14cc6f715ba05d437c804b089a0a646ac91a9041a35740f782271ab50a660ba86df0dee1bb439281770b8e35546bf8efb1a7209ec3498bd0821b346468f85c7089a349a002c52d0dee0014533854b14d5001632c86f7061a1be439386fb032244ac4e4809d000a00e468f8d1b1b9e0fd2047c6f7000e1bec5cd8ad91132053c18683690eea14b40a4812b057a1c9c8c98039011e05d40868190811f001c56c889902921dd415e852d0dee1bec5cd8ab705322df45e386ff0df22efc1fc8659029e0c3402d81170e4e1c7c5108125081a10448158bc1072e08542ef83470c5a1d7404742998a7a359a086c6f90df6272404e853d08160fd414c40078eea14b456c88990292053c09582bd0df21c9c37b86fb02160434186865906d20fec0c8912b000e272404e80050a7a0a641d583f485331be46ba8dc51ac2347c13f820d0336367c0f7834d039f089c6c5400580b61be4393871f0dc214fc0e78d751ac2347c6e1827b04fe083406e8d95072e367c0f78429053227746c580051b91073e1b486f90e4e1bec39283f507da00c420b820d12720de46f7828c800f1be437d82091a3635646c08d7501ba37d40258d7f235a171c6bb81cf0f62001a1fdc3fb15b222643ba82bd0292049417486590dee053c186810d021614b402d811702561b8c2d385bf0a92152c54789c30c621fcc43d86cf0e02180c55d88751d321fbc76887df13722a0243dc6f714aa0da437c86df0e4e1c7c3708303060a0d1c1098215072e24e443d8aba8b4f0ba40858149022e053c4c986ff12c21f8c5278303068e169a4c9c6590dee0c3402d919b156125860a4812505d21bdc0a7830d06d21964086810b00b6045c09586f90dbe1c9c38f86e10a9e1bfc3f18303060a0d1c1098215072e169c49c8aad151221ee10484110c8e376c81543fb8eea2b6444c82bd0dee053c1868369021a042c0a4812b0df21c9c38f86fb07f60e5c2d38a3f10f6105c4b045a78e3e1c9c37b830d072e049432c805b0df21b7c2ed85d70b4e482c8fb82b3230e284a4b0c191127209fc10449399a36356481e8d7287f7052409186f7029e0c34085852d07f51b6636c82f6911b1c7c2eb85db09aa105c57d89dd052e24e415d8d6b1a52372c6c98dd91b4e0374002c22700090fee1a386f70df61b841fd835d147e21ec895815112c214fc55b8d67111a2f5a43dc9eb14f51dd656c88990292016c0a782bd0e4e1bdc37d86e11a7e21ec4c98cd1235e0c3432c8123024a14fc8db83471c0e25841ae8bf31ff22f543ba8a70a35f1bec5bd4cd1857a2b6444c814f029234fc43d899300b6045c37b86fb0dc20c3432c8cd1176a049429f86ff0e0e22743f891b70df61bdc5da86ff068e0c0c177835d1709334656c88990292053c15e8d3f10f6264c8d786e10a7e1bdc37d812502461964186805b0e4e46e41a38e0712c20d746688ff9186e1dd455151b98dc214fc8dbc7270e3e0e5c39b86f909c60acc815920b041235fc2e38d58a35f0af489dc6ff21cf1c1c44f8de78fce3c52509c6f90dee40ac10486671b01264e02d81170df21b7c393871f0dee1bec370899319b6334c5d681250a7e0c345fa82e90dfe1f8c18283030426284c1a38647072e138c81591a116a921ee69f82bd0df6379c8738cd88ebb1d7443d50e78df21bdc6b3913b21ce35aa89dcd670df21bdc2e18dd721cf111c3374de795b2226429e81489a7f2b6444c81490e3e175c2df86f90dee14f469f866f11322b6409582bd1ad634a46e5803901ba10a46afd0e700cd) (ReplayFast.packedGroup 6 0x3e3626890989f1704c4840438582ee0e126e0c7411b81183e352860e9d0b01ec7424173836205ca7bfc36320493dce07590349ed70cf47f8496f8d3225ba789c01d1e253da63918fb69eab0d7c7c843a18b7e0e82626c33918993cc62dc8f3090cb219435b49918d1a1a4c27089909e6725a44db89c482f3035c0bc4ad984c644121c0c4d115b10dd61ba838094d715d4869459d8b3a21743d5441d883a29aa35cc1a70d710aee15d84290842106c72d42bb857610d42168e648577417c21d8e5684470aec1114f1b818e1abc4ae4f078e861ce478d853f06be3f925e8c74317a13c0e3808f949dff0e242a14e9b8e920d0474d8d549b7717a46dd4efb8d5e3632767c5df20013a5626b82f888df1aac23783d7096d39fe26b85049cbf051c03b421781a616dc361857d0af2085c3728e910e7a3b2434a4e559caa034c2dc8d4a9cab16dc3618edc8b6b16d47704e3f8d7a13ac34a86a904dd38ae37886f31901080612a82009c433f0c18c8fd297a32f4439c4e1fa2160c0270ec6a712b9386e37f8df78dde46926f7c35d17a23a425e5c6a51795378e3a1833922c9376e2d98dd98a3236923bbc03f07961ddc04a46018dea225c38e88730fde18026eac6a110de1f9c300c6d90c01373e69486e521ad287650e8c85078a32a26e5c197038d372609d82b49b8b04ec3e74dc38272420a303c2eb0c0d18de31b8f5e9b8316b46dac6c70e6936ce32586fd22252f463a183950726408c39b4b99857628525cbcb9707922e62139c27317a102ce2ae8847109620a43d78403017a02cc0e34dad8996170c20191b50ab936ae51b87389b5320ac3b184030166019a6d3c4c70b86166a6d1c43520d2460409f4d9f82760ad489187ce9b3b03b433a4d958092063a6c9c8910da617fa6c5c33b049a0b4c0128efe964f06a40b7464d8d260a4c26e897482af055c3268655164d19363268d1091ab1a9c46a4d819ed6385c1138f689aff0cac2b940ef81de18026bbc6a9049a0cec1494d7586ba3ffa6b9c3c91bc535be369908a9ad70d0c0c546039262180a6b4d03320060c647aa49a193420cba6b3c93519d904166b38105020e29a26b3caa102062eca54ccd671532040c5d54d67820a041c5324d6189a2128c23f42cd8112136c1664d5d89fa12e26adccb10d3e33ca6acc131027a37da10fc21f0d1d35563a483411b59351e1a0833902d934fe35785009a6709ac3eb82f69a5f1ab430b4d2d8d5209343494d2988e6166266dc6a70d5e031a58bcb171f72336a693c33d226909c638a86f304e133fe3578cfe85f30afc17c4481894a120268fc341072d05660d98ff282af055c0ac8c9e9a3b012c79d4d1b8d4e13aa68cc4a5074d3346268844d15b130ee06882e297a301148e34bcb8bd6185a516c3ab14592f0676e8ec88c7b18f437546878d0e1baa5dfc5c10982273a5c8c2b3231d04fe06e813f00cd2bee1528f3295bb0ecc6f94ad9893e1402430c1b71c7d167e83e859f10c220ba215c61f085635a42044abb897a0e7c2334ab7857e37cc270802b01a52ac60238d2e955b01fc151877c951f11144b04a89893e3dfa541c57521e129ee19e8190864b0c941a187b4945b110c6f94a1f8e2629ea167c2cf143e3f442ad855514592a062a9855919a5264e19d899293fb152c5c8854b02162a0a4fbc9f713f929ee38a8717187529ae1ce8eca94ab45446a64a21897e171c21084f4942701341fa49eb890e27ac33b883d106e119a4f5c4872189273e070843b09ea479403344f1a36613c24e1c6f7061a36da4dcc3ad07e526ae009840284573ebc7c7822b1c41264e87581b3065d07660ec85d69303281c6d149738b16163c526422d81f205b2114ce2b045a08a4715822d1c3d259e296841b143508a61148e1a8833109420c8e5e92c3011c85d493987e600c48614921803e00c41f946d18d361b4232cc4410c25030e32c8921127219244b085e9018600a489f86dc92c319644838653139d24e64be86590cb6241a494c083010e45da47fc6a9117d2266357909c911b0224043898090f7163c78344378c9210ac21b422d845608b47c647cd86320db23bac6ab12ce0f7480847659c3a377c1318e1e8e4f26244a640c181860304046836682f305e40e3471f810e021433546ed810e021419d83328cd70ce419946599f96276a318c5f122b1169e018802f05e91436355861288b717a48b543e587ca26ac6dd440d8d3223fa1fdc293052a3a548fd43eb8e360d3632b85f482d70cec0b582491f7905ae019816b1f610b4e2f5802f049a0bcc69d806121d613740b5847a857b021c044806085331ab41f58e7e839f093419d80a5052504562d98734821b0f2448a408f83ee461a003c6e30e4e00a4043801b01063e2c286808c800b2b6415e86e1011e001c002814d1b6e112c2a14005800a073c0868007011e1be437b86e12362150a086c00515b2051c08a808f02560af437b8d291a8e369c01c80df05a5001e0028ad9057a04340a38d331a5200e415e8ad9000a023c37b8007021a04540958d470532375407082d380ce1d848a391911b820dec18642998dc215042a184df0a09073e37b838b061904560478007000a2b6415e86e1082e150c2a084df021a051c1a68d29087614146ea410d8df21bdc3378db6811f001456c82bd028636dc1a68ad9000a050c0a08d1d0072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249a46ccaf711a7234c02cc99700b239ac46c40198032265a4cdc7490682459a4cbc8cd13ae265c4de854b13354126354868ea08f1bec3bc504182a230b281fc4bf080540ee2b2847aa07315940ad502983160c8c0c4405f8e2a40a202dc34301421abc14a405980b2017c02d85450b520062733c0af00cd233e3a0873680b30c3402c40998d3e177c81d405980b2026473388cd119d35660cd81c6813345144eb80990a9616a44de405980b601646ac48a58bbe2292817c6bd0c8d409612a83349f8b1aa41268db106661b8c373872b0e5e34ea738c6eb065a43fa6f7c33906ba3eac6f7441fa03e2f4220cc4191ce2107c83a4ae78dfa1bfc5734b3f8dce1ba43218fc5167d399e02c805b02992e763468693057243fa20ccb9d0832399a3fac7f5207140661ee850c9f2b193c83b4d23a1be0c1248ac5ef03de185233cc3491f2a348c58543f7922a0fdc33c4c5582aa315273bc0851ced2fee80c8bfb192a196c5955019993e443c598500f9a163b4c66c500d8312031c3fb494d8fd20fcc1f786ab12993a3e03d80811d1d40162b884db17c10cde19b87f69f6f0b2c5ba4fa78a5a36b21e7c52d00820f3a290c5210a3e00ca189c045041a17a41894d5d8d5e35727d1cabd0d362a5a57ccc6d15f231ca7cdc4c309e93d4e8e782e29deb1d1428c87c90b4240fc2a04e958e823a5274ecd2d09ba34ea70fc0490419379e2c68f5298cb07b4150823e93470e14806813893431aa42fc824b0d1d250e19d824d22ed1c3e331870e866f268419b4929a04a2a5c2c78cb88653021c4d1422d83660ca411645b19f363a741318fa68b47250c8664359808e0fd210bd04f20823f7a05dc1511f46054463280bb035a0d7c0f340bb835a01641ac81e706fe0ddc05d821701a624a4060421780b2031423b82168177016405d851908ee16c42c04359835a01642d188fd01a502ee1ac80d301761ba480745a388ee168a66ac10513d2042c50246818dca1a042bf4c6580b2054466a8dcf1bce387c04482f90b6615ec3728c650d1d387e2be857f0dca1ccc34a4de7818a11dc2be857f13ba1b9434a4cd580b2021c7db84770afa15fc4ee86e511aa1a34632c7290d521d6465045a38b4615f25bbc73720461ce209cc03901ba04e40324b4f85ca4062576cae315da152c5704a7f8e860d7468f40ef8d420b2c07747f981421abc77a47f38d421a7c5a7476d89ba25c21b7c1510ed90c7e70483dd0cd90a9e1a482a683b32ddc19d87e9063e042c0ec8c34854f387c1b741d996ee31943f481d9054e0c7c08581c302aa1fe218fcc6506860cec18f8b7714f2294c55c8a7f224e379c3f942a7854e0d0c55487e9054e333c0858b7683b30a9c0ec834306760c7c6328b7719da1fa46208aaf02aa042c66a8bf520921ff458687f5224d319619f9099067e0d0c5bb810b150d2dde19f8b95067607641538b7717162f148028bbc98031bc412c431f863e31946008bd29fe306d40b84c01863e31947f8810b180131967f881d9205e042c3f48cd9067e3fc4632902f208e42740859082a13b042c84cc7e918c1420e0aa81c30fd21fe63fc8bfca08f076419d8c410e46445419d8c250a921fa461a502f86762e2c19f81d91fe231945ca8bc5200b05540e18b810ff30d243fc8c2c98cb0a9c19f8c6503b20cec1538ff1177a33b40e18c3d180a0bac8024ff1868629a41a1831f157e1c8c19f8343150e1c2c324865d06860cec53f8a7906920d0c55a8343081a1f7c55e87e522f2214c11a86bd23052ede1d5809708292dde1a18a6889d71af4275480f976e152c5d5431f901e0c7c5c04b0b8dfa194c383480f901e042c3f4831f17f92a9632f894c93fb339434d8ca8901f0d0c3f48aa103b2152c1a18aae8edb411c1b7431f8fd20c7c5bb47578bc64002339c3dd17950c7e0ec833f06860c7c3f489fd18c10c7e1a482ef0e2e1bfc38186ef03b20a9c1a182610fd22a947f887e70ff6221483c831f205e2a7c1b7876d1026203c08b813104721fd43c8830122d20a840f6823f0ce61d5c28485251616194c78a8b9b243e2ec2585c2a721060554585508386862932817c3491fe21fec18f87e702ee3c545344ff186920bbc37f87f31022227c817830106060dbc1b68d4d01c63fc2840c4dd08f535f62d487391afa06b46d5428b81060a2a82fc69b175130be617869f188d250e78e8942a07f175c0a181ab20793dd67fd8f748cb3111c32c5035a1662f842a14b7786860cec7f94a6d96ee29b40858bd49533013430891ac945716a451b41d9a06a1c8c2d481d906760cfc51b83fe94032a64515810b140140f60f185d6a06b0d0c19f87230b52175c0f181ad22913a5639c800b1d2a35f2819c5190a8140962c68595155d30b61a4831e854f0cec19f8723054d299e2c58a6692df0bac4b74c299852152c6164fff9a1615346734cd799a61a6466b4ff3986a29fc0858b8a9e37146478d4ff1853645843cb42a78b66380c39c81b31b550a8e15382a31f8524be49785789e3716cc70183910a81025e2dd809682f306540bc4e3f8be238fa6e1ce1d1e35368e0ca8dc2944300ec6d1442381ca288220cc42308313f9637d8fa49fa30cec896426d8d3a09b21e0c1af07812ce62618b389e2700b47894abb890e2aea7dcc749233d3ede02c88e89acf16fc6b34fb18be240fa7c8c0d521b5) (ReplayFast.packedGroup 6 0x323e7df853103ba14d42ed85d7009612ac2b99028991b06d42d98c8b871205bc1798f868ba73ee40ea85af0ba532262d28e909907384416588750f8e3e52194c6b32001006600c83289903006473b45218032148263ec0191bdd31ee00c8e9496ef00645bb49918032264262ac0191ee9314600c8e9a984f006472a4bd180322f42166c019059917ce00c85f2956f006455b4c2380324552610c0191a392fa600c909e972300645c842f980320be20b5c01902d52f9600c8da097c700647574be18032352a58cc01922050f6600c83d895bb00647de434f80320d3a549c0192055278600c901e93bb006484649a58032408a4cdc0191ed5266600c8ee292fb006479d435b80320d6a488c0191a4923a600c8fe6919b00647ce43e380320f8a45cc01911d1226e00c91fa8e9f00643a74853803236ba411c0191171200600c88228e0b00644ee46d1803227822e9c0192415034e00c80d28a2b006483f4033803200ca1ddc0190a290c5e00c907a80b3321402c83ba85ff00642d4831680b3174c39f86f700b224443688dc3134a325417f8b9f0e16192430046d18ad6174a341c5a50d05174e64f85d30ccb16a488d801912fa3a52313c06f1a75174e2a58c8e85ff1a7c63d41d580321d040ea41b79df638742e94059990a016478d8627036e3094332873f0dee226464a8c8f16861a842c58911116e2e7a0dbcc8500b216cc33291450cca06dc77686270a0e0fb41bd82ff191d160600c8e151722266a0dbc66500b216cc776873f022a14646d581b3036e16042a38add11051a1e35790e88cff006405089c911820e34846818e8ccb32143138ed3193d189e47e805888c300646e08d4a883f177c1748f2b1d610fde29b90fe84bf097c89482b70e6d09662f8901680b3321412c873f00b21924385405984b201641fb8c8b0b0a32545a18b9f0d42244430044058d4e13aa1fbc73f0dee22641ddcb9f02162a3212ccc85193e0964769801912fa466a12ccc8519162fec12c8c9e864b1abc050829284b3096464a85851222327434c8df7126a3b4a12ccc8b00b23254612825917f6327c3508b430d4e0c9464c84eb0d7a460c23682471da600644be8ecd0b5e034a192cb9f06371bf4175911284b32fec7158059192a30942c2850b0d4e244412c871d10020c6c1928c510d7a446c5494325922241e411a8e1b22de326a18dcbe509d61af422f88070b2e3b3451f42598b0a142c48885df04b20bbc759425997d2152c5f181fd8e8235f202cc05918f5055e00c841e80b3322c64a815700b232147e581fc80b3016464e41fd8792118c4cc8fad07ed055e63d8c8500b237f47158911184a32546458c9d193e1784231850b0792164412c86d11c8e1c146b2405980b2055c46686f7229e17c42b981b519c21baa02cc1fd0dc2055c39f831b064a453c35e84eb0d0e0c6402c86a921121ed2192c8cd02af055c33781ff8c623ec48598e3e82af31ec0ab8f5703fe31f46438c830dfa161c192431b97c2401444d41ff8b22055c7ab8e2b192a0f24488918b193107f60fe90b303fe3eec23d83bb080a0c6c63d44058dee1af4323910d09350c6e6428c8b1c56142c6128405192907fe63d81fd216607fc337863083ff07f464581571eae24442c3885303fe19940ab8f5707da38ac488850b184a327c64c8c95143a1bf42ef8f5920160c6c8ce41ff8b0e055c7ab89110d16214c33281571eae0fb471589110a16327c64c8c95143a177c37e8dc7233a0b9c37541fd83fa07fc18c88cc880b32642ef8911110619245f38d7305de1c0488f41ff83fa31ec18c83ed03fe322a18cc5f10d7a1a520ffc5871eae38ac48881570cca325442986711222142c1e4900b03fe3d6483284610cfe0c6418d90530e661a5483785dd0bee0a948ce8f1d20c2189c41884048cff309c2a585a918450c5e74a911a83fb07f418b86f70e7e126c1d286c50cfe393412b431798f607f464583170d0f1af47c484ea862f161c7ab83ed1c5624440ab86650d0e0c5c429cc8719061bf46fb43178a160f248298f591222309464f8c99062e1bf42ef919c8d0f320464b854b07fe3232192c9111bed07f611a81fd18f6322c7ab8595184a31545cf41fd856e07f439286a921fd07fe83690650ace3d620fec2b707da0c9412b81ff03fa1ccc35e86870dee2c62192c24b10a61bdc39f872b064a2a32429c3ed10a61b7c34687330d7a2c660ab86651ba2355c6eb8dc70ace322458c8c7c90a70d1c11a8e4d0e822c4463d8e2b12222e7c7ab88ad22f2214c6108c230a96309a7abc69f192939360ec872a9c5f0cec7e248c9849a3d5c69640ab815623240248bca85bb3ddc16e4da59b4a0cac86b4da58d4e11cc3998690937b36948a686e5137924464888713193926f62398d2921f615f2488c9bd122214642d98e031c0e15e41d984d9082a1af446c8ec90e79354e00c8521214200ca341ce2f1c9a1a0c6a9406f803201ba47ec0190b4a23f474a8e3a9cd71af48284e3b8b4a3b3257bc3630d8a1cda4ebc5a912f1244638a8911191526f638a8c8a922316cc48849978d4e2462488ce91122125e635e8734924f16cc77649118e2e3092482c6a90e5523662f886bd1c761a3a469cff7032123363348882900f1c5484b40598be21aa480a869480332414488897911b2234c02c8997119a00645ab8807020e)) (q (ReplayFast.packedGroup 6 0x99a3b4c65f0ed1232619d88c89b8300bc789450d8bda14326dfc07d1d1d224e38988928c9b19343474d938de2364a6d3c051228527ae25e89ea86e3163c1b8442b899a10aa12dc0cd1efd00fe01f825a9b3b068485c4d6f8e3235ba6c7c19b1b4d35ee09e8d9c8b3f132c2cf4cfda00e14c20e7c6a9039d334e37a8f2a8f4312fc3d041cb8336072a33ac13d0ce922de38b88b6995f1a94706416b8dda05aa58cc2bd16312b767d58adc974b16245d2422d8dd208b48674c0d882214446064ca78d8e055a652c09f009d0896381822497e7303c2c58bfc94e7337c6988ab494e329c42c9858514e529c65f9858914e1315633d8cd297b3002c70d496d965e16ec4f0492986ba35f231ec7170e262f62005c00b16d6002c652896d1b7e2c1a005c00b194a18f2005c92912da32bc1ed85e900163294061864919fa3a2462480c71ff61ab462a9153194e3c4a494c96d195e0f6c6df8ca5125133f6652896d1b7e32bc1ed8b510dde1c743f78ca512da36fc665cf150cf932be4b68dbf194a3aea580c585160132966528bbb001532963f48c091555304e13f80a69813030c17f4aa797fa154c5074a0b96b6269c61a44558b520ffc1bd85d486272a9c2ca8cae80171154189800a87fb1d241fe4a099416152c2ac8a0888ab18f422a8dbf12d9115633e84551d7524a64fe854b1a0e1a6c65c4455955624a431e86f9062625b4324849908aa3a24609492992da24a431f463d8fd218f2494c81d12512df655c864b15690c4e3f4896d01860c4c18b863e89f72df42a58b7a862725b40618313062f13ec6048c0a86270c5c33e831318250c5e38983169827304c18b4aaf8a962aba609c6ef18261c743f78c8b9e2a2c1a609cedf17eb152c7bc4beb97d6298c2c88a6097d7164c2ca8ba2952f2a5c5f54b07981e152c5fe465994a2165458343b7876e0e5a189c96d0cb213ec18980c31c752dae60a874d8cae2baa32cc96d0c92196424c8dbf1d751966189896d0e0618f48888743103a3474281463d9bae195c75843138fd225b418984fd0c7a0f6c75d463d97ea18f431fc63f1542163c66c463f8b16164c557463d92da3a646eb8b6b0d320c5e672854b1a0d0c4e4b68649062613ec6098ffb0d5a302c37c85e90cb218fc527874d062e18f2609c96d0e06030c604911086271c0c18686491d5e0b8c6098ffb227e25b43248eb10ca644944c0844f06263ada609ca910e0625b48888dfd1d322daa605c3ff1af6446a604c41107fe16a488d83cd0a892fe6604854b17ed2dae3778e8917f22dac33ec67d17892fe6645854b181d2fd675b864b1bad12662088ffb0bd212643b44beb995216545504b3f8dfe1bf46094a4f8dc62cfa092c411149e1ba40928f810a892bce38b871315e51ae635c8bea96ff1bfc5bf4a0b9416154c5fa4beb994a2a725d8cf2717612a06605854b17f128ee5408a3a96432c8467e4b059b1e2eb42c88ba6952b2a545f6859117e92a562c6858b17d529d61a081d310c20e5a527c411244117ce527858f0b2a2fb222ac0c30c92104428c8b3f08aa17cc90f4a4b9bce2c142c78a4a8d73164c2c88a94899f133c35c4a6f86723702527ca6f0b1a29d2526ca4d0b263b8a4b9ca4f12e62c322f9c1230be5322e6658bf6845b1694116496d8fd23d62116c22d1c01156e0da8c8a886f156c2aa8a3c885f10dc4b68e57085e3992553caa70b0e2a52657c589195d3d667ac8c851eb2196c58a4f5b8df21aac3bc4f5981860bfc7694c498e2e1c4c6244e3b93c20ffa54bc5930b222a5a527c5930b16293a5afc1df018d24be37285a5125e38ea5a9c34303810e861d08b530b0a2d7a286c3d70a193d5e82a80610d8611ea7a2d05f179d3cee024819094cf299c531858f17593bee7da8ada97731d2484d4aab95562ee466c446397522f3c2318bbc9603164465845d989f21762526cb010b2a2932771c59114953aee75d8eb09d9b1ab462a4ebb8ca63ade681854b19c5329e0178021222e1ab46534eb19d622c52759cb250b162c52758c54b16493abe06885028ca3194457f86531931194632d8651165908962aa900e843f089410f4ca7818619241f18be50c25093e127854b194d3a6e3738f5b0c29168e2f685a2947728ec2a58a2e994b16546524e95803a029a622c717188933f667e8b1e9cef0d047a245478a22151a67ec65319f9395628c85b49c9b1bec28986ea9c3f0b0c146c28d1c3e0a42533c59314cd31ee0dd80d28b571d042d580d28a2b1d0463d41d58e8207542eb85af0a29391e3a081d50b561452715c4e301a51b2636486c701a531163898c449bdf4474318c4110c61375e66f854b1a01374619d8f96937333fc460804d1371371e28d85f29b830d6c56e412d825a3e0a0c6c343014206326dac74903be347a628c1df11da31447dc4daf8d7e1b04069425d874a09726d0c6fb21351e963d2856e9afb3ff439b4c7b98f61cd26b2c6bd0e79078e06781e29aaf05845494b778b76034a28bce370a62145c469437f8e860dfc5bb4d559aaa12242438eb69aab40dc2488eba9a9703044f04d2586821bec3a1872b095e14ca256c8ed095a38542d689e10622355268ec5bb1b69234e469818e9a133d1c8a487f6993716b42d7835f01a5325e63d8f62880b11cc2024c9586860284684432586860c920accdab02b21ce202cc7e900b1) (q (ReplayFast.packedGroup 6 0x2a025e1cc410b1630d25d5c6a70ef122264448ced0b0a33625a0cb410d4231b25d2c23502a2373a5c9c5f11a9e09bc3204a9f953e2dd25c7c6a116cd2d8e77b84b68b43168429f4b5982d2147c23c857e96ab386c5fc4b499a221a7c6634b479516339a514ca290d3e29025a2c6f11df12c363618b58960b1c5438b8c38960332e42a58ca88b3311c42cc4aaf9ffe291a1dac47707691fce3f98b6d0d4632fa54fc6a11a212a6e784903105f63f6a522c3ed14892a462ed85d709aa1402539c5eb0d4a2642532c5f11d52371c019498590fe2614487411381d6044c35b4a618be23f921f9c02f07e5297e0a5898c876f27841db462583ee18dc82a4425884a38c2310ca5f0c4218948214a5f9fae187c7f04a5994b238e421a8fe894b310ec2168e32884b3f5c2128fda84af0ae412b4a578d1e1a44044806e948b106402c4a11843a45041cb49398c2224e2217c42f1c72108471a442f885210ec7f74419885e1062505ce3d1cc219dc72c4a03886a10a47d941e58d5e07924fac4ed198d27c6041808909651f0615986ca84671f0411942259da6089464249df96022f0a4d3c9f10b2a2e924cfc99f0b2a161c52c499f94ae16245a345938b2629942c28a628b27164c2c48baa92c7059c01948f393be1a72099c8f30266254417f48fb869a2bb2479c7e902662c1a44ecbd50a962f5a099c13314062f3a3dec7070d3b227c450886f1b250e86043808311e5093e38b8e1a826b1c5c6fb41338f7a04d4127890102660e8400585290dfe1c1c44f8713113a34c4085869c913b23ec17f4529933e0bfa1d0c133049e04d43de83a102661ef4127813512021bfc389800b17ea22721d0c9010dfe002c3898edf113904ce4fa824f026a24043de8133018e0e8209ac7bd026a14a244ec63f1bed14a61f386ff00161c1c44f87131c361fa47068a730b262ecc8d08b5a87431bfc0058707113e1fec505854b1882269c5b34135826a04cc3de87e917761c4c1f3800b1c361bfc383889f0ff6031c29480c70dfe002c383889f0ff6297c1d0889d1c05231633e810b155d1ef612787bd120207640058f5b0dfe1c1c44f87e719951ef600586ff0e0e227c3f38f150f7a2f221d0c3a10b06269c61848c38f1e38c2294c54b0a5230fc4d38b628a531bfc00585288f7b1c1c44f886f12c504ce00581330f7a3b8c38986ff0fd21c1c44f87e7118a2e3a3dec13517761fa43de4133849e04cc46181d91eb5230e127813312021ef60058a110a9631a2099c00b02661bfc3f488c30a523182099c24f00161fa43de80a10dfe3184636854f026601641de8d5c8f7b1fa437f800b142214a43de4a118dfe1c1c44f87e7171d1ef62a58c66849f1ef4389800b16e2093c70d87e9152d093e12789f5977604d23dec7bd0d5a1be40ec8779049d22162a78b9e8f7b002c3898dfd0fd21ef44428e1a8f7b04d412781d90f7a0bfa44ed04118692216005913b17d50436438810c849f1c4c0058885113a1fa41278a911c35227644286ff0016031c3f48a110e0e227c3fd8a4514be27d444e8b4894bf2d544d38c32948b1bfc383889f0ff6152c52f8b45113b269c61448858fd21c4c37f800b0e0e2274522888514c2153c4fa8c79174e126465a85251cad298637f800b0e0e22843778ca30d36017c50b8cc8910b002c3f486ff0e0e227c38986ef0a96285c58889fd1109297e389869b1d1d29163898a5f1966291252fc7130a963d34522ce1b22762c12508c7e90dfe002c38987071422227c2a58de114890ca62f1832893eb1c4c4fa4a458dde22142a5859118b1285e1d48f011c0d28463898c5b18ae1a6c2c68df68a531c4c34c8529026519ee62a867b0b0a33a24fac69b0b22386a34ec69d166d27c6530858714c914a62948df693d329a42c48bbc93bf0ef4713493b845a1baa462cd311e2a297a461cb93150a042c62e46198d5624ec30c4135826a29142a98135037f1fa46724135826a1fa455341358e26002c37f8a9f0fd204d40df8707113e230c34e89e89187277c4fa810b13e114ae37f87131bed06fe09a87e9153e1c4c0058a17037e28cc461869d0a56386a461c8c305fd06fe37f800b0e0e227c3fd870313ee031c4d38a10826b002c54f87e9026a3dd446286ff0e0e229c40c85530ab22d5454d81bf23762c3209ac00b1eea2a7c3f485530ab204d461981fd19af0cf47bf4c33818e30ca54fc00b153e44ec5024a9f953e335c3f488c5918a0bfa66bc5590aa62a7c3f48a9b02062eb254fca9f19ad280e005913a93ff27fc2a58a0299af1bfc0058707113e1f9c78a8a04953f2a7c37c86ad06861bfc0058707113e1f9c3f487790ab2154c78a8bac953f1fa47c08cd6826b1bfc383889d0fe20bbc1a48303026a2a7a7c0c3431eff1d2c17f4cd78ab2154c37f800b1476335c2f0908a942f285c7bac55321313dae0ec81c09eb30d0c37c87789e5726fc4fc88f89e4f18444604e7380b639cc19244998cbe1262789c6f906861ab43bc49e9946634c44f445fb8bf61baa66acf511c35041666a810514653b8e34e8b409d6f0bfc0628c0a971f3c545c74b778b7a2dda747c58d1c353996072812c9caf178c6694e0d956a29746ea8a68807f035401f45a38bd2168a6a5c35d1a95379e0738f9a8cf31bf433c4ad981aa2b626b7c6cd1add1e8607287a0839703940e542678cbe) (ReplayFast.packedGroup 6 0xd1c59f8c47182a34343f18f0286b737a46bb8083013a19ac1ad8e9d0dce01bc0b28db093fb073c29a49e38b2a294a4d8c6fb199924c6591854b162519ae12688c90cd6374426e8d5691ef35bc6148df691cb10445278a6090cb31dc5b64753926201a231ec3c9175114ae1f58bea87270d0468f875307250ed62d38940809f0274027434b9402278a18bcdeb1c490c1e30b84510c2907560ef8341031505263a18da081571fa4055830702660d040a48743038105260ea8149152a02ac18381331e9a1be43818b71018e1d0c31e8e0d0bd228fc5048e99154a10446778d0903b623920eac0ab060e04cc47681df062e0d1447b81d4860f052458386f91e9a02ac0a486a5052a2ff45f7893517b6164438b8df719f224ea0a4c149060e221409943078e0602ac0a48025060e17ac3568bcb06860d2c78482bd1c121be472089fd0cd90c1e5e58e091c0e0ed42d98e0317820c1a1a5c885029302ac1a5852b02923d3437f8b71018e2bcc6fb8b250b1a2c22323c5190b663c1c08a434b82921bfc7a6834b1796382438186250c8e2194336434b8dde34c41a5452b8a563d6c47e81491e9a2dc437f86ef06971c1c4508b1d00be2c2214ac33d0ef105263f481490266221414a414993620a5435680ab06861c0c70482bd179617ac7848f1302920c34555822507c61144091814c82931ab41a185eb17963c2415e8e09069605224fec3e3088633ba0a4caab044a076c1f18123029126c614a86ad0df226c4874813293630a542958e0917960894432c4431c0d14ae78980aa852b21944d882950a562f624d8c0ab052a252c0994865852a285a295c0ab052a04cc37c8703018e077c5dc8a7f23e614aa14ac7031c122f2c312829510c923161e98be290cb0c34172886512c226c2295c8ed03be3d2418888f70b550d160ef874915210c5e37c8bb8852b02ac35286f906821d0c39541e1966e1a8c5d440ab8fd20a54055831717fa152c607895117fa153c55381e117cd0c5e3f48a9701563d3418b8ce513fa14aa18bc0ab062e3e8c0858f44862f1fa418b8345062e02ac14a88c5125a154c0f08a04862f1fa40558a970216323455e41e183c20c5c6bc48c58fd22312646cf4d0a5502ae0558b1b8fd22e045fe810b14f102ae37f87e91e9a1c1c44f87e719963d3437f8707113e1f9c78a87e9152e3d3437f8e091636197c31286a5052a1be45e68adb042a245c5d48a6901562cdc35180911a6e37da5c2c78117092c6e58d87e917ce153c5fe4b1b96363d3489d4b1b8fd20d12442c6ad0df243a22f9c707113e1f9c78a82f70be61b546fb464d9c4e2c6a2bfc35d1d2232345974345910a2eca0aac15517790a563818133068a35945e58e090d4a0f740ec83d70bd63a0415e86f90afe1934123866d09d6129417182949b770cec126864c8aff11cc694824b00661484884857e9acb04cc5e58345039e3c6c0998bcb1c12359422183450bd60af437c8c6704960f8c677c51d19dd35960998bcb068a073c78d813317960d146b281cf839e012c6bb4d659c121c0c33686a50bd638e21a2c133068a38243128dbb0c8f1be477185190b66191c6b283271cad36ee0998f0f068a36ec704865f0d7a446c1124f0f868a04cc7048625186317ac787902e868b30c47aa813317961a9415e86f91eea0f741eb83e9119a0d143bc82249eeb30c47bf4f5582662f2c7aa8f8307ba3dd27c1cf551eff3dfc7bacf7504493dfe0998e091e9a1c0c186862510ca29346988ae71ae237da7bac1331eb70af417f4f55826617ac37c8fa4986304cc7048bcb0e0630c2787c6352166243a3cbcf0f0f2d3d363248e09001521967048bcb08a20b944d84459834a219220cc41908b20162784c24b0c993be65b3858b16b53ade75b8b309def23a425c4857953e2e3c5fa885691b317c435e91868633236480283189dc71af482a4c65857a30aa3dbc7b718c93b4e3bd8ed10a813ade7db8c728c8f17c435e8fb121ba191a747c6491f6244723f0c36304a61f8272cc46d01a518661eb8618978323646b286bd1781395e46c90ed1ac930ae36286c301a50abe1578d1e9827012460948af985622ba5eccb7116222f645834e418be21aa471cc6bd04de13ac85986469b27364c59543a5874a097a71ac74306be1cea6f0cddb1bc138365408df6989317c435e8e3f230d2f666248bd89bc314642d981150e720afc365809709ba3902137c6bd03ee460c13743218642232c11a845f00c124ee59e86a317dd24be289892f12751cb623990d70afa1b9439688d49b9f1a7c654431f863e2f2a04cc3c90131371e34f8bee9b271a7c5844d5d8d4a088431289149a632b443518b0898630f843364c2b8b0616345814b058e0e37dc44f87150da61c5c582886f186235cc6154ce98c92183c0054c5598aa2dd262ecf5504d1233e3a086bd230625e4467824718b92e3e5c78d00999314643754cb99a2a1a646884cb39d6e0d461a882fe900f142c4034ca38de23fb2642c6930d1a1b141344c679eae0eb403045fb8a3a17ea62ec5af06cd084684782110e6d316e1e48c0098b32da439a4c578d1e1a442fb847a98ab1a8c663447588ea30fe361868c9873340434f8cb8986743343494c298d9e2d125fcc6a116dd09be2f886bd04de23643478b991f112fd65c786a10a962d6a5d2cc2d174a41e2540c6fd0dfe)))) (q (q (ReplayFast.packedGroup 6 0x229c3f388191e2a19fc23a8de90586481c2e9836c88eb195c23a88f68cff02ac37784bb142d19ae5bc8dc7069919363218581004e2f7437f865721ce2e32321c5810d3e0d34321852b8a563d4450089a68c871a7c2c0865711ed167673588ce8b032c2401381330156160432589e30c86294c5758b2d0b3a1af4747886503ee460a323c70315f1190e0558ea28b03102c2c085951491160634f8581077a0f245698ad51c361c547138ad68ba70d1c6e8459d84c23d740548d348b331f8c09945818dde1ef436786cd1351133e34f8b00897724bc5e444758d421a7c599441f8c9e3b3a1fdc6f71ef908062fc8200871f0af45394379868619fa1adc5f708e90d3e37d915e850b17dc2cc42778b121e920eac2ab099d072e1cf89ea82bf1bd420f410d86ae354a080cda51379009e0558135021a0754013835d04ee0d3c0af81010d7a1b1c1fd41018e8602ac09a810d06820754013835d069e057c381827702020a141bc873306c21e8c61585810ba504061bc873306be0d841a0817506d21594080835707f62e4465384bb0cce41347bd904b033617142ce81ca869f009c13b81d5015604d4086834112920d3c36389e0869f02ac09a810d068207543818949004e09dc399835d06c2199c7af864317c230ac26b8dfd143e38541ad802704ee1ccc0558135021a0d040ea870312920d745f084d706c21384333834f071e1174522438f871e1512321c35f02021b2c18cc4dd075109de0558135021a0754013835d0632057c3a1864306c21cd4323827707f70d741b0834113c20214041913707f5191e35488ff22722a4a321c0ab026a009c18c83790e06199c7d74285a2da0a140c845d39bfa04d438186671b722c44706435ba24a19aa1a7c37b19fa35aa18cc027015604d408681d5068225244f082778b763b72114c7431619040635489d5184d009e0ea80ab026a04341a087430e060e4c16d8229165e0c641ad86430ba61ce4363810122da09dc1428e7706222f44042802712b235a4606866e82033dc4281874322922ddc1a7801b0056020c0848101131625441fa8d551535190e38180ab026a04340ea87430bff0e4c16d871f16ee1ce22e9c703015604d408681d50e860e4c16d82291ffa2cba1adc3410e863ff439c86c70b721d2c06943198e860e4c127c2db11da174a114c1d5015604d4086874306b62cbc35e87a3229230aa0eac0ab026a043411485ff049e190c1ae81d50631190e3a1870307261aec8f38b9116ca031c18c45ff845202ac09a810d0e861c0c12786b121361b8436f85ff06be1ccc2bc8f0109ba11f436580312282190c323866e8bff1d0c690424f815604d408682290d86352c38186c50e860b7c1c94229815604d4086824f04522cbc1ae911b06331ac40a48b110fe604d418c86ff113a22dc33e431996221fcc5824229849e02ac09a810d0e062cbc1af835d06323b7411483110c9a02ac3f987030cce17fc6dc866b915e2b9c6fb42298e0602ac09a810d049e2cbc76e831906ba0d7c3f987e9162219341148ae7160919362f88c49230e455c5b4422983b60d0433382230bfe0de41149131032117fe111866705be449218cc35d03ab313c05381d5003a3d1a127c743022904d63a187030016444474786bd0be207dc39b83190d1e1c94886410d849e1c0c05586ef021a04d45258d930cd6193434e88911c3637dc43886cf15da3f342ff469d8e2e2bd2326ca4b0e860d742f9864d15c62ba42a58c011f9a2b82326cd9314961bfc383889f0d72386c34e87150e260ef432646b994961bbc5d089308cd7292c0558b1f15ca152c70d8b0f0e2e1c4c57889fd165104d608681350cd635bc1f586b91b8e180235cd13b0cd72e0408681350cd61ae45c4892f19a919ae35c824f021a04d419f87430e0602ac4c7866b1342450447988d916fd23ce35488f2931f1aa4479898f16fd23ce4978f510dde1c1c44f88f3226a2e12479c54b1ea22e9c1e4869c8d7302ac3a1824f06ba17cc6fe810d026a0d34055824f021a1d0c1ae85f3179e1c4c7a88dfd1c362e0232cc6ff09f504d605587e91bad043612780ab0d72364c09a8b730cb22bcc3f486ef149a386c4488c1915be043457046599b262dcc19f87430d5226c4526865913ae2b9a32cc703160a23cc2d289790ccd04d66c9865915ca2dcc37f813515e11ae605586b916e6267c49a8707113e1f9c3ef8c2f0699267e35c8b73133e2e245e787e91411285e3c08b82941314ac50486ff16f2316c5bd4a09925e37da4cfd11b16e619ac1ff492f8d3e2ea2479cdf71a2e1caa35cd11b01562f245b987e907fe1ae43358dfd188a386c53b810b17ed19ae35e86c30f4627822f9cfd10e710c4e8d08ad0849f0c4c055824f0fe619ac1a68a4b23422b2c56186ff0a961c1c2f988f3158d19ae7a888f6849f0c4c0558b730fe628243358a170df624bc8d0899f049d285e52691a1049f2b141278ac2941302ac3f9831311eb1fa45f588f68cd702ac3f9834d062517ce8d08df70e2a2b22189c0ab062617cc37f8c148be72f243f985f2862702ac5e4866b0e0623d41898b4b116e311a189c6b90626280637d892e91eb0ce41ae8c89189a23d48f3816f005a00740178f9315b923d61ae83390e86378c47a83968cd702ac5e4866b14a2042c3f48b0e8cd702ac5b9866b0fc71af488d466b87fe) (ReplayFast.packedGroup 6 0x6b40d78eec8d7704f4098813b1bd91ae624d8b991ec50fce00e83f28d63250423d469d8562126a33fc2231ebe126a1f2c3e5015519ae271921c8cab3f5c2658fdc87772cac1658b6c849309247cc429987760a6429945ef805e02842378c9487771ab42f782030c2d0a6637282990775190e3c784b28c0b1bdc39f88988bff1a945dc421f89b226420f7c1ef043d17ee37986f5175d17d6685858b19cd17763ed8bc48b7731a42c58c608b5f0b2c59b45ad96c6141a2d5c6a115a10e6639087290731156643e85328a8f0f1c5d14517978e162c5da44e798c6162c63544cf8d422d12256cd0b13ea327a238cdaf1a9d11ae7e38bce8517021c14543d58ff60f521afc7e906bd118604f8e8286bf03041af835102650f7e0ee8d7886bf17f41ef865500b2195c1af443788e200ca1efc7e9018204cc1ef8707113e1f9c645867c87bf1a9c38186ff0cd62a0209ac6a7067a04d465e8516826b05a4396410d99ba0432060c0c107be17f409a43df87be11840aa43df8182195c32a85fd00b20d7e40e8eb0869f16dc23542df8d4e11b426b84b082933bc43fb40c1899e030437d868702910b3e3538259088e2e4a0a4c0c10df6133c0aa87030e8605240db82cf191e12b462742cf82aa030437d84cf0e8606dc0468703059e0b7c1bf839285bf055416781db03a6030437d84cf0e8606dc0468341069e17f41af89e116ee025c16f8546859f055406086fb099e1d0c0db834107be0e5c38191e706821d0c1ca8149059e0c421efc15501821bec2678743036e05242fe8361059e207421b8058859f0d0473b818b095e401c29940c182aa133c38185fd09ce0304357868713aa1b8c27d83df059e272227dc74306820d7459a895b1d2238ac39b43df8e861abc4ea825f06fe272212fc8d704be016a060c1550182076c27384fa85bf04a407a83de81831d0c0aa84cf0682156439587030b560e6418882df06ba03041b0835f0b5a352c2dd880d012e05cc6e645ad86821d0c1cc88011ff22ddc04b8dcc8ab305541a08191099e1a9c392815506821d0c16f835d06c217f42538d4b0ab2062a207c66f0cce103c22b45ab86a60b7a2acc3a91a3a342467085fa87bf34742fd42df8e8605541a0839705be0acc59742cf8682076c3a581d3059e0f7c16d8a9311d211b467f43df8d5e028446b805b0496091c10683df1ded145e239889489f71c0c4fb91a113fe154c2ac8bac89f31a9c6a7868d21223962273c155099e11861278155076f11842d483b688c323b427385ad0b5e352c6158b2e876f23b40ef87490682385423084f9076d139e4768e1509f22f82267c15506821c0c2fe802704261d0c27d84cf0df60a1c28b44cf8bfa084c01385810e86139c2d584ce89f71d0c1ae85fe899f133c38185fd09f62e6c79686ff1762422c74c8d1d0bba178423d8bcf1a5a3122273c1550bfa084c127c24f09cd16ae26785f48b0300c474f44e791da3ee464d8db487fb30ac6e843d58c0a41121b8c64313350cc67a5812905e60cc212fc1f104bd084e104802682ab0dc42fe83fd02aa04cc38182131cd64442109c4e704260f541fe813306e2160432486a70b5619668b781f71f6116ae32585fd16fa2dbc67a87150b123d72273c3710e0617f4760415582aa0dc432a85fd00b20f541fe81330d4e193438185fd16fa042c40e8b4684271d341b8415586e219241fe813307aa29a45c086ff180e2e545c581551f621ff410987f486e30dc489d8b1a86e32c6c37f83fd0e0e229c44f83d502661bc432c8a691bb60dc44f484e717790dc640c86a70bfa1a845ca8b37067609342d58371178916ae3508b37067624b43538741208e2eac2f98bb30dbe0d8c2a98e9d0b56281232cc3fd163604cc1ea8a690dfe1c1c44f87fb02ab2e545c58ba502aa30b21b8c1c306e20dcc1788e1e8c87095456e43fd87fa17f4324800b0caa37bc02c45819bb6002a2bfc3390afe31321fec7e90b020ff432185e10d321c4c32c86ff1d4a25cc70d46438b021c4c34c83fd0c85196634c870311f5190e53386468ba716942308de08b03174c2c086fb0d0e0f522c0c5d30c86160489d8c188b031d0c32c85808cd7193451f458187fa160437f8b068b031c1c44f8ff30fce1f7a1fec3d50bfa24d43838105113e0ff42c080588c87190c5e7465986ba17ca321c6430cf919362f886bd22de10448b546478cb237da321c35107a9174e3f485d30c862fd42fa4643966e174c5338bcf07aa1a8432184fb0dfe37dc38a880f06720d747d587431e623a444cb85b70dc6256c069464394ce1bc427d86ff0e0e37dc44f8717170a152c5c345d396e6166604682fe8b2b1a8459b410188e634b446486e5020116063f3840b0a9e3cd2205c54f17650f562fe840b0cae0f54584440b881614ae89d8dc70be9102e5d483d5881614ac1ea85810d3e17d432a83690266016432486308b031a7c2fa8f2d0dde2c8460b854b1e2a2a2c880805f1c6e33d21eac40b0a560f541b4859887ab1a7c2fa8f2d0dde2ae460b85951e2a042c3f587ef151621cc38e85350da60f52295cea30d3e23d2205c40b0c8e04d4205c40b0b2a1a7c47b440b881604d4543440b881629a2100c2f104010db63f480ab06da2ad45e484758216337a048c09111a10db62c0836d07d614aa1b6c64d0c86160432b8027026619ac37f8707113e)) (q (ReplayFast.packedGroup 6 0x8f21acc77122c641f47ea83ad214a2a2424f8e3720aa284c7c740d980f61344044877f01aa03647188fc91722226c2cf8fd5075a4294544849f1c6e41541ac477f8996015c3be877f22c6159483e90a51fa91f2e03d84cb00ae17740cd80d702fa3e140e382970f5e308c8a881b10d6e3ba23e0c5bf02f61e8e07684cb0bba36742b290a51faa1e6e83e8f670f9d1e06242848907de012c75046cf8bba06e40d781b51dd23dbc79781771b9510c621891e50d9d00ee01d813e8dc72584718406d894a3f6425e85dd082e11142218e311fbe03842c5883f107645fc435806d052e1b8c5034777a15638c22c5c485094a162c277400d81aa17747c8800d0ece3f743d88d588eeb3f0c56c8fc88ee71104154475f9fb610ec718472da16614fa078cf9101aa03c2386c4cd1329143614b80d2880738c42ee806b1f22260411591a91d4102561718fc8806f20a48a38403002645f2006c0e50bba00dc7c887630ece45cc3d88095001a05e4242850c8dc7469c11546e1886a005a365c83514451a1e2188487073e231c3b1467ba36a157a31fc88b1dd118a621483bf874613141df8f9083cb10040f2914a8beb0acc26e8d9683d307a45558711155d17be5558aae89e3036c27880948bdb3d2c79745dd8bba04f471845dda48201147c744fb89f6207a2ddc4c309823f844d28fdc8b6b12443bb45ad89120eb47ec458b897a3f62290c53d1dd1143679790fd1fb113ee414907289cf17047ee43eb82fa1f2c6a6420b84163f0a136c435087e10a47ea8fdf145a3f5a12fc915244d08ee39f8f63142a1cda065cbf304be13ec065823b07d61d7c1658eb28197032c2738bce819713ec27380cb04be09b42dd44fb8c7e097c13084e7018e2f0a273cb511bb62222241c6f70e7e370a136c4e704da3aca1f5c5bb01972d4475984fb0196120c1f585dc89f708bc31f40cb819617721a7c88f1c21032e06585f50c7e1be41a0874705b22d42065c4830c7e0d040658e6f0be9032e5a8825f1112098431f85210d4e2f0c273825f047618fc44482610a420d3c74587eb02a2220406589e4869f1f7c78a834e89cf33942c58d06869f2f542c58bd684bf2d4477c863f09ce0d3c12f86af13921a1c4ea81d30dbe30ac46a434f89ce2d4477c870d0a1a2c5c060867a84bf2d4477c86af09ce18fc343874313aa1b84371834f0b6a13ec549825e89cf139c5a8451782d238ba273c50d1df216b41af863f09ce1cb428b8b171a7a18fa2d6c63f0056120a28bc5ad0a2e0d241b745ad986e162c621450d8a1a3be2290c135018d143631f860516a1120e66f858b1a0111be04f83e9096d078e1b0914881fb078c78f8c811b2e03f21c6ce7b17a50de663286ca80572724789802b004a0e342f78378871b0d0c050818f00560af437c85eb0f8203ec884402b8e1a02841a186ad090607440158e75118212d43d183d7031e39cc101880d02ca059c3c08ee701a2077617188d6805700ac24181dd0eea1c3405083430d5a063c739880d071a059c0b287f907ba14147a980d11daa235a1c6c0a1068618444068ff50ff100ae24181d103ba04ac38680a102ea1ab413086f9005614341eb85ed08de0e3469790f1184613448ad85ad0fae105c1ed83b5048a235c8fb9207061a04cc68985211c96228c75c86291d41148672888a31d7d120e3568f590e1a1dd460d877306f2120c3cd8e7510163fec29085b503d1202e460870d0c2239ca3cdc70d0eea0f0466e879a86f31c341eb81e9019a0de23ebc70d0cc614147938e728f831c343cdc80d1ce51e060a4846f12c51dce67f838d07ba1412386c6f90d0d0dbe05083431392063c0de836e8ccb3f4474845ff8df217fa315c6f50f01186606e8f84891f1d142ea8883091e45142fdc53f0a8a147416b448f9be61c34017851b05ae1502246c41b20fa20bc4268560858f15d45b442378ee6123424784c70102035c2879217038a08dc16390868bcf135463d45e58de217ea2dec6fd114a3c121cbc07f0f350c0607682c58ace367215cc7030c3202aa117c3410df21d0c16c40178cca005c64f87e90449073e1f48bcb1a09046e3558be5130e266a08cc71d1e6e37da081c6ad0bd600941268bcb1b7634a40e7406385d208546918f14802f2e7c39f870b0e7e16f4612889118a60d7439b86b318fa0c245128aff067235d45f380590dee25ec4bb86490cba326400b8b430d5a1f5c43887c10572040c1cb829113a62a3200bc2150e020ba478a862b0fd61f942f285e70f8a1fc41178231060a0c041628063023604641aa880b002d22465f3805911222d0c44186490cba326457f82151031224637b85bd184a1cfc02c86ad1b1921c63eb8d7c90333c5416591748b7b2f9c02c88830cba32643248aff173e1cfc02c87df0fd61f9443c87f11e060d1c39b87390d6616f43ab8c6519391f5e01285f284db0b2c13687d70fbd203e1dd8c6c901b08141018032900301341d38f0b040604323fdc057010213143be47f58e4212e23edc7471a3d1ef67a581888d7318dc35c47a5818204ca3d1c083011212d23a6c53711691cb65ff858b18211a0e3a086828e4b1aac74341018df204042f5824d1d020a144668db113261dec37546fb8df20b62379c5f108e10c8e4c4876885130124191912f0512172a367c4bd090e22c2363d1471052132c4d58d48835b) (q (ReplayFast.packedGroup 6 0x3f6c006849102ea05ec797826319023ba41768fdd127e2a0c2ba87f515ee3fc2176c0db09821dd213dc87f011200b400e80fb01f215045328a82817b3f5c05e8fd50efe3f6c210827a817b3f5c05e81131dd2106c183827b217e3f72089c5dd028201d40238fd50a6a259a05ecfd70bba105c13d84e50efe114c7ea8fdf0a5a02f4774814102263f7483e882b224227142f6411382820f043888535146a002c060860f145d02f67eb839d0a5a015c0de803d00f617746c28d8901d60c1c1aa8995080e02f435b811313da1e443cc82ed1042213c1e78db30abd0d56296803d105620bc410884d079615742c6849710cd0c1e7c590e320f909ee7eb85dd1fb6003406d817502f63cbc1318ee91dfe3f742e084bf0d8e47e2131d06721a236f4864422b828201da105c45f03d200f42ee80d7033605f42e184e9001a071c242877f0f5e3f548b1907d1fae112408e419f9b0e047424f8fd50a5a128424284d908be17740cf8fdd2066364428285bf03d2082c4da8f6e841703cc0d890b10ba205047b48d47207907a671880d500c9067e2b285dd0a7a15d47748f2f033a3cca08ec4d90a0103c625191a3089238c406f8fc901b3304c7c740659fb238c401c85dd00ca2efc7ed40bb9c623f6c2ee8039177d019671884d100ca140c26880390bba361c24284a3093e12847508fd5086a019c078876102ea05f40bd8803228e3dbc7978f8b19023924774829706d241741c88fd3062a069c1aa40659c62019427e849f01371b847ea40658b7e38c401c85dd013601943b08767228e21744268f8b1dd202ec6958fd4817716fc71890a50aca165c04480390bba33441c08fdf08823f5c32a842b0b363f840d383cd1fa5026e718809b19a20e044c0822b0882304c7eb8ea101b21f04797409b8b7e00e42ee8fd5086a14b46af405d8072177426884d31fb2026c7eb4013a356019a006c5dd00263e3c026819f1c6200347e4805d1302221c13081e880bb00347e4819f1c62004c7c7804d0bba18443af88a304c2098c105400d833e1d7c0cf80bb04c238c40098f8f009a01740768f2f010a03ac774800901d23f6c06d803d0bba03c47c88485091245fc7ec83ad12fa0b1c0f88fdd1f8613040068f6f0bea04747f08fd3034e0e5a0cfcfdb00263e3c026805d01d63ba485d84451fae12fc3e88f6f082e00f413d85ad09e102ee71885dd0ebe228a02ec013007a177402e83ad0f9602ec71880f11f22228c242876304c244840888523033e3e3c02690c707de184422e419f807a1774009805d0f9602ec7188f910ec6448408885231146098407884851e023e3c02690c70c16067c7e481e984c6471c7e1419f8d4a404a05dc013151e02ea087c3ad1a8642ca05dcfdb002601743e5803d0bba0c1c242810f02221e143c6922f109e02ec7ee85c10ab902ee1d682c721ea2fc47978565070a25a47b7819f01763f4a087cfdb01b6017400983ad1fae12fc1838485008e148c1f7845103d23f7c2928493092a3f6c7eb84bf002601743e583ad0112036c01e85dd1b0a362427a827b107e20f47b791630f12212c8b48409207e043c2b0861b0c42187431180150016137410c82f9212619c47e18fd305d60a8c12141e98a4612142ee85bf0b8e17047b78fdd059a06bc163829703d23cbc0a0863e860f3f6c7eb84bf002601743e5803d09e101760098fdb007a17747ec8489060e38c402e841712c1017600985dd007a3f6c7ec8489060e38c402e8a8f1fad0c1e21d80f080273f6c7ea842d1fb63f542ee87dd0ee21e2406d852d0f9e004c2da42898a7a052a13ec089007a17747c880f1090a42cc16385650eaa3cba13dc4bf007a108427884891fb2121406d85dd0b8e108c42087b1038e05e40cd8f2f058e3f72091c7e90fae012c25283ad07ea1c3c6c382891fb6022440483a70bba1fe47ee85c1098209f424090b30eda151482a89a104f630840558123148d09f67ee86ad0bba159428c8e5519ba15ec22c880d17ca0604774830704f91fe625283ad058e380c87a42898fae129402583ad09a24294544844d1c6e0fd4704850305122002006c17d0b8a00323ebc7e91cc51f2e20b83ad0f961f5c1c08fda8faf139420b8ab10ebd1f2e20b849f12c21d7a3bac07b0bba03ac0d28f0d0d6e0a5c3c88c8122e6272c7b7475582f603b43b08763245e45cc0ad817b0342067c7ee8fd309b622e4429877487d729ec0b942379dd2065c075805302fa035c01e80810bba36146c48d4d07d61e448a890e10b7e45cc89087af13960444242848b0a463f54023844f07de289c1cd8fdd046e1d523cfcd4d1dd1167e0bb80ed0bba167c3e78e310efe3f52386cc2309a21e7c402870d1f92226c1588e208e1b03b40ca879f02b6159461182bf1fc2177407181c7214a3f5407685dd06b21f3c2e187851fba20a429e870d1fad0afe2ee82b3057e3f2408f8fd28eff0eb4023844f1a89167e0ca8dc91fb60d6406e90691af63f747ea853d214a3f5c2b284291b450d660ca80ed1dd20d6471880dd1ee635ec3cf8fd502b6132e2b290a486b306f40a58ee901da17748538fd50f9e0b461688784823f038c90240d9899613442df80890bba00f43e58f6f0352320414b80d9015e069c0d28fd31dd20adc17c885301e63f0c7e4826306b2024c0ba816d062a491c71884291cd21d848c28829023e) (ReplayFast.packedGroup 6 0x3f740dd80a909aa1d3c7e1813f0ec645cc0578ea102fa024c56c826106a63f22057c76322421d848c2917f01ba00e402881bb09aa1d3c7e18347002a3f642ee80831bea465c38285e704c205d47f08835052e2bec1cb8241002206543dd40a98bba3f6c2e380a91c6200e44e740a981163a847ed85c701ca3f740de80151fb202cc0578fd701523f54243816f01e102a67ed8fdd01163a8404187051fc206f405980e50b8e02bc7eb80151fb20e8c05e8fdf08a202a2078c48720b502f605e8eca8153022c05440bda2c620fc21140af81061c147f081bb002a3f6426f80af01a61d3c14b82b11f863f246f388430396218c7ea86b50756111430440b3882e10844c682891fad02be00a807103761d3c41a40a98f1e3a82045c17d001901960668fdb1c620384028808b1fa6068c03285bb11362ab47e140658bba0192045c5dd10a601964c089ee802b022c7508065008602f400a8fd5094a11140874015816605d405e83b309b2019400a8f2f01523f740d080ed01163a842ee87cf0f0a451c9178f8b02b63ba42b2847b09463f6c6cf80ae8167022c7508065008602a47ee80151e5e177405284a3094a3f6c7ea842d0b8214b42ae80ed0bba21244239121228e1f3c7c58177016502f60458ea100ca010c7eb80f1014a121425184a51fb602f47ea40f181523f747eb80151e5e03b40458ea10bba05d43cd81231fa901960548fdd002a3cbc0458ea108be38c4032811d01be3f6c7e484d1094603c46098fd7085203f40ba91990f4503f62ee919706da3f54296867b20f902ce77480af817e3dba054cf8f0152022c75080af014200547978d87050e02cc0bb8f6f059a173c3a190bc8167022c75080a9015e02840b640af81163a8405484a51faa14b402084a31fb610b424280151e5e03b42ee80b3014605d43e7878d104e0f442fe82091f1d02a626d80151e5e03b40458ea10bba05747ea80fd0152029c8988175004238c43e78d7b08f61e1405785650c8903f60458ea1016605747ea84db002a3cbc076808b1d42177405281750f9e1e1491780fd1ede05c423f8dc10aca056c057819d0cea3ba49238e3081fb005479780ed0bba1f3c3c481951b3e3f6c07e81b906b105c6338834302ea3cbc6c38d6b120a0b341238fc313ce1cc47e9415d8116048c75040bd89f6416a059c0491f1d00560458ea1011205747ee84db0aea06d4069801502ea34e40b8802d003a00bc07c80a5014629ac62f84a7048a0cec38282b111ba0a3200ac0bd1fb6022c750815d1fba136c2ba89751faa10b42968041036a022406985dd01663ba407587cf0f0a1e348c28829104e41cc7eb90b3150612141e58015033e3fc40c08f6f0b8e39920cfc671052e0c5412982431f8502ce0ae8fdd01163a8483380f3030238640458ea102ba3f7483381811ede06142ba817301e6136c4ba8fd5036a022406980bd1fb6010c0598485094e067c535825306e21c1452b419f885a14b4020839b07660f2c7eb816fa39a20fc3d040b381163a8405e8fdb02ba3f7483381811ede171c2ba84db12ea3f54216852d0bba2da449f839b01663f5a0aec0bd1fb6022c75085dd0b8205740b781811ede066c07281c70f6621140cf8fd50f9622aa0cfc0e50b8217740cd81c70f66211421688aa82df05740458ea108be02f47ed811d080205b62528fd50a6a14b4550415d81163a8422f80bd1fb604742e084c10bba05d42008485094a3f54020852d085a0574277883f239a212c1e881550ac5057605e8fdb01163a840ba80e71f9246a47c7411d9c62038403240bd81163a8422f8d8709a2128c05e8fdd023a05d420080a5015238c4032802101be037423e8fc91ede1aa40ae82832162392208ec11d0aee022c75080bd1fba128c0b68ee1035210048cb8f6f1c6228847ea416d823a38dc0458ea109461344611816f014a02a48cb8f0b003a00847ea836d02da11f42968aa306761aa4772850282df04740458ea1017a3f7425184d10112117c0c08cdd1ede066c0b7847d033e38c406e8064833f19c414b8043226200cc130824703d626847e1823f19e20afa0b7c5c30bba0e6c1d683b31faa3f5c296841b016504760458ea1017a3f7425184d10bba415c4ba90b308f606047ea8fd707363dbc296841b1b5902f625180890aea06d41638d61005e00842fb87f7014e30ac69d408b8bba022c05e8f6f02fa082c0068fdd09a204747978575214a3f54296816f1dd203ac01a8485206905be2ba83eb20cd047605e8f6f04163f740be800d01da06541ac81b901fa1e246e2859f1faa1eb48529133207103f63d7870c817b02242ee80bd1c62035407e8fd708523e4408e8f2f02f635ec3aa800d09963f5208ec0bd1c62177407e8fd708523e443b3884d0ec620843b0882908be07a47ee8575023a42947ea852d073a2654203855f079e133432585bc823b117c05e81e91fba15d407e81af001a05d43bd90670a8503f622f80bd03d23f740d782cd09b638c404483b3023a3cbc2ba8a83033e00340ba877b02de05c4833801d01f2094c0a68a6f01f9067e54181af011214f4615814d12da0f0208ec3b301aa05ec6bd827d0f963f5205ec5dd1b0e02f41d98a8f1faa14b41318449215204740cf822b1dd209ec79782d1138909ee87885f1011206a44ee827b08e2094c7fb4263817a2a3c7ea84d90116))))) (q (q (q (ReplayFast.packedGroup 6 0x39400a8fd9107e432a01dc2970022022c75080211faa012c6c382ab054a3f4c7e182fd04ea12bc1ba82e0806b00240088fdb0b8a039400a8fd9098e13cc52a883e80430064008808b1d4200247ed85c5002a3f642ee84311185006600480111fb6171407280151fb2131c20b80191faa01041cf848709de20fc8e69058803300d47eb84170022022c75080091fb617140cd80151fb202042228e3100a200640368020806b105c008808b1d4200247ed85c501ca066c00a8fd90bba0e8c01a8fd5207e20bc8b187b1107e036415a4035802a3f641d1800900223f6c2e280e5098e121c277883f22c640fa010c175101100460088fd5002a3f641cf852d001200f479780530102131c0cd8035007638c401081b1008e159476881730a6a015c2198fdf067a06f46fd819080af00242e180150bba36b463f8fd70f9231446438133071e0162029c0151fb202040088fd50012131c0cd8035007638c4296839f0bba105c2248dad1fad011e0088fd5001214b42e185dd008e211c02984170ab9014e0238847002a3f6400480111faa131c29685c3073e17746c7855d10be106c41b8fd708ca134c8ff4047802a3f64004885d1b1d00f607681770ace37144db8384806b02c400880351c6200f47188fd5037a17740a7852d086a14d450d403d80223f5402080090bba105c0338767109a170c4f94035802a3f640088fd5073e00242ee8073082e11247d38fd6802300240cd85dd0022011c7748d4d22a243843d78767006a0a5c05881c506d242ac718803d027100d600480471dd203ac01a8417002a3f64263819b0102177478680dd0dc5011e00890ab1c62011c79780850362037402880151fb20024263819b010217742e1805d0a1a1862023ce3101ba014400880151fb20024263819b010217742b389a3070a44f491792170f560a5c0e28369007b0b2404a4035802200240cd85c30eee006601c813f230228c2008c17502fa465c7504009837a00547ec8fdd0012131425e84c91fae3f6c7f08019002238c401c813f0ec2451c29e879e802306f47ee80151fb200242628fd7097a3f6c22480111faa14f4010c52d037a00547ec85dd1dd2052c075898d006a3a8200cc41704da38c40088fd508663f7c6f9853d0042052c03a40118512429a004cfdd037a00247f0801104da38c400c8fdb011602cc750401980123f84008826d1c6200648558fd4803300247f0801104da38c47ee80151fb2106c7eb80af1d4214f411b401180123f840388fd303323f7400a8fd9010200f4718803901ba04fc05e87630ece0a7415191730f623f2400c80110d9e06d475085c71e5e09d47ed81771af637d47ea403d80123f840388fd3008e014c01e829d05463f241398f8e80a73f7402b8fd700a61482023cfdd037a039406b80e31fb63a847e48083172206d40c98f8e807b3f740048fe109c601c47e98199002a3f6404085dd0efa471443591cd22e61eac0088ea10106010c01e817502ee02947978485036a034c1598fc906d607342df85c721763f6c851844f1fae416c7ea403d833200547ec8081238a45cc43587ab00223a843be91cd0bba3e1408f82b50b7e3f247ed8e7f089e024c7ea4011833217740be850f023e07141308fc906d222a2004c0711fa6066400a8fd901020aac0048fd500223a8401e80d70116011c3bb80bd80a203f2023c0111d42035c0388fd3055606647ee80151fb202040238e3100a210a43be8fd71ee61482023c41700223a8404580091faa3f740de804700ea052c29e8fd7084e02f47ef401180123f547ee81bd1b0e004420b81111c6202cc7ed84d51bea465c255810e822310ec2148fdb1fae12ac3b9401180e23f4c1558199002a3f6404080111c62014401c80dd01fb446409f401180123f540388fd305563f740de8d8700223f5c02b80fd1fb613546fa91970956113c087c3431a7e172c27f40fd833200547ec80810bba03942e387831f0a211406cc1750b162022008c4450a7a297a004c0711fa60aac0cc80151fb202042ee83bd0a5a00ec718801100a6002402b8ee91fae00d475080af01b2121c7ed8535089225aa06cc0151fb20e7c02085dd0796207c412881b0f161194088856502ea05dc7688f2e806b122c01a4011802a3f6404080711fa60664155803b1c6200440578ea101ae122c6e991c4815f105c3c74011802a3f6404080711fa60664155803b1c62004407280d701c63f6c7508fc91bf63f7c049881f105210747eb80a9889201ce0398f8e812700547ec839f0a5a01041e5848501b1004600a8fd901020664155803b1c620e7c29680410bba1df48e288bb0f1247348b487ab079612142458ea100861004898817504c2047c3e78fc900220bf457d8fc28077014421a80dd223200ea038cfdd037a00547ec81bb015213543a78fc301263f54020852d073e01c4718814f00a210d406e803b0ec645fc41083cb09163a8404187051fc20e5c0ca81971e5e3ba4079876e80e3024c7ea852d1fba00547ec85dd015e3f8403887051d420214245803501e303b479740af81263f740dd80a909aa1d3c05780bda2b63e3a057cfc3054a00547ec86771faa3f7c21980af1fae112400b40af883a187c418409381521ddc7ee81bb015213543a78fc3002a3f6404085dd01ba024c214826d1fae3f8429e82a51c863ba2049c0dd0072) (ReplayFast.packedGroup 6 0x1a1c7ed84d3088e3e3c00c87631f2201ac2018ea11302061c0a98c1324a2350200cc52d0bba004c71880151fb20e7c0068039082e3e3c0048f6f104244841e5848509163a847858175030203c43e7400d802638c404d8021001a00647ed80151fb200441d580131c6210ec01a8fdd0b8231e43f48780806b00647ed80131c6210ec0108011075600547ec85dd0a7a14dc0a68a190a621e02010c0131c6200647ed80e1002a3f640088035145a3f8426483ab007200247b785dd090a10ec033876b108a2ce42778fc90b823f740d7853d09be3c740a6889b1a361b2a006c037003200d40048f6f002a0a043f480211d4212d4006860d02ea05ec1f98b271e5d008601b85bf00323f6c00a8fd9002200d45168fe1099200247b78d87095e00840ba89d30302173c79783011fb900862df80131c6210ec010403780323f6c0088035075600547ec87e90f921e0454c83ed0156331a00cc01109a614046c3801100823a8426980151fb200d45168fe1099200247b7848509520064774853d0a763f742bc85050b7e42c401b8f2f03063b4201bc0ed02f60b1200cc01100823a8426980151fb200d45168fe1099200dc00c8fdc806f004c71880d5007217740d287750d6e3cbc3c8817b232900d60098e3100223f7c01d8fdb215a00f477480411d4210fc0758fdf0186004c71880091ede00542ee8f910ec2451c8be8239232206947978fd31fba1c143688035006e260468d8afc808312ac154403d802242b42698fdf0186004c718803900123dbc00a8fd9010217740d5853d087e365c7ee8297098e00f47e981a70e7a2e447e4898101be369a01ec01109a63f7c061801300123dbc00a83cd1172214c3208835130217c457e403b9fbe004c7188039002200547ec85dd097a038421e80670ed6211401d8ee90a7a139c27a403b8bba004c7188fdf087a00e407080670ec2451c8bf84e5018600440048f6f022e1adc11c81a51e5e3f7426f8c81029a0192009c011151e004c7ed8011002a3f642ee8fd500820e7c21684870a5a0f2c40f88251036213455d86710076112c7ef800b0abd00ee7ea80151fb2004c7ed84870a5a10b429a864318e9004e054801180123dbc00a8fd90bba3f5c2628011002605d401d803d0282429c7ea8995105644843e780e9248d00f67eb8e31085200ec00980151fb23f5c0048f6f0bba361c1df90711d4220cc3b58e6901be3f240a98f8f0092048201dc03b00123dbc0088fd7082e044c212403b802600247b78175001a3a847ed8011007a038401d403d802a3f647eb907110661dac00980091ede05d40068ea100221774734803b817e38c2009c0111fae00247b780151fb2177401d8fdb007a4324718842500720384009403d80763f6c0048f6f002206ac7eb80151fb2361c2df803d0282079475080db091242d420b8112807b00ec7ed80151fb23f5c2628e31084a008201dc0111fae00247b780151fb2177401d85bf0b9a3f7401e81411c6218a42148ea120e2465c4178fd5109a27ca01ec0151fb217747a587e905023cbc2b3834a807700247b78011002a3f647eb83a30bba432471880390c5210a475090711b52465c41788211faa213482d852d090a157c785836c804300547ec85dd0072038421880671faa1dac42284ef090a12244048ea0802300547ec8fd71dd2004401d9071082e01cc0104037810a1c140048f6f002a361c3388036807703ac00a8fd9074613140048f6f0bba361c415882f106e43842338d49047246443388fdd1e5e3f4c0428705006f20d46bf8ec906560e0c1d240219dd23f5c00a8fd90bba38c401c8037004241c201bce3108523f5a00cc009217e3dba008cee9002a3f647eb84c50bba12140088fd509163a8400c8e31116601043ca8021905e20cc870876b1cce1ada00cc0eb002a3f6426280091ede177402184011bba05d4797819d08361f3c01b878480233ba40088fdb090a3f5c0048f6f00323a840108e31089e151401ac5cd144d008600a8fd90bba18a200ccee900223f6c00a8fd91fae13140048f6f0bba361c8cb81811e5e067400c8fc9215638c401c80df0852019c01b87608033465c02580fe8023121400a8fd900123dbc24484871d423f540258809074e37740ba8f2f0022039c7e4827f1f1d00460ce80eb1fae00247b780151fb200443c8915122661fec0ad82970ace3f740d7882309c63f8414f82a51f9209d47e14011833a177435b40098bba00240cd80111fb6022c07285c51d4200847ea8035090a20240ba81c70f5e014c00480111fb61714072808b1d4200847ea8035090a20240ba804b014e00640418597037a00547ec83ab0f020fc42918d9b1ad600ec774812d0072230a01dc17301e62334488880d049100d6008808b1d42006401a8051118500d600480111fb6171407280151fb2131c0cd80810bba00d43be91c51f0a45a40ba81771e5e014c00880211faa3f6c07280151fb20024263819b010217741d5803b13823ba201dc01101163a840108fd50096028c130808301e63b441c8803302d60c5419581eb047a3f0a01ac01101163a840108fd5009600640418d87052e00d4774803d00a6011c7f0829f00763f22029c0111fb63f5c21080151fb20e8c8b18011207e3f6a023c3ab215e28b4270863b01a614ec3758127129a23340f982f4807b00440048fdb0b8a)) (q (ReplayFast.packedGroup 6 0x5c1848a050aa2047200ec0630c361d1c3858669025a047c03a801d06821d1c37d401d868a1bdc30d90850e8e1c2c334801d00ee168c2a185410dd63c741d591170b4e2f2c063407788d21d1c1848f4b031220b409380770fb64634428813b022501de8f38120803b11a437b861b210a0c243a3870b0cd21fa41bd838b03a601dc09380d702520cc400e90f910a2029c5e5825d027a1d9206bc1d308d20dec37b85a30a8615043758b2f1e3a319406385a680eb018c096861b08d20c243a3870b0cd21fa41a0851d0a321bec03a80d703be2d7c7fb807701b233ac11040d9824e02bc00b40d78e8e11a430d81370a36036406b80750e1619a41a086fb0a3214741848345025d04de11182ae825f403441686bb024d03663a380cf23ce105453a40d78a3a11a418487470a7604a48f38a7480eb11a430d87470e1619a41a086fb0a32147437486e506121fa437b8d5d0d4a17fc06b812f01b201d40e4812717961aec7758070825f1a941a087470df6146428d86e508d2074c2fd8b6918ca1a3206cc61b0cd204bc30b8de520360364093412f808a012409387bd0d7504b630d87470e162d4c33441278a0e049c10a8a0e824f005c30d842f176e296208fc469061227ec00b855101271fa45ad4063823e11a418480930f7e198c3f4806316b6041c4fd412385d21c043f8887719a60c143168509022e14ba031c4690c920c24031812d17f9018e38082151e2a018c3f588730f8a384411881371481024e08f846906121d1c37b87bf0c92198c3f481271132048c0498347025a1c04174821521c9048e5198bfd19521c0417482150245024e049812d820e283a049c107192628a404986b30935049e234830919be041c52041099f560422091c69f1d2e21b443a87f10f8e0c14097823082433d2c0948e950311047e23483090ad62f14502854d023b1fa45d9411985661a72089c13d1c2d044638e8ca30fde1b62087c7df188101be0b282851c3a01bc3538add0e5e1a3a081c5df099d04061a1890481ff177c78a864f128d03f632782cb069d037634f858d0c01035e2f583fb130902be2ab80ae81331fa406e80991d622cc204cc0fd162a03747368883165619243308aeb165a035c0808a53013203fa080c10b15b5026606e80cb162a2b6c38b8099161218142d588b681ff120c57a40fd962a037459280f78a92005a017c02f0f91014e15e805281e718dc12f40f187c20a62076c06717a503a62ad8ff081331bc404c40e5a0223bda071cc311f6103863f48cb281bf013449c40dd920e0bfa06dc3c3002d03667a586ba81af39b4595873f222a2cb42ef8d9315b60ba47f1402fa12a0ffc88d845516e600ba06aced717c5030e3778118817f0bc414640bd8bd60af4696802517d2040416940bb8d7a45bc7358247047502ce015810080831af4009804081630b3471f866a80a7014c08140af8aa23362056c2cb1baa08ca054cc2b0c4d029619f890481470f84674409b8e8626ea04ac5a91ec5024e20f8e7d126500be1b086f70b520ffc0498095231a03dc0178df30a7d02562a28b5d0c6a02b2049c745167628aa045cf610c2901ce2c9913b14e101c688b91c71c1501b6310821680d72e0410a8ada80cf1fa433e892d05fd019642a87fd064101063a186f90d7a38d4020897880bf1c0c18f80aa80a320e40288bcf125a1d0402ec3ff161a0d941b180d280af19cc05540518fd219f433881330ce2011c02886f906721d2416c846320be1fa45d98bbd0b0a142c38a86ef115a441c6cc404780ba015c5e78713008e3d1400587e917662ea42c8864680bb015c5e78713008e3d1400587e917662ea42c889351bed015e02886a50df220e43a087790b4a25e45e68057122e0cec56d8b95171619e45c0405790721d042d28979126a1fa45d98047175216440f0805717161c5c77d8df680af014437c88390bd61a0c1168cc880a717ac6968203040a0b4c23c8032808f376c02886ab0df2014c09980471231014e0288133045e04cc3f48bb3125a011c2a585d3178901465e48057002e014c5e68f0517923a8c02b801700a62f342ef87e91766227c4378d7300a1015e3f4840a80a710443dc8bc500a62ef428c85a080a72f243dc8bc51d461bbc49a835f0e0e2ea425d88a100bd01461af8ba8808f011c3a0867c809716bc56d404786be24045e44043842a0022020c6a51dc60fdc12c403d9f521cb201dc6a9187d00e674b88750fde0bdc36a8600806f00ec01c8037179244ec60a4037807600e401b8b3722762cf201bc039007600f410482e500822e542d78036808300e401d91a0807b0c4c56d403b80723bbc104864910ca44445fd800b1d820c345b5803b0d423c541af86570fde2c246b8871d0b22239458a403b85ca203c7cf403985ca3adc1048037861a3e7a01ac60108d500867bc8d0680331b547f140159c0a3c841138f2480271d0c70940118e521c841cc8353072900364b68edc801300340048fdc801b00647ea8011001a110400980ba801300247b78021090a00647ea8011001a11047ed80151fb21224750804b0bba004c71880e11bba3cbc2218fdf018612f40d784df01a614f414b863e804317740098e31001a105c01c801100323f542208fdb01c2019c3b58845002a43147ec4019801a105c0098e31007200440048f6f002a3f642ee8d870a5a) (q (ReplayFast.packedGroup 6 0x1a8c5b080f116a6333c0858aa8817332c461e8bbd022a356c3518b6101721f7c3f788a70e0e028c24c8eba822b32c4676858d116d03d61a68098817b03d402b8bbd187a005c1ed83dd19ea33a418d405780ae02f408a89af016604ca08ac0f50179015e05e805701eb0d7c6794057817a1be43558bbd002e26bc1ed83dd19ea33a437e8707113e1f9c07a833d0ef2031c2f5805703de01f416e87e105ee034c1738b3481eb2ef4554810b103a333a05ec0bd002e04e409982bd177a301489d80a319d2333c63385530a96042c1298a3919da391c55440bd817a03d40a58cf281eb02f4099859d19ea2ef4679864b028102f60558203026602f46748bbd2276301205cc6ff0172197c0ff8132808f0d74023866481731bf460140b7876a11ea05ac2ef054d020607a82d680ff108400b40799c1a24ec89d81e080a31c94055404786ba0d043a1824d0e72374419981b51855009e3278e96801f02640238027001e01e444f8b0b139a01fc73580511226045c4a7407f92ae24ac03f8027129e41e45a687fc80fb1a9c23682df0d19014e0298d8a80f70b2c04c4047801e009c1b48132804f003c4b28081001e011c4b28027125608bc47c810b07ca2672023c00f00f6026458589cd0bd201f402389350e0e002c32d8ce90d4a005c1ee83d3024207dc3b4407d813201ec00789bf0aaa2c2c00b89cd04ce48a43b44047801e2594060807b0132011c4a786ff0e0e2c2c4e689c7001e01f403f800b0cb633a400b83dd1d1602e402040818182271a03dc89f00f31f9c4958f15129d003e0a68965001e0454489400f81320b2c05b89d9001e01ec03f826b0fb21e9c4fc811f037a02040858117128a24f405a8e3700f1047e3ce88152375020605b82cb00f601fc13587d90f4e27e43ea910713b2003c03e8081037a2f143a288fd1246232c03c891e822f0ba403d807f059634ca08ac7e902a60454007814d00fa020403d81171246246c46f8bc5123e142c0e18276822f045c085899c822f054c08a800f029a01f404088e711de23ac465885b0f523caa08ac11513b2003c0a688fd11be246c5e289f903861e9c40b8d51124d045608a81170b1e05fc4ec873f023e1bdc0858e371b1a255208bc11511fa042c71b8cd8822b003c47182e913b21cfc00789270b660454385834720661acc703864911b6045c1fc8635139a1c0410a83030eba18ba08fc00f062a3c6a05cc95700a6271a05bc00f11f102d63a289be80f3176c29a8531232e42942eb83891b7d003e4ec814d02a601e44d6800f09061cfc0ae807d01021c5405c858302fe349c08f86f5016e242c49b80b51279047e38a807d0102242448e891f0d46053a05bc00f0e7e057424180b90b0605fc6938715016e24344bf86a31e9d02de03e8081016d02e603e8081128a2f144c1858702fe349c66c80b791962d3442a40b58d463b6203cc00f02d205740638b59067a1bdc03c873f0e561a040bf80cb0a2604f4726400f82ba01e403e807f0e7e047c7dd80b7001e3bb47b180b51e860be478b8e8500fa01fc7c68f410b8a26fa05ac6890421003e007849b023e1cfc37b8079124e452461580b51d85003e08f8fbb0dee003c2d98eb5016b169c869400f823e057405b873301723a147dd873f0dee05d400780b500fa01fc2d989751e7a14d4065817f13a6315c78b84a31b3e3d0205ccfbb0e7e0844344849b03761d3a05bc11f0e7e057437b80b704221a247b1849b1afe43b205bc11f02de3eec39f86f7017202dc03d807f02da15d40da857302e633840a486b10dd639e4338915f0d0a060c7568e930f2e35320b6ceed204e06cc1b3411f8e7e057437b811f02da020403e807f1e7e05740b881770f6905c60ae807d010201fc24d81711e7e095c0bbc1f11e5105c60ae811f02df1cfc37b816d830a1cac0bf816b8fd2032a08fc73f0dee020403d807f1d5636fc108811f1dda126c2b98787093a2e7208fc07b010201fc7558dbf0f6a00b408f415d86861bdc3f480cb0e7e05fc395415b9b620934179833306ca02a20a9c07905fd053e79c88ca829b00744ec414b8fd203260a58cd9019217f42a780588297155406485fd00b105061af852a81930d7c3d28155018217f4381813f0fd2032c0648c39178a33640a083c917da32d41a68f190e2a1c5c0a58cac8283249468140c981821e943f480cb0e0617f409f81410d3e019c45b854b0d3e032c0aa85fd0e062d1c7068715199e032461a41418e0603b41af8bef0e0617f406087a5027e0d7c87786ff0e0e1fa40a080cb113e18ac0aa834d1c1a1c54581814b81922bba0a0c35f1b8e44ec497413f8c9a1aa401b413d8ab2233209dc6a7096212e404f812682731c0c01b4137803a240a096c0310d5217e4096412f8d5208340fa812d84960482094c033119a4572093c089086d048634790810d25047e1d48f46821f043c5e241138e463652082ce3501a50366026804508ad035e65c901d00563312006c22917c200343628b76815f030451d40a7803a0c4203bc7531e29007600e809880d701ac5e6401d803a11a418487e9020901d621d8016805f10a400b401d805e0072031c2d701ea3aa2017c747222a00bc3a39115002e11a418487e900c601d42a48a3280eb44542ab801680c702bc51e401d803a018c23483090fd2290c0838ce280c72f343a3911508d2) (ReplayFast.packedGroup 6 0x1e40038703006e0b9437c82bd008a18943f080531b8601440b2816100ba01bc12a832b238e046a02ec6a508de0fa404f8e7508da0394282405180f204d40038703006e011419e80510226073a028c0070e0600dc03c8625057a17ac37c8f110402014415c8be280a701e4003803500121c0c01b82bd067a02ac88b885100a605a487b8d950065014e0038021006a0024381803700f2011431286490196038c057866c808b1a9415e85eb0df20cf43078e0901163a6c6578851238e295c19a8f230d8601bc4b84009867a01e43388175000e1c0c13086a9004a145c1268e6b0092250c149837d0cce447418689c30742160470790031d7a002415081ed0ea2393c022812f00de04a2024c33d010602740ad816502c202a201ac05d006a1c0c03c85eb0d4a014c0248473080a321418f4049806a01e42f586a500a602ac6428477000e1be40248fa921a90126428820705ea012437585710aee044c0ac405380f217ac01581150156080c2d9810c806b008403c803500a60174015812d227e038c039c7031d762a04383889f0fce043c2a58c350fbe03b202ec0210192375a029c703000e00dc01080530c9201cc02e870680e701e401080070e061bfc5408a3f04de1da202ec703113e1f9c087854b00e5014e01080c300f217ac37c80350c1e38241d782691eae406400b403580f20344362803500a6017437c85eb20aa243c15b8251016e1cdc73a8723024e147437580f9031e34648e38bca80bb001c03c86c5006a04e4029c0d10d52268412388dd18ae23047538324806b01e436280d10042001c757850500a61c8c01a802b048e0c9405081911d1a383c64a4035882e00d403c8021059e01742f5890f00a23e3442888d280bb00840648d0100421c54065870300b9014e01080d10a0a105c01a871500f23abc35386c5019a1c0c00380cb0dde1cdc6d5864d056e02f42cb90550d22117c029805d90ae152c5a38e0c80a7032c66c8b8f100d00860108f8100a623f401a854f199d014e0108529126a01e43f187150b0a014c02e8c091bee03843f9405d8df21a9414a402180f20d44010836d00f20174014801b057a083a02ec0790e820174029c00703f9008601080070e0601e42ce805322220232029c02102aa3052010c02100a6019a010c021011b44ec033402180f21aa42f580070e82167402f82bd0df223f432480c10296008405b82791209014e00380790b3a014c3f788a7182e2c2c04c4053857a1f7c17b8a6d05ce02cc0294079800e04ca039cfcf01d9002e005809a80e3057c38c80fe80170d7438f91710672002c3a18d2102e201c4082815c80e31d0c1ae871f06fe00741c9400b80161d0c35e873706f60ddc1ae888d12f217c471a80b102ad002e038801d001601cc88887431b6e02941048fae80e70074038866680170dec597838706f6029c0eb81091855001e00388850015010686c880480431b0c1ad8c590075002e003804101b202340748901044a001c02080d9011a03a40a68079143e08bc00583db103a01cc0058e0d0042152c76f40e98e861bec71d85a907fe0ddc2ec40d980f2001c020822f0df215fa061c417044901e60038071857a0032020c0410b3205340618041000e02ac62e91171eae287c03c80711c6a0c8a061c00701561be442885390a2243541ec853280f32dc4065800b0e06030c5cd40718196002c03c40418e86001c0558b7301d2031c57b80410bd61a94381835d02e23a4463e86f9029a445c1c9807102420e2c60991e71632022c0c4866d1ce214dc06c40e9800e1d0c1ae87371d221be419c814d01d2313435289188183192480c8650815f105c01a871500f1001e3a181e3015e084c060816d029e001c0ed8173103a3bca003c14d029e05b40578007018e030427b83410322062c3fb80fb1a4a032c0b74173829a05b405780070182032c27b816f80160f9c5aa4007829e0d043a1816f22be001c006416f842602be0b6814f015e05bc0a78743063a347c54981718e72138c39b416f829e05b40b780af83b61fa4057416f86ba0d1c060814f06821d0c18e89e102de002c68e8b3f0e0e227c03383d5188d05be0808c2b0dbe1cd426d803a82db053c127814f076e084a0aec74304b624a20a9c4d70a01053e0608ab500ce1fa423a414d8b661d0c39c8edd06320d5c4f040f1834a03c20a5c6ad0bd60b4c12680611d9a23820a4c7b70435050678a8ec5237504f62d4811f891e446a08bc08b238d04561028e810155030e06186cd0daa444a007c00f03a903d6007902c81e3003c78640bd8e9e1aa48248c570dbe226205ccb97078a151a051c6a10c01015e02b80b919d9015e3f48ccf0a9200d602b8cfb002e00d45de8b5719ea42543248e6d19e62c742ef80bc806b00d47368cf2806b1fa40518cf70d323a2406588830c9200d2051c0a301e1006638c801881e32ef467a85df0e7e1c2c3248b1d017b30141748f15042a3f8c3f287190245028e330863080af015c00b80bd06ba0ffc0608cf3180a2ef467680f1014644ea078c54b199d02f65de80bd0182301467983dd19d244ea05ecc3d017232c4676858d177a1f7c45b87ef0d2e1a6c4538cf7163a19345858cf4817326bc17f405780ae02f45de8c3d002e02e46b3874101e2045467980f5177904563ef88b70fde277c45380a30e0d03c64d78cb11ab6)))) (q (q (ReplayFast.packedGroup 6 0xbcc19e8085018e17ac30b813b007e0cb401a403f867a021406385eb0c2e01f41998d95007e1412027c0f7016d011e3f48715067a02140658022807f095404383e31e222f2a012c00b006d008e0558f4f01d9004e009800b067a02140639091010e0864345873d06ca0c9c04f8e592076049c0628ca11b2a1d6443e8bcb0cce1062009c00b067a02140638013006e002c19e8085018e45bc12a90910d7a13ac009845b0046014c3938fb080470ecc06385f1018a22fc1ed80830a0a39d2005c00b06ba0d8c011802506560772012c023067a02840c740238fd2002c1ae8047068e009401f80230093044c02040478b52011c19e874b0a29011e005835d068e00fc012833d0fd2008c0898057024202540878089025236543ac887d009d008e00380c901aa032c05e87130de21a6408b85c30761002e0118e9100160b6c3768b768047008c12286ed008e2ddc39e4047804608d40128007007e1acc2f086990de21fa41ff80cb1125008e0128007007e178434c833d06660cbc0a881130046235c0238721017d011e39c87370b2e1acc2b680c28047008c10e833d065e1b9c1998025007e0b8c33882b30e7a0c348c380f92222199c6ff8a8300d900fe01280ad007e012445e8943008e476c17183630211030e3f482710199009619e81150d5a02140768025015a00ac05780c30e263d3c0554043808602aa08bc28f016d045619e8113038204bc08a81170e621bb4199824501a504be089833d0242025402b80890dca0ee43568129101a21f430b412182260482067c0d506de03b2062c0cf018a087a096c7e91296007407d41118de20442093c4d12075030e2c185870185005e21c801680af15ec02b41218afa015a08fc47700ad046e0b18056823311e402b41178b72015a08ac5b700ad044e0b48056821f147c02b40a78a32015a001c003014d043600a848282131bb41fe40d99bb6015a009c6bd0025014e32f850701d2036402941058d5e0212080c4ed002d02fe19d80be81ff059c02b4007800e344207ec007148d03ee003838c81f3001c68940ef800e39ea074c007095903960038c5481c7001c5a440e1800e2a7a06cc0071d6d035e00389da81ab001c63940cd800e32aa064c007198d030e0038cba8183001c55f40bd800e342a05dc007189502de0038ce68163001c80e40af800e035a056c0071a2902ae0038c1c812f001c5ba409599ba015a048c6a90be2091c7bb86c1058101be6ec8056805b1abc19d824d005a0a32034c57900ad016637a88ac8083380c02b403f809235da01ec0a10fbe3a2c3f287e7046a441c4088291196e0b0c76d4035806a01ba013cef500ad005688d803f002e220c01381370c6e02bc00e82e5007a04ac058914511fa1d142df85a917760ffc2fd854510c236ac08f8ed3028a0c546fa8099062e36042148ddf002a01040bc403f807a009c4419145089a16a42fd8d78807b009c4418a2d0129009e8a2801d061602ac0138883088e1d1488a914511fa16a46bc83ff012e0384605803d1366050c45c8c32804f1d140559115015e220c331812b00b202c447e85bf016613f402b80990cfe00741728317016e0074013806b179a2f2407e8b94804f00743f982e511061924381803f182a2fbc60b8bdf0b0e177c01382cb01de3f8c4368fa109161b6c883848d0ad100fe00e87f31106192478a87eb0f8a00fc40790771a1900fe78a87e5220e1fac3ce887305d2220c324801d0e0601a47088fe3091a330463786d70b0e024405688d1007e15a205bc7f3166e2dbc59e80ff16d902ae1ff80ab0e8a446c39985d6815704f400b80590162220c8a280af035a0b542e68e011ec618dc55b80ab013101668a280b7028e016417f40b7910635e4860801b05fd02c6057853905fd02be88d85a9015e1d142eb40af8162135c0578745035a17348138c97117a358c1bc40b1815e02dc45e80b10b523d8c27085d505f2380205bce6d027902c605880b3015e220c30888bd05fd02ce15d8457002d02c605791451106484c8ad8d78815f02bc08c801d05c502be14582fe81570c5c501841b1c45018e47e8056800b0014031406f800a01ba054c0050201029e002874c814b0014482409f800a250204dc00521b9023e002915e811b00140db408b800a370a042c0050ef1020e0028be280f3001444c4073800a274a033c005061d0186002895c80bf00140fd405d800a257a001c0050005016600d90f280a70c345a74045878e005a016c5f9005a095417880451a523bf2028d17b0be2023a026c227013100863e19076800f1fa400340098d5202ea003c0790042014466f8021000e0144033870300120134186810b14ee2acc5428a510cf208543298819008629f452d8223044207e462f405180120552010c021009a01cc028825520aa1b0c0308cc3004201347d485eb0182014a028c5eb0d4a0af437c805100c2016404580d480b31924010805380a6019a028c0210d4a0af42f5805100b21be404588c50c250166381864901da014e89d8b0680a3013412686a50bd61c0c02f866d022d013603c804d00a2019c01086a50cb21924381913b147d014635e8266809b008402680c300b1013603c8703000e04fa022c2f1204900d604f86a702c205940b48085067a01342308f3b096e2774615909106c613e437383368013008401a8009067a) (ReplayFast.packedGroup 6 0x844094015812e18f408e40118fd2004402280b9012e00aa008c7e90bfa01f43348649000e00240658010801f013c03e400b8fd200d2002c0691ed5000e3018f1480031fa4011801500fe01f40278e5f00a2186c1f680b7016618e43198017000600040078049216e002c04e8853055a098414b80911e02006c7298e3d1416052417d80051bf1006e03a906b2012418c0f68afb0cee13243e9400f9c8a01d481040039fd201d471940018046005c03e804f1cbe01fc028801507da02cc14d804d1cb6039c71180031ca6104c0004003804601f40278e5f00a200541f6807f002e396c05b8e6109860154059861b001e397400f809b010237e40d1813101550006011807d009e014400a83ed1cbe005c03f8e5b0002020c5f78b8117fa04040858c0f07be29e2000c02300fa013c72f8051002a0fb403f80171cb602dc73084c30166383c02382d7025637e400080eb01e2000c72e401780fa014402780bb002b001c00a809500c10056011807f00fa01b400a808b07be011a00ac023008e008c03e806d0066005c3f4804f00a20fcc490807901be012403f8e5f0c92074417a8067003602843648085013e01bc068874f0de600a40128003002900ce0118047004601f40278e5f00fe02cc319800500da01e43f4805107be07440578ca5011600cc4a981830966023c6f88a830a8100ce03f80410066063a020c02300fa01b403f83df01161fa4065805100f2013c2f289f11cbe02cc209899903a206f40398697017a021c02080030e2a000460780f700f502f6011806d0e7502ee50e8cbf01b6337a03fc07d009e42fc05d863500fd02ee011807d009e42fc2fd407b80ca3d94032807b16b502de027863502a602ca058c6d3003102be4dc8208815b2d1430085df179902ae07582fb01e900be07b8bb2804f01b40114015804e0c5c0178e28800f005400340198032001a005c00b11e1029e88a80068013001c0058008814b043400340a1800e002c35c409f801608ec003409d801630ea04bc605000d02560d680068113002c5a04087801628da042c00b1b55020e09b800680ff3d8c003407d9106001a037c49b000d01b6384800680d31cfc003406580163182031c00b150d018600581e680bf002c636405d801631c202bc00b18dd014632e8006809f1984003404980160b92023c00b0615010e3318006807f002c634403d8016307a01dce6d000d00de0098a9c806b004c55040338e5212e2018c00b172900ae0098a62804745140034017895e01ca009c0130196162401140138026005c66f402780fe0c5a00bc00b000e02647368c6117fa2ecc39f801519b2070c0a08b5b004e0d1c1a487390e6e30d42cb8fd119ca3c543f587ed10f221a42e480171ac60ca4671402780163db46304013802633640038bb300461c5484a86490146001c84a86490e8a3f1c5ad801d19c9008e003800b004d00760ec80a48027002c63081c30016001c6308bb317fa026439f888302820ba43248b5b081a1d6c6728347069217cc61a401198022f3a005c01d000f1fa407680ef000e002c01b400781761c5c00380b700460036065858500c5001e00680070026038400881d90209001e0098007016e02ac04c8699015a1a5c06c864d01da142c024401381f608bc07680d500260bac01580b7012e02bc06c82f70fce44044088065006209943e6403180260bac17b87e522f241e405540138d2e004c05d4011809e02f2006c00d01ca02c407180ed01ae00cc0188343002100ce05880e501c617ac006803501da035c3f480b701de041c01980fc806b047c01d403383a2266463288dc802335ac0c880ff0236319404e890f13420464019400d80221fa405b80ed0d2e00d40728343010a02f42a680fd0162038c00580bb05d644040328151001900463f480b701ca02c407680110e8202a401e4011802200d201ec10b0181004607680110fbe02ea006c0e3016203942f58697031607440068c650d1d0046008800b018d00de01a801119ae031a01ac0ed00631fa407740298eca01d42d84025959a2b0c560840d159d003611a8343010a02f4130803f017603b406b871b015e091c12587e9001a2ddc05b80d5004a038c067806f068e00f42a6873d02a203f43618999031900965bb80250082029c08d8069023e034a012c5eb0a16153407e802902a228343ff88590ade117c27580250d1900a65bb85eb068600d401489991ad500a6062835b192200ca008c0110d4a004a012c0f9061a03cc0218098803f14dc0594011804a0cf402b81db0022044c0c54011801600dc063806d0be2015c0ed87e9067a01f40fb8061008e049402887211422007c014803100be0fd46d789d10d2a40ec8028127081e3fac3c9801080a307dc2f880510d261b0435f8fa900b9018601b806080fb002c01b80c700da1fa4065803f00c217c400380470dba192438a80a301d9011e0748bfb008d01b601b800b01f21fa40658209000e00fc88886671b06040a030ccdb0025015e3f485ef006f002c096803680a714b4088404980e203e2023c66f0a0e08247e0403f8016025a009c013009100d643e8d950c2d004e005833d010a031c02380d701c2039403080350e5e1cc482a890f04aa3b1c0094035867a021406385eb006a2cd4197909104aa00fc03e80d2806b0bc401a803f87ae0fa44cd403585e2)) (q (ReplayFast.packedGroup 4 0x18c046803d12de181c02e80a90111001600180568003000c000807d009e015a000c0690006001402b8001152100163f4801900c9000e00b8005000e004c0018ab50006004404c8017182a1fa404b807d0c92032c10a801d1bfa343c38985e30246016200ec0690039006e3f48cde80271fa40ba80130216004200cc0f7007d005e3f480990006004403e8649000e006400d8215103200fc032801700bd006e3f4800700062ff460a8017181d00663f4800700062db45ad8b67002f00ec07b40038fd2000c03285fd0016026400c8097041201245fe8c83002d0066008800301321fa432780070196373c01c40038fd2004408580990c9e000c2ef800d0022006453c86010146371c04b8b3c8007004404c85df0c9e000c2938070802f1fa401a805b16b500460088098802b19a403e40118022001c03e8bc517921fa4021802e80231fa408e80110b2a01242fe82090062012c03e80270c9235b4003800d178a02b405380f680231fa400380cb00fa00440138649180200745e740118fd201f4008804f0bfa005401583c91752005c5e78e2d0fd21c4c0038bc5019601f432486f100622e045348bcd112e21ec43c83470eae1acc0374017800e2f142fe803100d62e045348bcd0e02070c00b82c3005a02d45c54017970201f4324803106e6) (q (ReplayFast.packedGroup 3 0x1f40b586490162340c00580dd00a633045fc809702162ae2002c03b0003001c000807d00a2000c00580f71a05000600a807d0c92004c0028011001a000400b800900321802004c07d0022192430086bd00de002434b87f322f6029415b809e803337f404b83e6802f001c00980f71a01000600a801101621c4c00080091a1d000600083bb041201246b64013802a004400d807d0c9202c4003816b1f8e028c0df8009012500363f4800c80171fa467140058fd2001401b80f7000e3402002c07d0c92004400a800b008a042c53c8077081a29740048abc8003004402f8001000a01f43f4806900ca192402780450216) (ReplayFast.packedGroup 0 0x800f000600146868011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34288 : (runProg 6 (evenMask 217) (s34288,get4 s34288 0) p34288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h10 h18 h28 h30 h44 h56 h64 h72 h74 h84 h90 h91 h107 h108 h110 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7646 u28 28),(R u1 Z3 1)⟩,⟨Z859,(R Z4791 u90 90),Z859,Z859⟩,⟨Z1777,(R Z5481 u91 91),Z1777,Z1777⟩,⟨(R Z2582 u18 18),Z6763,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z4977,Z1115,Z1115⟩,⟨Z1922,Z5666,Z1922,Z1922⟩,⟨Z2751,(R Z6918 u18 18),Z2751,Z2751⟩⟩,⟨⟨(R u10 Z446 10),(R Z4150 u84 84),(R u10 Z446 10),(R u10 Z446 10)⟩,⟨(R Z1363 u28 28),(R Z5138 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5840 u56 56) u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u57 Z3033 57),Z7243,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,Z4516,Z680,Z680⟩,⟨Z1641,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1641,Z1641⟩,⟨(R Z2347 u125 125),(R Z6394 u18 18),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7463,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,Z7707,(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4843,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u44 Z1823 44),Z5522,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2620,(R (R Z6796 u18 18) u28 28),Z2620,Z2620⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1953,Z5709,Z1953,Z1953⟩,⟨(R u62 Z2790 62),(R Z6961 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4276 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1472 u30 30),(R Z5173 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2128 121),Z6005,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z7307 u18 18),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4582,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R Z5361 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2428 107),Z6509,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,(R Z7514 u18 18),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3692,(R Z7752 u28 28),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1047,(R (R Z4891 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1845,(R (R Z5569 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2661 u123 123),Z6824,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3978 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1177,(R (R Z5057 u84 84) u90 90),Z1177,Z1177⟩,⟨(R u7 Z1986 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z7003,Z2864,Z2864⟩⟩,⟨⟨Z577,(R Z4340 u91 91),Z577,Z577⟩,⟨(R u126 Z1542 126),(R (R Z5244 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6189,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7338,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z773,(R (R Z4664 u56 56) u120 120),Z773,Z773⟩,⟨Z1717,(R Z5398 u90 90),Z1717,Z1717⟩,⟨(R u44 Z2459 44),Z6594,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3509,(R Z7559 u18 18),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z141,Z3754,Z7801,Z141⟩,⟨Z1076,(R Z4941 u90 90),Z1076,Z1076⟩,⟨Z1873,(R (R Z5614 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2700,Z6862,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z341 7),(R Z4060 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R Z5092 u84 84) u91 91),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u71 Z2022 71),Z5779,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z7202 u18 18),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z628,Z4452,Z628,Z628⟩,⟨(R u127 Z1589 127),(R (R Z5289 u56 56) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z6318,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩,⟨⟨Z803,(R Z4736 u91 91),Z803,Z803⟩,⟨Z1752,(R Z5444 u91 91),Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z6719,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z7596 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3610,Z7662,(R u1 Z9 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4803 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1790 u43 43),(R Z5488 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2590,Z6767,Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,Z4995,Z1121,Z1121⟩,⟨Z1928,Z5681,Z1928,Z1928⟩,⟨Z2761,(R Z6922 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u10 Z457 10),(R Z4191 u90 90),(R u10 Z457 10),(R u10 Z457 10)⟩,⟨Z1439,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1439,Z1439⟩,⟨Z2083,Z5848,Z2083,Z2083⟩,⟨Z3115,(R Z7252 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R Z4543 u56 56) u120 120),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1646,(R Z5336 u90 90),Z1646,Z1646⟩,⟨(R u62 Z2358 62),(R Z6411 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3415,Z7477,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7721,(R u65 Z29 65)⟩,⟨Z977,(R (R Z4856 u56 56) u120 120),Z977,Z977⟩,⟨(R u44 Z1827 44),Z5532,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2632,(R Z6801 u18 18),Z2632,Z2632⟩⟩,⟨⟨(R Z297 u72 72),Z3866,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u7 Z1148 7),(R (R Z5033 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1962,(R (R Z5714 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u126 Z2807 126),(R Z6972 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1485,(R Z5179 u84 84),Z1485,Z1485⟩,⟨(R u44 Z2147 44),Z6022,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 Z3208 126),(R Z7314 u18 18),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4636,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1680,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1680,Z1680⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6538 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3458,(R Z7520 u18 18),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R Z7757 u28 28),(R u65 Z67 65)⟩,⟨Z1054,(R (R Z4905 u84 84) u90 90),Z1054,Z1054⟩,⟨Z1851,(R (R Z5581 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2666,Z6838,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R Z3992 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1187,(R Z5065 u84 84),Z1187,Z1187⟩,⟨(R u7 Z1993 7),Z5761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2869 127),Z7024,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4348 u91 91),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1554,Z5261,Z1554,Z1554⟩,⟨(R u44 Z2253 44),Z6229,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3306 126),Z7347,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z781,(R (R Z4684 u56 56) u120 120),Z781,Z781⟩,⟨Z1729,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1729,Z1729⟩,⟨(R Z2478 u64 64),Z6626,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3517,(R Z7578 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z164,Z3762,Z7810,Z164⟩,⟨Z1092,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1092,Z1092⟩,⟨Z1895,(R (R Z5635 u56 56) u120 120),Z1895,Z1895⟩,⟨(R (R Z2715 u84 84) u120 120),Z6869,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z387,Z4072,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5098 u84 84) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,Z5817,Z2032,Z2032⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z635,Z4464,Z635,Z635⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨Z2316,Z6338,Z2316,Z2316⟩,⟨Z3357,(R Z7398 u18 18),Z3357,Z3357⟩⟩,⟨⟨(R Z809 u72 72),(R (R Z4748 u56 56) u120 120),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1757,(R Z5452 u91 91),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6730,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z7607,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7675,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4816,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),(R Z5492 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2602,Z6773,Z2602,Z2602⟩⟩,⟨⟨Z267,Z3833,Z267,Z267⟩,⟨Z1126,Z5002,Z1126,Z1126⟩,⟨Z1937,Z5691,Z1937,Z1937⟩,⟨(R Z2769 u125 125),Z6931,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z4242 u56 56) u120 120),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5152 u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5860 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3123 u108 108),Z7281,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),Z4563,(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1652,(R Z5345 u90 90),Z1652,Z1652⟩,⟨(R u62 Z2365 62),Z6427,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3424,(R Z7494 u18 18),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R Z7736 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z994 u18 18) u28 28),Z4864,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1831,Z5543,Z1831,Z1831⟩,⟨Z2640,(R Z6808 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1971 u110 110),(R (R Z5729 u56 56) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2821 u120 120),Z6986,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u44 (R u10 Z550 10) 44),(R Z4320 u91 91),(R u44 (R u10 Z550 10) 44),(R u44 (R u10 Z550 10) 44)⟩,⟨(R Z1496 u125 125),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z6042,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R u127 Z3247 127),Z7324,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5377 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),(R Z6547 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3472,(R Z7533 u18 18),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,Z7770,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1062,(R Z4915 u84 84),Z1062,Z1062⟩,⟨Z1860,Z5593,Z1860,Z1860⟩,⟨Z2674,(R Z6847 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z332 71),Z4012,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1199,Z1199⟩,⟨(R u71 Z2007 71),Z5766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R Z7174 u18 18),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z599,(R (R (R Z4360 u56 56) u91 91) u120 120),Z599,Z599⟩,⟨Z1565,Z5266,Z1565,Z1565⟩,⟨(R u44 Z2257 44),Z6270,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3321,(R Z7355 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z785,(R (R Z4711 u56 56) u120 120),Z785,Z785⟩,⟨Z1738,(R Z5413 u90 90),Z1738,Z1738⟩,⟨Z2500,Z6666,Z2500,Z2500⟩,⟨Z3524,Z7587,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3778,Z7821,(R Z189 u72 72)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z4956 u91 91),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z1903,(R (R Z5647 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2719,Z6876,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z405 1),Z4092,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R Z5109 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2053 u56 56),Z5824,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7227,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z649,Z4492,Z649,Z649⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5307 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2332,(R (R Z6363 u18 18) u28 28),Z2332,Z2332⟩,⟨Z3375,Z7417,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),(R Z4768 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5462 u91 91),Z1761,Z1761⟩,⟨(R u121 Z2544 121),Z6751,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7618,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7692 u28 28),(R u65 Z19 65)⟩,⟨Z940,Z4838,Z940,Z940⟩,⟨Z1819,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1819,Z1819⟩,⟨Z2612,Z6787,Z2612,Z2612⟩⟩,⟨⟨Z271,Z3841,Z271,Z271⟩,⟨(R u7 Z1132 7),Z5013,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1945,(R (R Z5699 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u62 Z2777 62),(R Z6948 u18 18),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z496,(R (R Z4256 u90 90) u91 91),Z496,Z496⟩,⟨Z1461,(R Z5165 u84 84),Z1461,Z1461⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5970,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3181 62),(R Z7297 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4576,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,(R Z5353 u90 90),Z1658,Z1658⟩,⟨Z2403,Z6470,Z2403,Z2403⟩,⟨Z3430,(R Z7506 u18 18),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3677,(R Z7743 u28 28),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1028,(R (R Z4880 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u44 Z1835 44),Z5560,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2649,Z6813,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z310 7),Z3879,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R (R Z5048 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u110 110),(R (R Z5735 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6994 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u10 Z557 10),(R Z4328 u91 91),(R u10 Z557 10),(R u10 Z557 10)⟩,⟨(R u126 Z1530 126),(R Z5206 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2228 107),Z6055,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7332,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4659,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5391 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2443 127),(R Z6563 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3501,(R Z7552 u18 18),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,Z7784,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,Z4929,Z1072,Z1072⟩,⟨Z1867,Z5601,Z1867,Z1867⟩,⟨Z2682,Z6857,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4038 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R Z5081 u84 84) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u71 Z2016 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R Z7178 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,(R (R Z4412 u56 56) u120 120),Z620,Z620⟩,⟨Z1581,Z5273,Z1581,Z1581⟩,⟨(R u44 Z2261 44),(R Z6294 u18 18),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3326,Z7375,Z3326,Z3326⟩⟩,⟨⟨Z791,(R (R Z4723 u56 56) u120 120),Z791,Z791⟩,⟨Z1746,(R Z5427 u91 91),Z1746,Z1746⟩,⟨(R Z2504 u110 110),Z6710,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3533,(R Z7591 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z194,Z3789,Z194,Z194⟩,⟨Z1107,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1107,Z1107⟩,⟨Z1914,Z5656,Z1914,Z1914⟩,⟨Z2740,Z6905,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4111 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1355,Z1355⟩,⟨Z2058,Z5833,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7233,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z654,(R (R Z4502 u56 56) u120 120),Z654,Z654⟩,⟨Z1637,(R (R Z5316 u90 90) u91 91),Z1637,Z1637⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6377 u18 18),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3382,(R Z7447 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),Z4780,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5468 u91 91),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6756,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z7626,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R Z7650 u28 28),(R u1 Z5 1)⟩,⟨Z897,(R Z4792 u90 90),Z897,Z897⟩,⟨(R Z1787 u43 43),(R Z5483 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2584 u18 18),Z6764,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3809,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z4984,Z1116,Z1116⟩,⟨Z1923,Z5667,Z1923,Z1923⟩,⟨Z2755,Z6919,Z2755,Z2755⟩⟩,⟨⟨(R u10 Z452 10),(R Z4162 u84 84),(R u10 Z452 10),(R u10 Z452 10)⟩,⟨(R Z1364 u28 28),(R Z5140 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5844 u56 56) u120 120),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3071,Z7246,Z3071,Z3071⟩⟩,⟨⟨Z681,Z4527,Z681,Z681⟩,⟨Z1642,(R Z5329 u90 90),Z1642,Z1642⟩,⟨(R u62 Z2351 62),(R Z6395 u18 18),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,Z7465,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,Z7712,(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4845,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1824,Z5525,Z1824,Z1824⟩,⟨Z2621,(R Z6798 u18 18),Z2621,Z2621⟩⟩,⟨⟨(R Z294 u72 72),Z3861,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u7 Z1143 7),Z5019,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,Z5710,Z1954,Z1954⟩,⟨(R u62 Z2792 62),Z6965,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4283 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1474,(R Z5174 u84 84),Z1474,Z1474⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨(R u126 Z3203 126),(R Z7308 u18 18),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4623,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5363 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,Z6510,Z2429,Z2429⟩,⟨Z3447,(R Z7515 u18 18),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R Z7753 u28 28),(R u65 Z62 65)⟩,⟨Z1049,(R (R Z4895 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1847,Z5570,Z1847,Z1847⟩,⟨(R Z2663 u123 123),(R Z6829 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z325 71),Z3984,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5058 u84 84) u91 91),Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R (R Z5747 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2865 127),Z7010,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z578,(R Z4342 u91 91),Z578,Z578⟩,⟨(R u126 Z1546 126),(R (R Z5255 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6191,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7340,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨Z1723,(R Z5399 u90 90),Z1723,Z1723⟩,⟨(R u44 Z2461 44),Z6602,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3510,(R Z7568 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z155,Z3756,Z7803,Z155⟩,⟨Z1079,(R Z4942 u90 90),Z1079,Z1079⟩,⟨Z1879,Z5615,Z1879,Z1879⟩,⟨Z2706,Z6863,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z342 7),(R Z4063 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5095 u84 84) u91 91),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2023 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z7204 u18 18),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z629,(R (R Z4458 u56 56) u120 120),Z629,Z629⟩,⟨(R u127 Z1594 127),Z5292,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u44 Z2268 44),Z6325,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3352,Z7386,Z3352,Z3352⟩⟩,⟨⟨(R Z805 u72 72),Z4743,(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1754,(R Z5447 u91 91),Z1754,Z1754⟩,⟨(R u57 Z2518 57),Z6720,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7599,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3611,Z7665,(R u1 Z10 1)⟩,⟨(R Z913 u84 84),(R Z4806 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1793 107),(R Z5489 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2596,Z6768,Z2596,Z2596⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1123,Z4996,Z1123,Z1123⟩,⟨Z1931,(R (R Z5684 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2764,Z6923,Z2764,Z2764⟩⟩,⟨⟨(R u10 Z459 10),(R Z4195 u91 91),(R u10 Z459 10),(R u10 Z459 10)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5149 u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2089 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u108 108) u123 123),Z7259,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R (R Z4544 u56 56) u120 120),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨Z1649,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1649,Z1649⟩,⟨(R u62 Z2360 62),Z6418,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3417,Z7478,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7722,(R u65 Z30 65)⟩,⟨Z980,Z4860,Z980,Z980⟩,⟨Z1828,Z5534,Z1828,Z1828⟩,⟨Z2635,(R Z6804 u18 18),Z2635,Z2635⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R u7 Z1149 7),Z5036,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R u126 Z2815 126),Z6976,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z546,(R (R (R Z4303 u56 56) u90 90) u120 120),Z546,Z546⟩,⟨Z1487,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1487,Z1487⟩,⟨(R u44 (R u10 Z2149 10) 44),Z6037,(R u44 (R u10 Z2149 10) 44),(R u44 (R u10 Z2149 10) 44)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7320,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4638 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5374 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2434 107),(R Z6542 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,(R (R Z7522 u18 18) u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R Z7761 u28 28),(R u65 Z68 65)⟩,⟨Z1056,(R Z4910 u84 84),Z1056,Z1056⟩,⟨Z1854,(R (R Z5584 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2668,(R Z6841 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z3996,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R Z5066 u84 84),Z1193,Z1193⟩,⟨(R u7 Z1995 7),Z5762,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2874 u120 120),Z7025,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4356 u91 91),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1556,Z5262,Z1556,Z1556⟩,⟨(R u44 Z2254 44),Z6234,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3317,Z7348,Z3317,Z3317⟩⟩,⟨⟨Z782,(R (R Z4698 u56 56) u120 120),Z782,Z782⟩,⟨Z1734,(R Z5406 u90 90),Z1734,Z1734⟩,⟨Z2488,Z6646,Z2488,Z2488⟩,⟨Z3519,Z7580,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z165,Z3763,Z7811,Z165⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z4950 u90 90),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z1899,Z5636,Z1899,Z1899⟩,⟨(R Z2716 u84 84),Z6871,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4083,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,Z5819,Z2035,Z2035⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7219,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z644,Z4473,Z644,Z644⟩,⟨Z1614,Z5299,Z1614,Z1614⟩,⟨Z2318,Z6342,Z2318,Z2318⟩,⟨Z3359,(R Z7400 u18 18),Z3359,Z3359⟩⟩,⟨⟨Z811,(R Z4755 u84 84),Z811,Z811⟩,⟨Z1758,(R Z5454 u91 91),Z1758,Z1758⟩,⟨(R u121 Z2538 121),Z6748,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,Z7611,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,Z7676,(R u1 Z16 1)⟩,⟨Z917,Z4819,Z917,Z917⟩,⟨(R u107 Z1808 107),(R Z5494 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2607,Z6774,Z2607,Z2607⟩⟩,⟨⟨Z268,Z3835,Z268,Z268⟩,⟨Z1127,Z5005,Z1127,Z1127⟩,⟨Z1939,Z5693,Z1939,Z1939⟩,⟨(R Z2770 u125 125),Z6934,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u10 Z464 10),(R (R Z4243 u56 56) u120 120),(R u10 Z464 10),(R u10 Z464 10)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5153 u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u121 Z2115 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7282,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z705,Z4564,Z705,Z705⟩,⟨Z1654,(R Z5346 u90 90),Z1654,Z1654⟩,⟨(R u62 Z2367 62),Z6442,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3425,(R Z7495 u18 18),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7739 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z4865 u56 56) u120 120),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u44 Z1832 44),Z5544,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2642,Z6810,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z306 7),Z3876,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5042,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1972 u110 110),Z5732,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2825,Z6987,Z2825,Z2825⟩⟩,⟨⟨Z551,(R Z4322 u91 91),Z551,Z551⟩,⟨(R Z1497 u125 125),(R Z5197 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6046 u18 18),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u127 Z3257 127),Z7326,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4651,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6550 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3475,(R Z7539 u18 18),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,Z7774,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1064,Z1064⟩,⟨Z1863,(R (R Z5595 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2675,Z6848,Z2675,Z2675⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4022,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1203,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1203,Z1203⟩,⟨(R u71 Z2010 71),Z5768,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2942 57),Z7175,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z602,(R Z4364 u91 91),Z602,Z602⟩,⟨Z1574,Z5269,Z1574,Z1574⟩,⟨(R u44 Z2258 44),Z6271,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3322,(R Z7356 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z787,(R (R Z4712 u56 56) u120 120),Z787,Z787⟩,⟨Z1741,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1741,Z1741⟩,⟨(R (R Z2501 u108 108) u110 110),Z6678,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3525,(R Z7588 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3780,Z7822,(R (R Z190 u72 72) u84 84)⟩,⟨Z1103,(R Z4958 u91 91),Z1103,Z1103⟩,⟨Z1905,(R (R Z5650 u56 56) u120 120),Z1905,Z1905⟩,⟨Z2726,Z6877,Z2726,Z2726⟩⟩,⟨⟨(R u65 Z424 65),Z4096,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5111 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2054 u56 56),(R (R Z5825 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z651,Z4494,Z651,Z651⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5308,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2334,(R Z6366 u18 18),Z2334,Z2334⟩,⟨Z3376,Z7428,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),Z4771,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5465 u91 91),Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6752,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7620,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7695 u28 28),(R u65 Z20 65)⟩,⟨Z943,Z4839,Z943,Z943⟩,⟨(R u44 Z1820 44),(R Z5504 u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2613,(R Z6793 u18 18),Z2613,Z2613⟩⟩,⟨⟨Z272,Z3854,Z272,Z272⟩,⟨(R u7 Z1135 7),Z5014,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1948,Z5700,Z1948,Z1948⟩,⟨(R u62 Z2780 62),(R Z6953 u18 18),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z499,(R Z4263 u90 90),Z499,Z499⟩,⟨Z1464,(R Z5168 u84 84),Z1464,Z1464⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5974 u18 18),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3191 62),Z7298,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4578 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5356 u90 90),Z1659,Z1659⟩,⟨(R Z2423 u43 43),Z6471,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R Z7507 u18 18),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R Z7745 u28 28),(R u1 Z39 1)⟩,⟨Z1032,Z4883,Z1032,Z1032⟩,⟨(R u44 Z1836 44),Z5562,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2651,Z6818,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3881,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z5049,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨(R Z2851 u63 63),(R Z6995 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u44 (R u10 Z559 10) 44),(R Z4330 u91 91),(R u44 (R u10 Z559 10) 44),(R u44 (R u10 Z559 10) 44)⟩,⟨(R u126 Z1535 126),(R Z5215 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2230 107),Z6077,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7333 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4660,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5393 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6577,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3503,(R Z7554 u18 18),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,Z7785,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,Z4931,Z1073,Z1073⟩,⟨(R Z1868 u108 108),Z5610,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2686,Z6858,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z338 7),(R Z4051 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z5772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z7182,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z4432,Z621,Z621⟩,⟨Z1582,(R (R Z5274 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u44 Z2262 44),Z6298,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3333,Z7376,Z3333,Z3333⟩⟩,⟨⟨Z796,(R (R Z4724 u56 56) u120 120),Z796,Z796⟩,⟨Z1749,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1749,Z1749⟩,⟨(R (R Z2506 u108 108) u110 110),Z6714,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3534,(R Z7592 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3792,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z4964 u91 91),Z1108,Z1108⟩,⟨Z1919,(R (R Z5660 u56 56) u120 120),Z1919,Z1919⟩,⟨Z2741,Z6906,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4112 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5132 u84 84),Z1358,Z1358⟩,⟨Z2061,(R (R Z5835 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7237,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u10 Z657 10),(R (R Z4503 u56 56) u120 120),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1638,(R (R Z5317 u90 90) u91 91),Z1638,Z1638⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6378 u18 18),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3384,(R Z7451 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4781 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1766,(R Z5469 u91 91),Z1766,Z1766⟩,⟨Z2556,Z6758,Z2556,Z2556⟩,⟨Z3591,Z7632,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,Z7654,(R u1 Z6 1)⟩,⟨Z909,(R (R (R Z4796 u56 56) u90 90) u120 120),Z909,Z909⟩,⟨Z1788,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1788,Z1788⟩,⟨(R Z2585 u18 18),(R Z6765 u18 18),(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3818,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z4985,Z1118,Z1118⟩,⟨Z1924,(R (R Z5669 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2757,Z6920,Z2757,Z2757⟩⟩,⟨⟨(R u10 Z453 10),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u10 Z453 10),(R u10 Z453 10)⟩,⟨(R Z1365 u28 28),(R Z5141 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5845,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u44 Z3079 44),Z7247,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z686,Z4532,Z686,Z686⟩,⟨Z1643,(R Z5330 u90 90),Z1643,Z1643⟩,⟨(R u62 Z2354 62),(R Z6409 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3412,Z7468,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,Z7718,(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R (R Z4846 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1825,(R (R Z5529 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2623,(R Z6799 u18 18),Z2623,Z2623⟩⟩,⟨⟨(R Z295 u72 72),Z3862,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u7 Z1145 7),Z5029,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨(R u126 Z2803 126),Z6966,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4288 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1475,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1475,Z1475⟩,⟨(R u44 (R u10 Z2140 10) 44),Z6007,(R u44 (R u10 Z2140 10) 44),(R u44 (R u10 Z2140 10) 44)⟩,⟨(R u126 Z3204 126),(R Z7309 u18 18),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4624,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),(R Z5365 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u127 Z2430 127),Z6511,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3451,(R Z7516 u18 18),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R Z7754 u28 28),(R u65 Z64 65)⟩,⟨Z1051,(R (R Z4898 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1848,Z5573,Z1848,Z1848⟩,⟨(R Z2664 u123 123),Z6831,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3988 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,(R Z5059 u84 84),Z1183,Z1183⟩,⟨(R u7 Z1990 7),Z5748,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2866 127),Z7016,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z580,(R Z4343 u91 91),Z580,Z580⟩,⟨(R Z1547 u90 90),Z5258,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6209,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨(R u126 Z3302 126),Z7342,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z779,(R (R Z4682 u56 56) u120 120),Z779,Z779⟩,⟨Z1724,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1724,Z1724⟩,⟨Z2463,Z6618,Z2463,Z2463⟩,⟨Z3512,Z7572,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z162,Z3757,Z7806,Z162⟩,⟨Z1080,(R Z4944 u90 90),Z1080,Z1080⟩,⟨Z1893,(R (R Z5629 u56 56) u120 120),Z1893,Z1893⟩,⟨(R Z2713 u120 120),Z6864,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4064 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5096 u84 84) u91 91),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2030,(R (R Z5783 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z7209 u18 18),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z631,(R (R Z4459 u56 56) u120 120),Z631,Z631⟩,⟨(R u127 Z1595 127),Z5294,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2295,Z6327,Z2295,Z2295⟩,⟨Z3353,Z7387,Z3353,Z3353⟩⟩,⟨⟨(R Z806 u72 72),Z4746,(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1755,(R Z5449 u91 91),Z1755,Z1755⟩,⟨(R u57 Z2521 57),Z6725,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,Z7605,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7667,(R u1 Z11 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4809 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1796 107),(R Z5490 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2598,(R Z6769 u28 28),Z2598,Z2598⟩⟩,⟨⟨Z261,Z3825,Z261,Z261⟩,⟨Z1124,(R (R Z4999 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1933,Z5687,Z1933,Z1933⟩,⟨(R Z2766 u125 125),Z6925,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u10 Z460 10),Z4215,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5150 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2091 57),(R (R Z5854 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7278,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R Z702 u110 110),Z4560,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1650,(R Z5341 u90 90),Z1650,Z1650⟩,⟨(R u62 Z2362 62),Z6425,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3420,(R Z7490 u18 18),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7726,(R u65 Z31 65)⟩,⟨Z989,Z4861,Z989,Z989⟩,⟨(R u44 Z1829 44),Z5535,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2637,(R Z6805 u18 18),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z302 7),Z3873,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5037,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1966,Z5725,Z1966,Z1966⟩,⟨(R u126 Z2816 126),Z6981,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u10 Z547 10),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u10 Z547 10),(R u10 Z547 10)⟩,⟨Z1490,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1490,Z1490⟩,⟨(R u44 (R u10 Z2151 10) 44),Z6038,(R u44 (R u10 Z2151 10) 44),(R u44 (R u10 Z2151 10) 44)⟩,⟨(R u127 Z3245 127),Z7321,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4639 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5375 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2435 127),(R Z6545 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3470,(R (R Z7525 u18 18) u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R Z7766 u28 28),(R u65 Z71 65)⟩,⟨Z1058,(R Z4911 u84 84),Z1058,Z1058⟩,⟨Z1856,Z5588,Z1856,Z1856⟩,⟨Z2669,(R Z6842 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1194,(R Z5067 u84 84),Z1194,Z1194⟩,⟨(R u7 Z1996 7),Z5764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2938 57),Z7026,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R (R (R Z4358 u56 56) u91 91) u120 120),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1559,Z5264,Z1559,Z1559⟩,⟨(R u44 Z2255 44),Z6245,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3318,Z7352,Z3318,Z3318⟩⟩,⟨⟨Z783,(R (R Z4699 u56 56) u120 120),Z783,Z783⟩,⟨Z1735,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1735,Z1735⟩,⟨Z2489,Z6653,Z2489,Z2489⟩,⟨Z3521,Z7582,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z166,Z3775,Z7815,Z166⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z4952 u91 91),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z1900,(R (R Z5640 u56 56) u120 120),Z1900,Z1900⟩,⟨(R (R Z2717 u84 84) u120 120),Z6872,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4084,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R u57 Z1244 57),(R (R Z5100 u84 84) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2041,(R (R Z5820 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2965,Z7221,Z2965,Z2965⟩⟩,⟨⟨Z646,Z4474,Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5300 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2319,(R Z6359 u18 18),Z2319,Z2319⟩,⟨Z3372,(R Z7405 u18 18),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),(R Z4764 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,(R Z5457 u91 91),Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z6749,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z7612,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,Z7677,(R u1 Z17 1)⟩,⟨Z926,Z4834,Z926,Z926⟩,⟨Z1814,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1814,Z1814⟩,⟨Z2608,Z6778,Z2608,Z2608⟩⟩,⟨⟨Z269,Z3837,Z269,Z269⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨Z1940,(R (R Z5695 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2771 u125 125),Z6937,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u10 Z466 10),(R (R Z4244 u56 56) u120 120),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1447,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨(R u121 Z2117 121),(R (R Z5869 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7294,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4568,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1655,Z1655⟩,⟨(R u62 Z2368 62),Z6462,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3427,(R Z7499 u18 18),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z7741 u28 28),Z35⟩,⟨Z1023,Z4866,Z1023,Z1023⟩,⟨(R u44 Z1833 44),(R (R Z5548 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2645,Z6811,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z308 7),Z3877,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R Z5044 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u110 110),Z5733,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2848 u56 56),Z6991,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4324 u91 91),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1498 u125 125),(R Z5201 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z6047 u18 18),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7327,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4652,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2440 107),(R Z6558 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3498,(R Z7540 u18 18),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,Z7776,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R Z4919 u84 84),Z1067,Z1067⟩,⟨(R Z1865 u108 108),Z5596,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2680,Z6850,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),Z4030,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u56 56),(R (R Z5078 u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2012 71),Z5769,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),Z7176,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z609,Z4383,Z609,Z609⟩,⟨(R Z1577 u63 63),Z5270,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u44 Z2259 44),Z6274,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3323,(R Z7360 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z788,Z4716,Z788,Z788⟩,⟨Z1743,(R Z5421 u91 91),Z1743,Z1743⟩,⟨(R (R Z2502 u108 108) u110 110),Z6682,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3527,(R Z7589 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3783,Z7825,(R Z191 u84 84)⟩,⟨Z1105,(R Z4959 u91 91),Z1105,Z1105⟩,⟨Z1909,Z5653,Z1909,Z1909⟩,⟨Z2732,Z6901,Z2732,Z2732⟩⟩,⟨⟨(R u65 Z427 65),Z4104,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2055 u56 56),(R (R Z5829 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7230,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z652,Z4500,Z652,Z652⟩,⟨Z1634,(R (R Z5310 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2336,(R Z6370 u18 18),Z2336,Z2336⟩,⟨Z3378,Z7438,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),Z4774,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5466 u91 91),Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z7621,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3627,Z7699,(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4841,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1821,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1821,Z1821⟩,⟨Z2616,(R Z6794 u18 18),Z2616,Z2616⟩⟩,⟨⟨Z290,Z3858,Z290,Z290⟩,⟨(R u7 Z1137 7),Z5015,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1949,(R (R Z5702 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u62 Z2781 62),(R Z6954 u18 18),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z514,(R Z4271 u90 90),Z514,Z514⟩,⟨(R Z1469 u30 30),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5990 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7300,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4579 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5357 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2425 u63 63),(R Z6494 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3443,(R Z7509 u18 18),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3690,(R Z7747 u28 28),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1044,(R (R Z4886 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1837,(R (R Z5563 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2652,Z6821,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3934,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5051 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z5739,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2862 127),(R Z6999 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u44 (R u10 Z561 10) 44),(R Z4331 u91 91),(R u44 (R u10 Z561 10) 44),(R u44 (R u10 Z561 10) 44)⟩,⟨(R u126 Z1536 126),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2233 107),Z6079,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7335,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z758,(R (R Z4662 u56 56) u120 120),Z758,Z758⟩,⟨Z1712,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1712,Z1712⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6578,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3505,(R Z7555 u18 18),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,Z7786,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,(R (R Z4934 u56 56) u120 120),Z1074,Z1074⟩,⟨(R Z1869 u108 108),Z5611,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2694,Z6860,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z339 7),(R Z4052 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5086 u84 84) u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u71 Z2019 71),Z5775,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),Z7187,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z623,Z4440,Z623,Z623⟩,⟨(R u127 Z1583 127),Z5275,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u44 (R Z2264 u43 43) 44),Z6306,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3339,Z7377,Z3339,Z3339⟩⟩,⟨⟨Z797,(R Z4733 u84 84),Z797,Z797⟩,⟨Z1750,(R Z5432 u91 91),Z1750,Z1750⟩,⟨Z2507,Z6715,Z2507,Z2507⟩,⟨Z3545,(R Z7594 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,Z4973,Z1113,Z1113⟩,⟨Z1920,Z5664,Z1920,Z1920⟩,⟨Z2744,Z6911,Z2744,Z2744⟩⟩,⟨⟨(R Z436 u74 74),Z4116,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1361,(R Z5134 u84 84),Z1361,Z1361⟩,⟨Z2067,Z5838,Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z7240,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u10 Z663 10),(R (R Z4504 u56 56) u120 120),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨Z1639,(R (R Z5320 u90 90) u91 91),Z1639,Z1639⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6379 u18 18),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3385,Z7455,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z854 65),Z4782,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1768,Z1768⟩,⟨Z2560,Z6759,Z2560,Z2560⟩,⟨Z3593,Z7637,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3609,Z7661,(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4800 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1789 u43 43),(R Z5486 u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2586 u18 18),Z6766,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3820,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z4988 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1925,Z5670,Z1925,Z1925⟩,⟨Z2758,Z6921,Z2758,Z2758⟩⟩,⟨⟨(R u10 Z456 10),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u10 Z456 10),(R u10 Z456 10)⟩,⟨(R Z1366 u28 28),(R Z5142 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5847 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7251 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z692,Z4540,Z692,Z692⟩,⟨Z1644,(R Z5333 u90 90),Z1644,Z1644⟩,⟨(R u62 Z2356 62),(R Z6410 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3413,Z7474,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7720,(R u65 Z28 65)⟩,⟨Z976,Z4847,Z976,Z976⟩,⟨(R u44 Z1826 44),Z5530,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2630,(R Z6800 u18 18),Z2630,Z2630⟩⟩,⟨⟨(R Z296 u72 72),Z3864,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u7 Z1146 7),Z5030,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,Z5713,Z1960,Z1960⟩,⟨(R u126 Z2806 126),Z6971,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4294 u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1484,(R Z5178 u84 84),Z1484,Z1484⟩,⟨(R u10 Z2145 10),Z6010,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u126 Z3206 126),(R Z7311 u18 18),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4628,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),(R Z5366 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2432 107),Z6526,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3456,(R Z7517 u18 18),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R Z7756 u28 28),(R u65 Z65 65)⟩,⟨Z1053,(R (R Z4901 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1850,(R (R Z5574 u56 56) u120 120),Z1850,Z1850⟩,⟨(R Z2665 u123 123),Z6833,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3990 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R Z5063 u84 84),Z1184,Z1184⟩,⟨(R u7 Z1992 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2868 127),Z7022,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z589,(R Z4344 u91 91),Z589,Z589⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨(R (R u107 Z2241 107) u123 123),Z6226,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u126 Z3303 126),Z7345,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z780,(R (R Z4683 u56 56) u120 120),Z780,Z780⟩,⟨Z1726,(R Z5401 u90 90),Z1726,Z1726⟩,⟨(R u44 Z2472 44),Z6622,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3515,Z7573,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z163,Z3759,Z7809,Z163⟩,⟨Z1086,(R Z4945 u90 90),Z1086,Z1086⟩,⟨Z1894,Z5632,Z1894,Z1894⟩,⟨(R (R Z2714 u84 84) u120 120),Z6867,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5097 u84 84) u91 91),Z1235,Z1235⟩,⟨Z2031,(R (R Z5786 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u121 Z2962 121),Z7216,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z632,(R (R Z4460 u56 56) u120 120),Z632,Z632⟩,⟨(R Z1600 u91 91),(R (R Z5295 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2310,Z6330,Z2310,Z2310⟩,⟨Z3355,Z7391,Z3355,Z3355⟩⟩,⟨⟨(R Z808 u72 72),Z4747,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1756,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1756,Z1756⟩,⟨(R u57 Z2522 57),Z6726,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,Z7606,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7673,(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4810 u56 56) u91 91) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1797,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1797,Z1797⟩,⟨Z2599,Z6771,Z2599,Z2599⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨Z1125,Z5000,Z1125,Z1125⟩,⟨Z1934,(R (R Z5690 u56 56) u120 120),Z1934,Z1934⟩,⟨(R Z2767 u125 125),Z6926,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u10 Z461 10),Z4227,(R u10 Z461 10),(R u10 Z461 10)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5151 u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u57 Z2100 57),(R (R Z5857 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7280,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),Z4562,(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1651,(R Z5342 u90 90),Z1651,Z1651⟩,⟨(R u62 Z2364 62),Z6426,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3422,(R (R Z7491 u18 18) u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7735 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z992 u18 18) u28 28),Z4862,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1830,(R (R Z5539 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2638,Z6807,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z304 7),Z3874,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1969,Z5726,Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z6984,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u10 Z548 10),(R Z4308 u90 90),(R u10 Z548 10),(R u10 Z548 10)⟩,⟨(R Z1495 u125 125),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6039,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u127 Z3246 127),(R Z7322 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4640 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5376 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2437 127),(R Z6546 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3471,(R (R Z7529 u18 18) u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3732,(R Z7768 u28 28),(R Z87 u74 74)⟩,⟨Z1060,(R Z4914 u84 84),Z1060,Z1060⟩,⟨Z1857,Z5591,Z1857,Z1857⟩,⟨Z2670,(R Z6846 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z331 71),Z4010,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,(R Z5069 u84 84),Z1196,Z1196⟩,⟨(R u7 Z1997 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z7173,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R (R (R Z4359 u56 56) u91 91) u120 120),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1564,(R (R Z5265 u56 56) u120 120),Z1564,Z1564⟩,⟨(R u44 Z2256 44),Z6269,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3319,(R Z7353 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z784,(R (R Z4700 u56 56) u120 120),Z784,Z784⟩,⟨Z1736,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1736,Z1736⟩,⟨Z2490,Z6655,Z2490,Z2490⟩,⟨Z3522,Z7583,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3776,Z7817,(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z4955 u91 91),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z1902,(R (R Z5644 u56 56) u120 120),Z1902,Z1902⟩,⟨(R (R Z2718 u84 84) u120 120),Z6873,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4091,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5104 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z5821,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7222,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z647,Z4486,Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5304 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2320,(R (R Z6362 u18 18) u28 28),Z2320,Z2320⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1760,Z1760⟩,⟨(R u121 Z2542 121),(R Z6750 u18 18),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,Z7613,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7691 u28 28),(R u1 Z18 1)⟩,⟨Z938,(R (R Z4835 u56 56) u120 120),Z938,Z938⟩,⟨Z1818,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1818,Z1818⟩,⟨Z2611,(R Z6779 u18 18),Z2611,Z2611⟩⟩,⟨⟨Z270,Z3839,Z270,Z270⟩,⟨Z1129,(R (R Z5009 u56 56) u120 120),Z1129,Z1129⟩,⟨Z1943,Z5696,Z1943,Z1943⟩,⟨Z2772,Z6940,Z2772,Z2772⟩⟩,⟨⟨Z493,Z4248,Z493,Z493⟩,⟨Z1459,(R Z5155 u84 84),Z1459,Z1459⟩,⟨(R u121 Z2119 121),Z5947,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7295,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4570,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R Z5352 u90 90),Z1656,Z1656⟩,⟨Z2401,Z6469,Z2401,Z2401⟩,⟨Z3428,(R Z7500 u18 18),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R Z7742 u28 28),(R u1 Z36 1)⟩,⟨Z1024,Z4879,Z1024,Z1024⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨Z2646,Z6812,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z309 7),Z3878,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z5045,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u110 110),Z5734,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6993 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4327 u91 91),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1499 u125 125),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2226 107),Z6051,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7331,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5390 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2441 127),(R Z6562 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3500,(R Z7546 u18 18),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,Z7782,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z4926,Z1070,Z1070⟩,⟨(R Z1866 u108 108),Z5598,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2681,Z6856,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z336 7),Z4036,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),(R (R Z5080 u84 84) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2013 71),Z5770,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z7177,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,(R (R Z4411 u56 56) u120 120),Z615,Z615⟩,⟨(R Z1578 u63 63),Z5271,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u44 Z2260 44),Z6286,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3325,Z7364,Z3325,Z3325⟩⟩,⟨⟨Z790,(R (R Z4722 u56 56) u120 120),Z790,Z790⟩,⟨Z1744,(R Z5424 u91 91),Z1744,Z1744⟩,⟨(R (R Z2503 u108 108) u110 110),Z6702,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3531,(R Z7590 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3784,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1106,(R Z4960 u91 91),Z1106,Z1106⟩,⟨Z1911,Z5655,Z1911,Z1911⟩,⟨Z2735,Z6904,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z4108,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z5123 u84 84),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2057,(R (R Z5832 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7232,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u10 Z653 10),(R (R Z4501 u56 56) u120 120),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨Z1635,(R (R Z5313 u90 90) u91 91),Z1635,Z1635⟩,⟨Z2339,(R Z6374 u18 18),Z2339,Z2339⟩,⟨Z3380,(R Z7445 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),Z4777,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R Z5467 u91 91),Z1764,Z1764⟩,⟨(R u121 Z2550 121),(R Z6754 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,Z7622,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7706,(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z4842,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R (R Z5518 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2619,(R Z6795 u18 18),Z2619,Z2619⟩⟩,⟨⟨Z291,Z3859,Z291,Z291⟩,⟨(R u7 Z1139 7),Z5017,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,(R (R Z5705 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z6960,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4275 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1470 u30 30),(R Z5172 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2126 121),Z5998,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z7301,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4580 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6502,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3445,(R (R Z7512 u18 18) u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R Z7748 u28 28),(R u1 Z42 1)⟩,⟨Z1046,Z4887,Z1046,Z1046⟩,⟨(R u44 Z1838 44),Z5566,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2660 u123 123),Z6823,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z317 7),Z3976,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,(R Z7000 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u44 Z564 44),(R Z4332 u91 91),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u126 Z1541 126),(R Z5220 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6178 u18 18),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7337,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z770,(R (R Z4663 u56 56) u120 120),Z770,Z770⟩,⟨Z1714,(R Z5397 u90 90),Z1714,Z1714⟩,⟨Z2454,Z6579,Z2454,Z2454⟩,⟨Z3506,(R Z7556 u18 18),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,Z7798,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,(R Z4939 u90 90),Z1075,Z1075⟩,⟨Z1871,Z5613,Z1871,Z1871⟩,⟨Z2695,Z6861,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z340 7),(R Z4059 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5091 u84 84) u91 91),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2021 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),Z7196,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,Z4444,Z625,Z625⟩,⟨(R u127 Z1588 127),Z5285,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u44 (R Z2266 u43 43) 44),(R Z6310 u28 28),(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3341,Z7383,Z3341,Z3341⟩⟩,⟨⟨Z800,Z4734,Z800,Z800⟩,⟨Z1751,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1751,Z1751⟩,⟨(R u57 Z2509 57),(R Z6717 u18 18),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R Z7595 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z4976 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1921,Z5665,Z1921,Z1921⟩,⟨Z2749,Z6917,Z2749,Z2749⟩⟩,⟨⟨(R u10 Z441 10),(R Z4140 u84 84),(R u10 Z441 10),(R u10 Z441 10)⟩,⟨(R Z1362 u28 28),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2078 u72 72),Z5839,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z3022 57),Z7242,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4515,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1640,(R (R Z5322 u90 90) u91 91),Z1640,Z1640⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6382 u18 18),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3386,Z7462,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z856 65),(R Z4789 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R Z5471 u91 91),Z1771,Z1771⟩,⟨Z2581,Z6762,Z2581,Z2581⟩,⟨Z3595,(R Z7643 u28 28),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34288 ok34288)
