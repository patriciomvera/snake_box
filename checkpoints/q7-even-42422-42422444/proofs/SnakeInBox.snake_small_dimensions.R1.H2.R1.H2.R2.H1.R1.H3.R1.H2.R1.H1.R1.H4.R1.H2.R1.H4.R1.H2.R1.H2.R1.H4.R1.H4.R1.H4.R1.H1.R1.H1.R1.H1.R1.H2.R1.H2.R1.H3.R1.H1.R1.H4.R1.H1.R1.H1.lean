import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s38025 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211615) (lf 882802295396925482) (lf 90117)) (node (lf 126456052433063) (lf 136351656640566) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333810761) (lf 9150593976835685220424) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 5460866824533992112136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 12885426183) (lf 999906875724726340) (lf 1155211)) (node (lf 106114751783085) (lf 15436071014) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 138001058430984) (lf 6375989323) (lf 6375989323)) (node (lf 7449944145) (lf 936849886690279432) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801122309) (lf 1117002668079775816) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224227823600260169882) (lf 1116998268757737524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728711) (lf 134701986873376) (lf 1728711) (lf 1728711)) (node (lf 1941693) (lf 6051252713483388846100) (lf 1941693) (lf 1941693))) (node (node (lf 1318945) (lf 7527172385566955733016) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1008906380545622070) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 134703463399494) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 828753601639006240) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3441003) (lf 104465416519742) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 119859653066816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936859236700815496) (lf 1008918473831350348) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121032805) (lf 7674539163777948139528) (lf 8121032805) (lf 8121032805))) (node (node (lf 647185) (lf 16643981323) (lf 1071984262045827160) (lf 647185)) (node (lf 12550824099) (lf 819749697295401004) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 1103472078054785036) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8781532959386884407304) (lf 2023651) (lf 2023651))) (node (node (lf 1499283) (lf 126453166194790) (lf 1499283) (lf 1499283)) (node (lf 96111964126363120197550110) (lf 119853881704500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12691900407449987481672) (lf 134701986906148) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079192) (lf 954846692342661144) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840311491) (lf 9150449853951027707962) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 134703463465030) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 882802294994272292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 936856486981271620) (lf 9463472261)) (node (lf 130304007577771) (lf 116561923440716) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043708269824413548682) (lf 1035944470984310868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108541542600) (lf 8781388844198808289288) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 102263909990452) (lf 1187857) (lf 1187857)) (node (lf 12416639155) (lf 8412697176895033917484) (lf 12416639155) (lf 12416639155)) (node (lf 8265082710607389065360) (lf 1103472078591655956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147447) (lf 8560289124092278980616) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349909) (lf 119856968712216) (lf 101715631349909) (lf 101715631349909)) (node (lf 21475369022) (lf 8264979114614571089974) (lf 21475369022) (lf 21475369022)) (node (lf 122610245001371) (lf 138000521805862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 1071957876316946452) (lf 3162383) (lf 3162383))) (node (node (lf 15235113123) (lf 109962706092076) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 981886980462428218) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425509) (lf 1130525565012131902) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473729) (lf 101166882275366) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899020805) (lf 10200743943) (lf 891817185730150462) (lf 4899020805)) (node (lf 4228243499) (lf 125358956118106) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 125352782151780) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 7453250292487068925960) (lf 8523735147) (lf 8523735147))) (node (node (lf 14027202705) (lf 918836587893719098) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261784) (lf 100062672109620) (lf 136352328261784) (lf 136352328261784)) (node (lf 1744981) (lf 138000521707546) (lf 1744981) (lf 1744981)) (node (lf 141303956185273) (lf 8781316788803793485836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846491) (lf 1008889885857579032) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 8412616117599299239990) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 105785658228184424664121374) (lf 138000521838634) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 828750302701420570) (lf 3326235) (lf 3326235))) (node (node (lf 125355399856260) (lf 15033172020) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 8265123235300205346880) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 138002265997386) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155655) (lf 3342687) (lf 1044936280029069354) (lf 155655)) (node (lf 7046750217) (lf 112162668904506) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485861384) (lf 1035937872572366920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076843046387410583718) (lf 6124985639985762959368) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 13690830859) (lf 8560199086184591867974) (lf 1155085)) (node (lf 97318457409680) (lf 819749693805723692) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449862223) (lf 1130514566271811592) (lf 7449862223) (lf 7449862223)) (node (lf 24696914000) (lf 1071957875511640072) (lf 24696914000) (lf 24696914000))) (node (node (lf 83572884127876) (lf 1026940571136852058) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565801365676) (lf 981894675969933364) (lf 105565801365676) (lf 105565801365676)) (node (lf 2023623) (lf 1130507970812559392) (lf 2023623) (lf 2023623)) (node (lf 1720444884563640382) (lf 7453205263087864905748) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10625612834976808763408) (lf 9150485864056349065240) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 46734412161093) (lf 1035927978309894198) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 134704134488144) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326251) (lf 1044936279357980704) (lf 3326251) (lf 3326251)))) (node (node (node (lf 873787397950750852) (lf 3309935) (lf 936856486444400708) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 12885770304) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 9150611993433217990732) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 828750301493461000) (lf 8121032805) (lf 8121032805))) (node (node (lf 81605370723245044590002182) (lf 864785695783780396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856916) (lf 7527109346167288709164) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510223437) (lf 134701986709516) (lf 6510223437) (lf 6510223437)) (node (lf 2056403) (lf 8560181037701221892104) (lf 2056403) (lf 2056403))) (node (node (lf 18143619751945) (lf 136348770959466) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405495) (lf 1035951066443415604) (lf 106115691405495) (lf 106115691405495)) (node (lf 103972048137830297449857048) (lf 1103489671851704356) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3482023) (lf 747678907909849108) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 8486511163792654336024) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 8486403096093294919738) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 134704134553680) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 96768029818916) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 1071965575314260038) (lf 10000375941)) (node (lf 97318390243469) (lf 126457528238156) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982089117834) (lf 1008926170412744794) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076801067) (lf 7010510420318724866056) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731785) (lf 125351036878859) (lf 2214731785) (lf 2214731785)) (node (lf 12282388647) (lf 9150611975841031946284) (lf 12282388647) (lf 12282388647)) (node (lf 1008921229187940496) (lf 138000521658388) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 10201415704) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 9150422830154240180278) (lf 106115691389105) (lf 106115691389105)) (node (lf 1126021967331803290) (lf 1130511269750145062) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 7453367392674450538516) (lf 3293455) (lf 3293455))) (node (node (lf 3557138469) (lf 123156845821996) (lf 3557138469) (lf 3557138469)) (node (lf 12027736542807803314182) (lf 1008908579568877626) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474179749) (lf 138001863344196) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 936845490657034278) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760533807327459983364) (lf 837753102903230488) (lf 8781695118660283990078) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 14630764634) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 101166882029576) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570207763) (lf 1035930178205564986) (lf 5570207763) (lf 5570207763)) (node (lf 1414164371814629418) (lf 954865381221548084) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5973385285) (lf 1130511268944838682) (lf 5973385285) (lf 5973385285)) (node (lf 1121531563521933496) (lf 792724803277864972) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596059) (lf 7379517368183718068248) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 1130512369530224682) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 828753601236353050) (lf 3277089) (lf 3277089))) (node (node (lf 6912532515) (lf 16643981364) (lf 6912532515) (lf 6912532515)) (node (lf 48933703852103) (lf 8486529200181396406336) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643271) (lf 1103503968455868496) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 882796792335859750) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 8781559999676346351658) (lf 548899)) (node (lf 162734700527624) (lf 125356808634426) (lf 162734700527624) (lf 162734700527624)) (node (lf 128107132035271) (lf 1117002667207360584) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274597) (lf 7305577260705321746440) (lf 7047274597) (lf 7047274597))) (node (node (lf 95117487743109) (lf 14630871130) (lf 8781587036667273412678) (lf 95117487743109)) (node (lf 1466419) (lf 981879282806980652) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 1130525561388253192) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 855758701897170952) (lf 679987) (lf 679987))) (node (node (lf 116558232961156) (lf 119856096591962) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211759) (lf 1008918473160097844) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287332377) (lf 1103496268653133856) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018049) (lf 6125057704176870785044) (lf 17249018049) (lf 17249018049))) (node (node (lf 123705863954585) (lf 8412634115505134338072) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926090784102505085681668) (lf 7379562422871689527354) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709957996704) (lf 138003608895582) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522861) (lf 8191237162221244547104) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 1044949474571255888) (lf 2483101701)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 8412724220483030745172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 860233) (lf 792723703497785352) (lf 860233) (lf 860233))) (node (node (lf 1695889) (lf 1026915279751708679) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 8412580083304722071596) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 1130507969470382092) (lf 114912858317001) (lf 114912858317001)) (node (lf 1728691) (lf 8560199052099731406856) (lf 1728691) (lf 1728691))) (node (node (lf 1261056275853246472) (lf 94568200896536) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911309487) (lf 1117018059967332404) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376087579) (lf 1103496268921569316) (lf 6376087579) (lf 6376087579)) (node (lf 3211529) (lf 101166882127892) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1026904286380720152) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 918836585679126586) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 134705074077790) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 891813892295540772) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 1044949475108126800) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 119860995244116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 1035947769519194202) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545428901930) (lf 7674593206973476683784) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715085) (lf 9329164340) (lf 10805715085) (lf 10805715085)) (node (lf 106115288719513) (lf 864791188308672564) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698586323) (lf 134700107235348) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404368998033136959498) (lf 7822194189957278826520) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557171377) (lf 8043645207327418089526) (lf 106115557171377) (lf 106115557171377)) (node (lf 745557) (lf 134701315194918) (lf 745557) (lf 745557)) (node (lf 3227925) (lf 7674755343157132083220) (lf 3227925) (lf 3227925))) (node (node (lf 6778429477) (lf 11543756844) (lf 6778429477) (lf 6778429477)) (node (lf 13490512067) (lf 102263037968442) (lf 13490512067) (lf 13490512067)) (node (lf 9003074083391570215076) (lf 1130514570432561222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 855785095410728998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 109960827576452) (lf 425991) (lf 8781541999571487998020) (lf 109960827576452)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (node (lf 1062962225558880396) (lf 1103469878763061256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438324303) (lf 936845488643768328) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 102263910547514) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559979) (lf 102261695397940) (lf 105016045559979) (lf 105016045559979)) (node (lf 12544182333624451366932) (lf 137999044771866) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105595) (lf 96766419206156) (lf 2105595) (lf 2105595))) (node (node (lf 12819112095) (lf 9150404799263056248856) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 954863183674900534) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 1130525563669954602) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 1044936278955327514) (lf 3260711) (lf 3260711))) (node (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 105561572851776) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 134705073340504) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277139) (lf 891803991590617126) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 114361558761552) (lf 1335429)) (node (lf 58827831894059) (lf 12483280954) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455598217) (lf 8265123241897275113548) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032807) (lf 6051225685288554807304) (lf 8121032807) (lf 8121032807))) (node (node (lf 918813498284261508) (lf 15301959780) (lf 8781695125257353756746) (lf 918813498284261508)) (node (lf 3959873587) (lf 94566456131628) (lf 3959873587) (lf 3959873587)) (node (lf 14966972615) (lf 1103463281961631756) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 7674728314962298044424) (lf 2007267) (lf 2007267))) (node (node (lf 1302681) (lf 1035953267949748324) (lf 1302681) (lf 1302681)) (node (lf 69823350956063) (lf 1035944469373550644) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526963769417) (lf 1130525562998865952) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 7305649324896429572116) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454617) (lf 8412670144302153367576) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342723) (lf 8265006138411358617658) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 138004682637422) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 891817192172601406) (lf 4630618117)) (node (lf 164929764409356) (lf 126457259802696) (lf 164929764409356) (lf 164929764409356)) (node (lf 113813212455107) (lf 8486529211176512684116) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835915977) (lf 7305649318299359805448) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433759) (lf 1116987273641295879) (lf 1433759) (lf 1433759)) (node (lf 1396180759832092722) (lf 8265096202707324796972) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 114912724066449) (lf 1130517865075179532) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007253) (lf 8781587002582412951560) (lf 2007253) (lf 2007253))) (node (node (lf 10805780617) (lf 105563317338136) (lf 10805780617) (lf 10805780617)) (node (lf 864796144299262110) (lf 7379535399074901999670) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909905947) (lf 1103509463061299236) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 1044931880506163220) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 11543150636) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 954865384040333370) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603336999258325028) (lf 1130511271360757822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3441023) (lf 7305793463174249873470) (lf 319495)) (node (lf 8707709974640019669132) (lf 14227947604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448781) (lf 123153758896224) (lf 5436448781) (lf 5436448781)) (node (lf 15906480301) (lf 792727002032717832) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 100064887291958) (lf 11879456905) (lf 11879456905)) (node (lf 105565532897432) (lf 981884780365135924) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728707) (lf 1130491477735243802) (lf 1728707) (lf 1728707)) (node (lf 206716307161192) (lf 7674512144379207122956) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 837756402512576650) (lf 9150359763266782461976) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197695665) (lf 864791191127326774) (lf 141300197695665) (lf 141300197695665)) (node (lf 696397) (lf 1130531060959739942) (lf 696397) (lf 696397)) (node (lf 3162395) (lf 8781587009179482718228) (lf 3162395) (lf 3162395))) (node (node (lf 125905692565637) (lf 13422362676) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 918839884214009920) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 1103509465343000646) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 936849888703545382) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 12214951990) (lf 936856480538820676) (lf 106507)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 1130496974085505032) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 855785093397463048) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013756563) (lf 1116998270033264704) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 1008911876090232884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1098995421161226388) (lf 1103472079396962336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105581) (lf 855760900920426508) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 837753100688637976) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 981884782781349942) (lf 15235326147) (lf 15235326147)) (node (lf 6510338129) (lf 16845832368) (lf 6510338129) (lf 6510338129)) (node (lf 3424553) (lf 8560226083593100328986) (lf 3424553) (lf 3424553))) (node (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 9150539933640156676168) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 1103509466953613406) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227993) (lf 8560226090190170095654) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 891809494651682858) (lf 155653)) (node (lf 1035927981531652258) (lf 12214845494) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 8486529204579442917448) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266394310) (lf 792710509358055432) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269899) (lf 12885426187) (lf 1044942872669519940) (lf 1269899)) (node (lf 106114751766673) (lf 16643981418) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 1130507969201946632) (lf 7449731147) (lf 7449731147)) (node (lf 202317522337872) (lf 101164197281800) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10182981044251920580612) (lf 1035940073810214988) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559227) (lf 105561572507700) (lf 12953559227) (lf 12953559227)) (node (lf 16577716423) (lf 138000521756704) (lf 16577716423) (lf 16577716423)) (node (lf 1153058959936815292) (lf 6125039689778361270292) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 35736342700049) (lf 7822320290746845429784) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 6510288929) (lf 138001998282822) (lf 6510288929) (lf 6510288929)) (node (lf 3244331) (lf 96767761383456) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3457387) (lf 999903582692819006) (lf 1335443)) (node (lf 102815948431523) (lf 123158187999296) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560226109437932765320) (lf 9150593979034708475980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258185) (lf 8559982879317617229832) (lf 7047258185) (lf 7047258185))) (node (node (lf 385035) (lf 16644137080) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 819749698637578284) (lf 12550824083) (lf 12550824083)) (node (lf 5436465225) (lf 1130493675819008012) (lf 5436465225) (lf 5436465225)) (node (lf 2023635) (lf 7453376393276635529224) (lf 2023635) (lf 2023635))) (node (node (lf 1499295) (lf 1117019160754192486) (lf 1499295) (lf 1499295)) (node (lf 96114251527134608856825886) (lf 1117012562409111604) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12691792317210304249880) (lf 138000521789476) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079184) (lf 981868288764755992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182403) (lf 7822320309438543102010) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 138001998348358) (lf 15504023779) (lf 15504023779)) (node (lf 3473719) (lf 891809494249029668) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 1044942878038360132) (lf 10000343173)) (node (lf 95119232770189) (lf 119860458373196) (lf 95119232770189) (lf 95119232770189)) (node (lf 927853687049044106) (lf 1117009263874359380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425608) (lf 6272640657369000624136) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1140957193) (lf 105557411659787) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 8486484153190006341676) (lf 105015777091751) (lf 105015777091751)) (node (lf 941365585509941392) (lf 1130493676355878932) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094446217) (lf 123155503644696) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028256) (lf 8412553067204515938358) (lf 175926223028256) (lf 175926223028256)) (node (lf 120410684874907) (lf 134702523793446) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 7674701299961603538964) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 112161729380396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 981886981804605498) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 1130531062570352702) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 855780697364217894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1677860873) (lf 10200743947) (lf 8191246185913173721150) (lf 1677860873)) (node (lf 7449468971) (lf 126458467762266) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323589) (lf 1117019159479009382) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 765686709349597192) (lf 7449960527) (lf 7449960527))) (node (node (lf 7674638256168252833928) (lf 981886982677020730) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 100064014286900) (lf 1531963) (lf 1531963)) (node (lf 5704933445) (lf 134702523695130) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315284712) (lf 693631314334793740) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4228128799) (lf 1026904284635496472) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 900819989488533558) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12913288357932668928030) (lf 138001058709546) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178785) (lf 720660608680460314) (lf 3178785) (lf 3178785))) (node (node (lf 1026915284114751620) (lf 15301640244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 981890280339488832) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 1130525565817438282) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244363) (lf 8191210143922015158310) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 8781505956480817807402) (lf 548875)) (node (lf 7046733833) (lf 116560715481146) (lf 7046733833) (lf 7046733833)) (node (lf 114912455614661) (lf 9150620998433449492552) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 792714907404632072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 14227767307) (lf 8781560015069509140550) (lf 9887652990688889487364)) (node (lf 864788446912544912) (lf 864785690750517292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448523) (lf 1130517864806744072) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7231979435594699227144) (lf 974947) (lf 974947))) (node (node (lf 954846693886673028) (lf 1035947770391609434) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 1008916274136809524) (lf 1564735) (lf 1564735)) (node (lf 135254830104774) (lf 1130511269347491872) (lf 135254830104774) (lf 135254830104774)) (node (lf 1720444884563509310) (lf 7674566191972782178324) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10625756950164884619280) (lf 900803496814116888) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530505183301) (lf 1116992771199942710) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 138002669371472) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 855771896036704288) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3342703) (lf 107763951403076) (lf 1089541)) (node (lf 837765199746654346) (lf 136352327729216) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979623499) (lf 9150621000632472748108) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047258185) (lf 720650713075810312) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187979) (lf 900814492802809900) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 8043618180232095678508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510223433) (lf 138000521592844) (lf 6510223433) (lf 6510223433)) (node (lf 2056371) (lf 8781541966586139164680) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233365) (lf 8456585227) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691405487) (lf 1117015860944044084) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794139) (lf 1103490771363348516) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 8781397857995132813332) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 9150593950447406153752) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 900822188511789114) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 138002669437008) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 999895885306118180) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 936859785516154954) (lf 11074117765)) (node (lf 130304007577765) (lf 13691076684) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1008926171754922074) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 7231871349203642138632) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 125353654517812) (lf 5435957257) (lf 5435957257)) (node (lf 12819292327) (lf 1026915281496997932) (lf 12819292327) (lf 12819292327)) (node (lf 5704933395) (lf 134702523645972) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 6272559594774731063308) (lf 2040055) (lf 2040055))) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 7379562420672666271798) (lf 106115691389089) (lf 106115691389089)) (node (lf 1126020317460381850) (lf 1130512369261789222) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223))) (node (node (lf 3020201989) (lf 125355869110316) (lf 3020201989) (lf 3020201989)) (node (lf 12027736546106405347334) (lf 1026922978078392378) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307497435301) (lf 1130525565414785092) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227973) (lf 96768164036646) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110511187435657) (lf 83572212711448) (lf 7674737355146901635140) (lf 110511187435657)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027697860) (lf 1103463281693196296) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735087) (lf 855780695350951944) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220755) (lf 102261695397895) (lf 1220755) (lf 1220755)) (node (lf 1414164371814629402) (lf 1008908577555300404) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973385237) (lf 1130512368456482842) (lf 5973385237) (lf 5973385237)) (node (lf 1153058410180968632) (lf 828753600296828940) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6375858207) (lf 7822239225953552613400) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 8265096208204882935862) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 1130514568553513002) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 96767358730266) (lf 3162407) (lf 3162407))) (node (node (lf 3691372583) (lf 1032244) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874311) (lf 1026926275271098432) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 1130525566220091472) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 8781532975879558823974) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 107764488994884) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 8265096220299510841420) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 7674512142180183867400) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 15033171979) (lf 1044943972181147718) (lf 112711552868493)) (node (lf 3691421747) (lf 1008900880973856812) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 1103509461182251016) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 8781505937789120135176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558434312324) (lf 1026943869671735392) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356211743) (lf 112158642372660) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426865737) (lf 1130517866417356832) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 792723704303091732) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454623) (lf 8486421091800106762264) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 7527136375461634375738) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668512) (lf 134705745100904) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375413) (lf 891800693055733792) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 127555160834136) (lf 4630585349)) (node (lf 24741897609229) (lf 119860189937736) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 8486511196778003169364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 828752500516749320) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 864785693569187884) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085573325) (lf 1130511268005314572) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056518695862450) (lf 936823495189987336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 10200973336) (lf 10805780629) (lf 10805780629)) (node (lf 7084410014100092207262) (lf 125352782102580) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6107586635) (lf 1130517866685792292) (lf 6107586635) (lf 6107586635)) (node (lf 3227913) (lf 882802293920530452) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1035911485635477528) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 918836587021303866) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339076) (lf 138003608961118) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211583) (lf 936849888569327652) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 127555697705048) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 123159530176596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996997) (lf 1117012562409242714) (lf 5167996997) (lf 5167996997)) (node (lf 1630361895557480490) (lf 747672310840082440) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 864791193341919286) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 900819985864507444) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295916739) (lf 1103509461987557396) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 7231790286609372577804) (lf 2023607) (lf 2023607))) (node (node (lf 10404369013426501148682) (lf 8264916047727113371672) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115557171361) (lf 8265006136212335362102) (lf 106115557171361) (lf 106115557171361)) (node (lf 745549) (lf 137999850078246) (lf 745549) (lf 745549)) (node (lf 3277077) (lf 936830092259754004) (lf 3277077) (lf 3277077))) (node (node (lf 6778298373) (lf 12214255668) (lf 6778298373) (lf 6778298373)) (node (lf 127007083520195) (lf 1116994970625966138) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074085041038983332) (lf 1130517868967493702) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 882806693175001126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109961364447364) (lf 425995) (lf 7674755369545411149892) (lf 109961364447364)) (node (lf 11745452199) (lf 15033417824) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027648652) (lf 1130491476527284232) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 110621361574202983892762670) (lf 96766150770696) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1269907) (lf 1026926277485690944) (lf 1269907) (lf 1269907)) (node (lf 105015911276699) (lf 1116994970222805044) (lf 105015911276699) (lf 105015911276699)) (node (lf 117112149942421) (lf 1130525562596212762) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 1044931879969292300) (lf 2056429) (lf 2056429))) (node (node (lf 14966595743) (lf 8043618169236979400728) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 9150539923744552026166) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708908190) (lf 1130531061228175402) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 855768597501820954) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120685952352403462) (lf 112162400469046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1116998269160849472) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288199) (lf 138003608223832) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391829) (lf 8560199068592405823526) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 12349472856) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 109964048269376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595131529) (lf 9150566957436944203852) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274569) (lf 6125012661583527231496) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 1044949469739286608) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 6863008545114027376684) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 1130484879725854732) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 882780299661443080) (lf 2007251) (lf 2007251))) (node (node (lf 1499289) (lf 125353654567012) (lf 1499289) (lf 1499289)) (node (lf 69823216705591) (lf 116555346772020) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287234073) (lf 1103509462792863776) (lf 53332287234073) (lf 53332287234073)) (node (lf 3252619) (lf 7674584206371291693076) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454609) (lf 8486457120597125791768) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853827) (lf 8412580091001303466042) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 134702926594110) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8781397866791225835556) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 936853188446388286) (lf 2483200005)) (node (lf 164929764360204) (lf 13422641224) (lf 164929764360204) (lf 164929764360204)) (node (lf 120410416455883) (lf 9150611997831264501844) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835899593) (lf 7453223270889304653832) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 1695903) (lf 1695903)) (node (lf 1396180759362289702) (lf 8412670155297269645356) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123709085556881) (lf 1130525561656688652) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 999873890375893000) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 109961363914776) (lf 12416458905) (lf 12416458905)) (node (lf 864796144030826654) (lf 7527109351664846848054) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909840411) (lf 1130534359360454692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 1071953478270435348) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 8265123232001670463546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727093284) (lf 1130512370872401982) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375425) (lf 891802892078989348) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3473791) (lf 7674728344649111994430) (lf 581639)) (node (lf 8707709976289488437388) (lf 136353669906516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1035953265735155812) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307430383788) (lf 7010528434717234380808) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14026940553) (lf 864793387331960843) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261814) (lf 1008906378532012084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728659) (lf 1130493676758532122) (lf 1728659) (lf 1728659)) (node (lf 206716307161176) (lf 666609716570521612) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 981871590588432522) (lf 774702707247513624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197630113) (lf 9150449851752004452406) (lf 141300197630113) (lf 141300197630113)) (node (lf 1826911) (lf 1103512761730449446) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 999880487445659668) (lf 3195163) (lf 3195163))) (node (node (lf 94569074278532) (lf 13690830900) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 918839885556187200) (lf 15503843527) (lf 15503843527)) (node (lf 57731273252903) (lf 1130531063107223622) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 101166210547750) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 12482723847) (lf 8191291225207982391364) (lf 221195)) (node (lf 16040452263) (lf 15301853284) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 134701986676744) (lf 6376005711) (lf 6376005711)) (node (lf 16040706222) (lf 882806691161735176) (lf 16040706222) (lf 16040706222))) (node (node (lf 14161240211) (lf 105562445430848) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 1026926274868150324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134154714382484) (lf 1130493677161185312) (lf 134154714382484) (lf 134154714382484)) (node (lf 2105533) (lf 7674737324360576057356) (lf 2105533) (lf 2105533))) (node (node (lf 1564831) (lf 7822284261949826400280) (lf 1564831) (lf 1564831)) (node (lf 13624729795) (lf 8412724203990356328502) (lf 13624729795) (lf 13624729795)) (node (lf 6510338081) (lf 138001461411902) (lf 6510338081) (lf 6510338081)) (node (lf 3457321) (lf 792723705108398112) (lf 3457321) (lf 3457321))) (node (node (lf 100067236438178) (lf 125356540198966) (lf 100067236438178) (lf 100067236438178)) (node (lf 57730333745221) (lf 954873080621727816) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 1130534363252768862) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 1071947978161979430) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 936845490925469738) (lf 286725)) (node (lf 2617548809) (lf 105565599039546) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874249) (lf 9150611991234194735176) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 630578720528236552) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1400971) (lf 12886040640) (lf 1071964470836396100) (lf 1400971)) (node (lf 864788446912544912) (lf 1032298) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 1130511267736879112) (lf 6375989319) (lf 6375989319)) (node (lf 24696963176) (lf 999900281473581064) (lf 24696963176) (lf 24696963176))) (node (node (lf 117108257235091) (lf 1008922874092453972) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685107373) (lf 918844280247222324) (lf 12685107373) (lf 12685107373)) (node (lf 1827015) (lf 134702523744288) (lf 1827015) (lf 1827015)) (node (lf 69826438225983) (lf 6272613642368306118676) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53330676293657) (lf 8265042148516679974936) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 1026920777712959542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510223393) (lf 134703731834954) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 1044931881311469600) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3539307) (lf 1044939578966605886) (lf 1597587)) (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (node (lf 1044945627757707400) (lf 8486529206778466173004) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 860261) (lf 6051252706886319079432) (lf 860261) (lf 860261))) (node (node (lf 385031) (lf 1032203) (lf 385031) (lf 385031)) (node (lf 837769598262853778) (lf 7084387488397454164012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750395977) (lf 1130494775330652172) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 7674737322161552801800) (lf 2023603) (lf 2023603))) (node (node (lf 100066162573458) (lf 126452293746699) (lf 100066162573458) (lf 100066162573458)) (node (lf 96114251527134608588390430) (lf 119855223881780) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12691900403601361141784) (lf 134702523777060) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3416479) (lf 7305658332095684329492) (lf 3416479) (lf 3416479))) (node (node (lf 8265006124671624741008) (lf 981868290106933272) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747322053) (lf 8043681238323460374586) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789635) (lf 134703731900490) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 909823892758544420) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 936857586492899398) (lf 11074084997)) (node (lf 130303739125901) (lf 123158993305676) (lf 130303739125901) (lf 130303739125901)) (node (lf 981897982156300426) (lf 116556689129556) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355080093896) (lf 792724803009429512) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731789) (lf 105562444922932) (lf 2214731789) (lf 2214731789)) (node (lf 12819308727) (lf 8412724198492798189612) (lf 12819308727) (lf 12819308727)) (node (lf 1008921229322190992) (lf 1103473178103300116) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800631) (lf 5903624713299868942348) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715631349897) (lf 125354526933016) (lf 101715631349897) (lf 101715631349897)) (node (lf 21475368992) (lf 8486340043499488362550) (lf 21475368992) (lf 21475368992)) (node (lf 1126021967331868874) (lf 138001058676774) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244303) (lf 855765298966937620) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 8412724206189379584058) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307766132933) (lf 1130534361105285182) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 882802295128490022) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899086345) (lf 10201686040) (lf 936853182003937342) (lf 4899086345)) (node (lf 4228243495) (lf 14630600794) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 1117019159881777254) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 8191120055436793167880) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 1008908580441292858) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 864793387331960884) (lf 34638576050203) (lf 34638576050203)) (node (lf 5704933397) (lf 138001058578458) (lf 5704933397) (lf 5704933397)) (node (lf 9445854497302812360888) (lf 720652912099065868) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375612447) (lf 83569997676568) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 8412634131997808754742) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12913288357382577569822) (lf 1130507971483648042) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211553) (lf 792723704705744922) (lf 3211553) (lf 3211553))) (node (node (lf 125355869642884) (lf 15435874356) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 1008911876761583680) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 1130531063375659082) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293515) (lf 7305793449980110340134) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 7674728333653995716650) (lf 286739)) (node (lf 162734700544036) (lf 119859250413626) (lf 162734700544036) (lf 162734700544036)) (node (lf 128106595147973) (lf 1035937873914544200) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870067985174806694) (lf 7010429355525432049672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 14228217940) (lf 936857580050448454) (lf 9887797105876965343236)) (node (lf 105564995960976) (lf 900814488306352172) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027448519) (lf 134699301928968) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 7305766411889671651336) (lf 974899) (lf 974899))) (node (node (lf 116558434312338) (lf 119856096428122) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356244535) (lf 1035937872303685684) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287332425) (lf 1130512368859136032) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884026638398) (lf 720657310145576980) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 87046201075363972919787536) (lf 7822338305145354944536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 100064014712886) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 16443113560) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440941) (lf 7674728328156437577760) (lf 3440941) (lf 3440941)))) (node (node (node (lf 872488965) (lf 3375473) (lf 1071965574777389126) (lf 872488965)) (node (lf 837764100167843978) (lf 12885934144) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829979639883) (lf 9150566961834990714964) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032777) (lf 6125057697579801018376) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 981879286095626284) (lf 1302673) (lf 1302673)) (node (lf 169328347742228) (lf 837764097147093036) (lf 169328347742228) (lf 169328347742228)) (node (lf 5436416017) (lf 134702523580428) (lf 5436416017) (lf 5436416017)) (node (lf 1859795) (lf 7674755336560062316552) (lf 1859795) (lf 1859795))) (node (node (lf 48929945329673) (lf 9329164394) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405471) (lf 123153758814260) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376087635) (lf 1130512369127571492) (lf 6376087635) (lf 6376087635)) (node (lf 3383707) (lf 792727002838024212) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 1008889887871205400) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 8265060181606887161914) (lf 125907571875973) (lf 125907571875973)) (node (lf 1035953273856082082) (lf 16443179096) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 1044931881579905060) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 1044946176573243466) (lf 13221601413)) (node (lf 103915728511117) (lf 136353133035596) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 9150612001129799385178) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098570) (lf 7305658325498614562824) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436088337) (lf 126453166161972) (lf 5436088337) (lf 5436088337)) (node (lf 16577388711) (lf 1116987274044571692) (lf 16577388711) (lf 16577388711)) (node (lf 12470404363979179180050) (lf 138001058529300) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16712130743) (lf 792714907673067532) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738707987) (lf 10201579544) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691323553) (lf 7527136373262611120182) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224371956382669815962) (lf 1130514568285077542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 882786896731209748) (lf 3178773) (lf 3178773))) (node (node (lf 6778363941) (lf 11543593004) (lf 6778363941) (lf 6778363941)) (node (lf 12027736546106338197510) (lf 1035930175990972474) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041039229124) (lf 1103509465208782916) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260741) (lf 999895885440335910) (lf 3260741) (lf 3260741)))) (node (node (node (lf 83572548509828) (lf 11543085067) (lf 891820484265033796) (lf 83572548509828)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (node (lf 936861435992506508) (lf 1130484879457419272) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438324327) (lf 882802293115224072) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 102263910383674) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814563866) (lf 1026922976333217844) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 48933972254741) (lf 1130514567479771162) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 101166882062348) (lf 2056411) (lf 2056411))) (node (node (lf 10805829787) (lf 8264961083723387158552) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 8412670160794827784246) (lf 5033730115) (lf 5033730115)) (node (lf 15101321423) (lf 1130517867088445482) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 936849887898239002) (lf 3211559) (lf 3211559))) (node (node (lf 6912598055) (lf 102266795671606) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 1026926276613275712) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726957799) (lf 1103509466014089296) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 7453376409769309945894) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 108864000622662) (lf 1138821)) (node (lf 58827831877675) (lf 12483117114) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595147913) (lf 9150539935839179931724) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498697) (lf 666607517547266056) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552835717) (lf 15033524320) (lf 8781695123058330501190) (lf 112711552835717)) (node (lf 3959857203) (lf 1026915279751774252) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 1130531058946473992) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 7305793433487435923464) (lf 2023669) (lf 2023669))) (node (node (lf 12282175635) (lf 1035951068926492768) (lf 12282175635) (lf 12282175635)) (node (lf 69823350956087) (lf 1008922871206674484) (lf 69823350956087) (lf 69823350956087)) (node (lf 48933972287513) (lf 134700912541728) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303889002688) (lf 828752501322055700) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 106113677861009) (lf 9150503878454858579992) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681115941660810297348) (lf 7822284280641524072506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564843680) (lf 138004279984232) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391797) (lf 909815091565248544) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 130853695766616) (lf 1409392645)) (node (lf 1351104630041640972) (lf 123158724870216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385855918090) (lf 9150593983432754987092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 7010501413119470108680) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 1433739) (lf 1433739)) (node (lf 1396149973036711974) (lf 9150449846254446313516) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 123709085573321) (lf 1130512367516958732) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040053) (lf 8191291192222633558024) (lf 2040053) (lf 2040053))) (node (node (lf 10268876937) (lf 100065759117336) (lf 10268876937) (lf 10268876937)) (node (lf 864796144299327662) (lf 126452293746740) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6107586587) (lf 134701180977188) (lf 6107586587) (lf 6107586587)) (node (lf 3260681) (lf 936845489449074708) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1116976278525526040) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8043735281518988918842) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339044) (lf 134705745166440) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 101166076330020) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 1044957171689521246) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 125358553464916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 119855224012890) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 8191102041038283653128) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 1035927979182309430) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297241) (lf 918834384642424884) (lf 136901614297241) (lf 136901614297241)) (node (lf 14295916691) (lf 1130531059751780372) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7305577262904345001996) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 8412490000317058220056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557105825) (lf 8412580088802280210486) (lf 106115557105825) (lf 106115557105825)) (node (lf 794709) (lf 1130525563401519142) (lf 794709) (lf 794709)) (node (lf 3326229) (lf 8191291198819703324692) (lf 3326229) (lf 3326229))) (node (node (lf 55528894341157) (lf 12482723892) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181639) (lf 900825485704495168) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 138001997561926) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 891813892429758502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 109961364504713) (lf 1138740) (lf 909834882774548548) (lf 109961364504713)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 1130493675550572552) (lf 1695823) (lf 1695823)) (node (lf 16040902862) (lf 999895883427069960) (lf 16040902862) (lf 16040902862))) (node (node (lf 1466515) (lf 1035933476740448320) (lf 1466515) (lf 1466515)) (node (lf 105015911211163) (lf 102263037575220) (lf 105015911211163) (lf 105015911211163)) (node (lf 134154714497220) (lf 1130531060154433562) (lf 134154714497220) (lf 134154714497220)) (node (lf 2056381) (lf 101164465717260) (lf 2056381) (lf 2056381))) (node (node (lf 1302683) (lf 8264979098121896673304) (lf 1302683) (lf 1302683)) (node (lf 13624713411) (lf 954863185017077814) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130534359763107882) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7674728324857902694426) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852101) (lf 8265096218100487585864) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288167) (lf 134705744511064) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178841) (lf 8781559997477323096102) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 127555698294888) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 112163071557696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 981896877409255500) (lf 128107132035209) (lf 128107132035209)) (node (lf 860263) (lf 6272586614173472079880) (lf 860263) (lf 860263))) (node (node (lf 918828891648401546) (lf 15436177510) (lf 8560289163674697580624) (lf 918828891648401546)) (node (lf 12282388643) (lf 7084369473998944649260) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 1130488178260787212) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 8191237149027105013768) (lf 2007219) (lf 2007219))) (node (node (lf 12282224787) (lf 1117018061242564708) (lf 12282224787) (lf 12282224787)) (node (lf 69823216705583) (lf 1117009263874179124) (lf 69823216705583) (lf 69823216705583)) (node (lf 66526963769369) (lf 1130534359092019232) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 738671708655091732) (lf 3260675) (lf 3260675))) (node (node (lf 864779649745617040) (lf 954846691000483864) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907571876035) (lf 8486367067296275890234) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 138001461477438) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 101166882258980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 104465953390654) (lf 4630683653)) (node (lf 97318390292645) (lf 136352864600136) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1026937271729553492) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 7674584199774221926408) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 1695919) (lf 1695919)) (node (lf 1396180759832092710) (lf 9150539918246993887276) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 123709085524113) (lf 1130534357749841932) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 1044909887320686600) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393353) (lf 112160387203096) (lf 12416393353) (lf 12416393353)) (node (lf 860289795624386718) (lf 7822257256844736544822) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245066955) (lf 1130496976098770982) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 101165002588180) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 102266124582956) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 8412697184591615311930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132963) (lf 1130514569895690302) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408193) (lf 936838888352776228) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3539327) (lf 882809986475393086) (lf 1122313)) (node (lf 1433647) (lf 14228111444) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 9150621013826612281444) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 7231889363602151653384) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 864793392365174842) (lf 11879587985) (lf 11879587985)) (node (lf 136351858475160) (lf 1026920777309929524) (lf 136351858475160) (lf 136351858475160)) (node (lf 14698569923) (lf 1130494776270176282) (lf 14698569923) (lf 14698569923)) (node (lf 206716307046488) (lf 8191020978444014092300) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8043618172539877081226) (lf 900803493190074392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7121298999747529801888) (lf 7822320307239519846454) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69825498701915) (lf 1130534359494672422) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 1071938082557329428) (lf 3244315) (lf 3244315))) (node (node (lf 125355869642914) (lf 14227767348) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177416278210) (lf 954868681233039424) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61029808136231) (lf 1130534361642156102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 999900283486847014) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 12482723851) (lf 8560226106682844512324) (lf 352267)) (node (lf 16040583343) (lf 15435907174) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 138000521560072) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 891813890416492552) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 954873077803057159) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1035933474257109044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967005383) (lf 1130494776672829472) (lf 14967005383) (lf 14967005383)) (node (lf 2007277) (lf 8781695091172493295628) (lf 2007277) (lf 2007277))) (node (node (lf 1826975) (lf 8486367048604578218008) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 8486511180285328752694) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 134703329181764) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522857) (lf 738678305724858400) (lf 3522857) (lf 3522857))) (node (node (lf 126455515504802) (lf 126456051843126) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933166948361) (lf 981894677043822664) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 1103512766159634536) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342681) (lf 101166882308138) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 96768432472106) (lf 548869)) (node (lf 7046750245) (lf 109963645616186) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745161) (lf 1026930674659786824) (lf 57730333745161) (lf 57730333745161)) (node (lf 8781695141208057757862) (lf 6051198663690790535176) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1663115) (lf 13422362635) (lf 8560289157077627813956) (lf 1663115)) (node (lf 105564995961004) (lf 16644030584) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449731143) (lf 1130512367248523272) (lf 7449731143) (lf 7449731143)) (node (lf 24696963152) (lf 1044936277747367944) (lf 24696963152) (lf 24696963152))) (node (node (lf 117108257235077) (lf 1008926172627337306) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559213) (lf 954873077803057204) (lf 12953559213) (lf 12953559213)) (node (lf 2023647) (lf 138001058627616) (lf 2023647) (lf 2023647)) (node (lf 1720444884563640414) (lf 7010483405318030360596) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 53330676293649) (lf 8412616101106624823320) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 1026920779055136822) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 138002266718282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 101165807894560) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3285391) (lf 891820490170613828) (lf 1597603)) (node (lf 6862972516324592599178) (lf 126456722931776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044949476249747592) (lf 1026932872340865100) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500738633) (lf 792721504474497032) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 1138814) (lf 647215) (lf 647215)) (node (lf 169328347856932) (lf 7379535393577343860780) (lf 169328347856932) (lf 169328347856932)) (node (lf 5436448841) (lf 1130496974353940492) (lf 5436448841) (lf 5436448841)) (node (lf 2056419) (lf 891787498916200456) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 126453166358630) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 1026943867054456884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12691900407449987383320) (lf 1130507971080994852) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453030032) (lf 8412724187497681911832) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907840344261) (lf 8265042167208377647162) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 936845490522816548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 1044943977549987910) (lf 13221568645)) (node (lf 103915728511141) (lf 125358016593996) (lf 103915728511141) (lf 103915728511141)) (node (lf 981896882577490058) (lf 1117009264277127252) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355080077512) (lf 828753600028393480) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5435957261) (lf 125351036878855) (lf 5435957261) (lf 5435957261)) (node (lf 12416639143) (lf 9150593961442522431532) (lf 12416639143) (lf 12416639143)) (node (lf 1008921229322158224) (lf 134701986775060) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 6051198665889813790732) (lf 7986798647) (lf 7986798647))) (node (node (lf 828750302635262088) (lf 126454038577176) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691421873) (lf 837769593363054646) (lf 106115691421873) (lf 106115691421873)) (node (lf 1126021967331868826) (lf 1130507971215212582) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260687) (lf 7305793440084505690132) (lf 3260687) (lf 3260687))) (node (node (lf 55528894275619) (lf 119858310889516) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1008908578226700346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 1130512371275055172) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178821) (lf 891809494383247398) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899151881) (lf 774702708119928856) (lf 8781650082664010203198) (lf 4899151881)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 136347898544234) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 8781415865796572561416) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 1026922978950807610) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 900822184887795764) (lf 32439015923739) (lf 32439015923739)) (node (lf 46734814781461) (lf 1130507970409906202) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 792723703766220812) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4228112411) (lf 1116976278525083672) (lf 4228112411) (lf 4228112411)) (node (lf 9445602263833815416992) (lf 918834387998048310) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321435) (lf 1130511270018580522) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 738675007189975066) (lf 3244321) (lf 3244321))) (node (node (lf 1368103) (lf 868404) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1008911878103760960) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777123) (lf 1130534361910591562) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342667) (lf 7674728331454972461094) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 882798991359115306) (lf 548883)) (node (lf 162734700544008) (lf 123157785346106) (lf 162734700544008) (lf 162734700544008)) (node (lf 110514274869385) (lf 109959619362888) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 7231790284410349322248) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 14630469643) (lf 8560226107782356140102) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 954857684640104492) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966989007) (lf 137997836812296) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7674701293364533772296) (lf 811059) (lf 811059))) (node (node (lf 954846693886673028) (lf 1117012563684425818) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 109959619084340) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769429) (lf 1130514567882424352) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 8191075026037589147668) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756967207516176400) (lf 8265060162915189489688) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 55531042086981) (lf 1116992771602710582) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668560) (lf 16845766744) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457325) (lf 882793493800976416) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 114361021169744) (lf 1409359877)) (node (lf 837765199679471754) (lf 112163608428616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979607107) (lf 981901275455766612) (lf 58829979607107) (lf 58829979607107)) (node (lf 991337) (lf 6272631650169745866760) (lf 991337) (lf 991337))) (node (node (lf 1433745) (lf 1008900883859898412) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 101553310987325458780586000) (lf 138001058463756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 909801897425715208) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 136348771008632) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691372719) (lf 1035953265466703924) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376087627) (lf 1130514568150859812) (lf 6376087627) (lf 6376087627)) (node (lf 3178761) (lf 7674611227969055965204) (lf 3178761) (lf 3178761))) (node (node (lf 2886000675) (lf 1026904285038542872) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 8486421110491804434490) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 16845832280) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 1071953479344177188) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 999913478834339920) (lf 11074183301)) (node (lf 130304007577741) (lf 13691240524) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448843) (lf 1035947768177016922) (lf 5436448843) (lf 5436448843)) (node (lf 1630363545429098538) (lf 7453232278088559411208) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 136348770959412) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 837769590141796404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 1130517865612050452) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 828743704692031500) (lf 2023655) (lf 2023655))) (node (node (lf 10404224882845061103626) (lf 774702702281457688) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 141300197744817) (lf 7822284278442500816950) (lf 141300197744817) (lf 141300197744817)) (node (lf 794715) (lf 1130517866820010022) (lf 794715) (lf 794715)) (node (lf 3195157) (lf 7674737328758622568468) (lf 3195157) (lf 3195157))) (node (node (lf 3557072901) (lf 136350985551916) (lf 3557072901) (lf 3557072901)) (node (lf 113812943986883) (lf 1035930177333149754) (lf 113812943986883) (lf 113812943986883)) (node (lf 9003074085041039229092) (lf 1130534361507938372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342661) (lf 1044931881714122790) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900803498022609028) (lf 11543863340) (lf 8560181070686570725444) (lf 900803498022609028)) (node (lf 12819243183) (lf 15033253984) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027697804) (lf 1130488177992351752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 61030076833839) (lf 891809492369981448) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 1116994971498381370) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 1035930175722176564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5704818709) (lf 1130517866014703642) (lf 5704818709) (lf 5704818709)) (node (lf 2056379) (lf 891809492638416908) (lf 2056379) (lf 2056379))) (node (node (lf 1319071) (lf 8412535036313332006936) (lf 1319071) (lf 1319071)) (node (lf 5570601027) (lf 8486457137089800208438) (lf 5570601027) (lf 5570601027)) (node (lf 15101321375) (lf 138000118513706) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 101165405241370) (lf 3227943) (lf 3227943))) (node (node (lf 6912663591) (lf 105565330604086) (lf 6912663591) (lf 6912663591)) (node (lf 57730333745223) (lf 1035933475868033088) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777095) (lf 1130534362313244752) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342673) (lf 7674737338654227218470) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 111063023878218) (lf 1204357)) (node (lf 32438747488291) (lf 136351925076026) (lf 32438747488291) (lf 32438747488291)) (node (lf 128107132035269) (lf 954875279644983372) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274597) (lf 8781316786604770230280) (lf 7047274597) (lf 7047274597))) (node (node (lf 774698310208405636) (lf 15301640203) (lf 8560226109981379395658) (lf 774698310208405636)) (node (lf 3557187603) (lf 1116987273641361452) (lf 3557187603) (lf 3557187603)) (node (lf 16040714443) (lf 1130534357481406472) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 7453367386077380771848) (lf 2056437) (lf 2056437))) (node (node (lf 1253523) (lf 123154631311456) (lf 1253523) (lf 1253523)) (node (lf 69823350956079) (lf 1026937269984591924) (lf 69823350956079) (lf 69823350956079)) (node (lf 66526426865689) (lf 1103503965234642976) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139))) (node (node (lf 123705863905425) (lf 8265096191712208519192) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681115943860034904068) (lf 8043645209526441345082) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140752589553824) (lf 134706147754094) (lf 140752589553824) (lf 140752589553824)) (node (lf 3424565) (lf 792724804888477732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 1071978768916922462) (lf 2483134469)) (node (lf 164929764409380) (lf 125357748158536) (lf 164929764409380) (lf 164929764409380)) (node (lf 99740291233317385788735498) (lf 1008922873220038740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608659657) (lf 7231862342004387381256) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695883) (lf 1035922481624170540) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 864785694911365164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556937) (lf 1130514566540247052) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007269) (lf 8560226073697495678984) (lf 2007269) (lf 2007269))) (node (node (lf 12416393365) (lf 102264782405656) (lf 12416393365) (lf 12416393365)) (node (lf 864796144299327646) (lf 8456585268) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6107521051) (lf 1130525563267301412) (lf 6107521051) (lf 6107521051)) (node (lf 3326217) (lf 96766956077076) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 83571340296216) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 9150539925943575281722) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134550210374361710628) (lf 138004682702958) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309887) (lf 1044936279626416164) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3408255) (lf 1071984267011932264) (lf 73735)) (node (lf 8707709976289488486540) (lf 126458065109076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 9150612004428334268512) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8781397851398063046664) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 1116992772475125814) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184537) (lf 954863182198259764) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794259) (lf 1130534358286712852) (lf 1794259) (lf 1794259)) (node (lf 1693419988264484952) (lf 7453151215494289850380) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120409073868947) (lf 8486276976612030644248) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 8486367065097252634678) (lf 106115288670369) (lf 106115288670369)) (node (lf 794701) (lf 1103509463195516966) (lf 794701) (lf 794701)) (node (lf 3424537) (lf 8560226080294565445652) (lf 3424537) (lf 3424537))) (node (node (lf 125905692565667) (lf 12885426228) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794375) (lf 900825487046672448) (lf 15503794375) (lf 15503794375)) (node (lf 61029942616135) (lf 1130525565549002822) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 909828290939273254) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 12214255627) (lf 8560199085085080240196) (lf 1138699)) (node (lf 16040452267) (lf 15301689444) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 1130494775062216712) (lf 5436465227) (lf 5436465227)) (node (lf 16040902830) (lf 1044931879700856840) (lf 16040902830) (lf 16040902830))) (node (node (lf 1728659) (lf 105562445267008) (lf 1728659) (lf 1728659)) (node (lf 102816351084699) (lf 900825483422728244) (lf 102816351084699) (lf 102816351084699)) (node (lf 134154714497172) (lf 1130534358689366042) (lf 134154714497172) (lf 134154714497172)) (node (lf 2105589) (lf 1044936278015803404) (lf 2105589) (lf 2105589))) (node (node (lf 12819095707) (lf 8486340027006813945880) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 8265123229802647207990) (lf 14161584323) (lf 14161584323)) (node (lf 6510338137) (lf 16443179184) (lf 6510338137) (lf 6510338137)) (node (lf 3408169) (lf 8560172040397571784730) (lf 3408169) (lf 3408169))) (node (node (lf 127005338427555) (lf 119858981978166) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729796874309) (lf 8412670170690432434248) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 138004682096728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211609) (lf 936839987864404006) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335435) (lf 3391851) (lf 130854233178222) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 116561118134336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1044949476249747652) (lf 8412724216084984234060) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032807) (lf 7231817306008113594376) (lf 8121032807) (lf 8121032807))) (node (node (lf 918828891447050372) (lf 868363) (lf 8781695128555888640080) (lf 918828891447050372)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 1130491476795719692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 8560172030501967134728) (lf 2056439) (lf 2056439))) (node (node (lf 1302675) (lf 125353654730852) (lf 1302675) (lf 1302675)) (node (lf 69823216672799) (lf 116556688949300) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526426767385) (lf 1130496975964553252) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293443) (lf 792724803814735892) (lf 3293443) (lf 3293443))) (node (node (lf 1008894837821472912) (lf 9150539907251877609496) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 864793390150582330) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806307) (lf 134703329247300) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 855780697230000164) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 1044939579503476798) (lf 4630814725)) (node (lf 97318390292621) (lf 13422805064) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982156300482) (lf 9150621005030519259220) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136355080093924) (lf 738665111585325064) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 927837191354318986) (lf 94567329153068) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 101717107957927) (lf 954857687458938924) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322191048) (lf 1130488178797658132) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 1071931485487562760) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954912905) (lf 116558433779736) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 8043618185729653817398) (lf 1581121) (lf 1581121)) (node (lf 122610245066907) (lf 134701986922534) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 1044936278552674324) (lf 3326221) (lf 3326221))) (node (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 8486484160886587736122) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425541) (lf 1130517868430622782) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 828755801064947750) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1140924421) (lf 1138695) (lf 7674737351848366751806) (lf 1140924421)) (node (lf 3154468903) (lf 123159932829786) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 1035953267077333092) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960551) (lf 7305676339897124077576) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027071633) (lf 900822189384204346) (lf 14027071633) (lf 14027071633)) (node (lf 1116998273120780440) (lf 1035927976698888244) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14698569875) (lf 1130496975293464602) (lf 14698569875) (lf 14698569875)) (node (lf 141303956300009) (lf 8559955859918876213260) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302559) (lf 954846689523826712) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 8265042165009354391606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12913153249393756454942) (lf 134701986955306) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 8781695095570539806740) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284114751620) (lf 14630469684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 954868682575216704) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1130517869235929162) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 1044936279760633894) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 12483387450) (lf 8781587035567761784900) (lf 614411)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214727) (lf 134702523547656) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 909828288926007304) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801155093) (lf 1008916274136809483) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224218816401005428890) (lf 105560230330420) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827027) (lf 1130496975696117792) (lf 1827027) (lf 1827027)) (node (lf 2007229) (lf 5903651739295679725588) (lf 2007229) (lf 2007229))) (node (node (lf 14966841503) (lf 864774698452910104) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 138001864065092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 792724804620042272) (lf 3162411) (lf 3162411))) (node (node (lf 126456052375714) (lf 12214681654) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259970569) (lf 981894678385999944) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 1130534363923857512) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162463) (lf 855780697632653354) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p38025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c34f86f10dcd48be14a82a8a1b70a541754b47867e1bbc9178b4721b548c61a48ce4a45f48bc186831b17e148be5c6830f16b144be1758341225e1e9a5a3c315168d48b614a82a6a45736f42418dc4a45305dc19e52278c2642ca912c17522dd488e14c831b05d5488606881d2a43f09f490ec4910cf5214e42a885322791d3e3a7884f0e61486e66f864b19d9454e05680d722a5486606b813900d943168628c6ea42f127433d5215892202fa909d20906794846377817b058a0cf2907c0cf039d483613e867aa4171bbc16b82d50669481e0bd9206a41302ec33d5207858a0492902c13d058a457c0365203852a449a900c15f19fe05848b78cdea3ff08748c2c0a9230a1e023bfc84d0efd47f6067806ca3f71bb48878ddf01b6104c03a51f98082451a8fbc6ed1ad6443c6b451ed8dda11148f6844b005a02328fac1af0bba07ca8f9c83f0edd1cce41f8732a3e31bb4644910f190d449e153912705d5376e2ec85dd1bb547be05d833ca3db1bb4043910f088a32d422f8dd2a3d70a9c8f4d13b0db1479e3ca82a6a3cb35342ee8dd0a3c7213c39d51e18dda337467685dd221e33aa8efcdd30a0a37aa8bac5b50d2645d440551dd8cbe31528edc76d23b3213c3c051d782c202a404691d58e82213439c41cf8102073a8e9c661150147463778bcf0cc22f328b9c48b22e5473e24184871ba11c8e3ed80a90e461d2a38dc71b239b1d1405451cb86d6472605483c70e8a471e41f87d4a38b1dcc40387d8a387016402d8d4aa38306a411751bf9b0646f62ee91bca2e702043769172a37b0dc41e651bb8bba0f1a8dcc023045d46de3768483090e46d66c3910f1b0546ce32583710a7610da8d8d10f1bad46a68d486f50de21bbc8d8836705960cd28d8c2790dde05c48b450e3808a438a8d7c06d0086011466151ad808601b28d5c087091602fa8d4c2790dde0b0c8b051a78dde45a6165833c952b01ec03e8cde83a702048b441cf8082025a0e5c1cb03a6073c54a51a5824e01b28b5c0a922d61cba8d1c279058607ea3afc8270ebd454637a86f10dde02b40689150a343102c1dd519f8dde0d248cec2c30669466e0209162a33318dc0f0476b909a1daa8cbc84f0eb546560bd8338a3271bd437986ef04ae096c0428275231d464612d918f836608ba8c6c84d0fa1462e23c805b02d246260548745230f1c6c3ea83c4a30b213c3a1518382e21bbc137834d067146063b1818aa2a71bd437886ef22a545fe3778339017e0cfc23a8189015245ac3b1517d8096025a8bdc0eb024945e6427874ea2ef104c285517590aa20e28b9c45f088943ce04390f28e431c843b95171808201b240fc85703cb214440f41dd83ba00640f2516f8dde1bb48b6c08301e605728b5c84d0e8145a60248096a2cf1bb4242848122cb37748878de6866f0cdc1378d98a2c704f40364337866e1bbc8b0c17b0679457e377915d815a02bc19e515b836207ea8acc1b103f9455e42d88338d0a1ca63948832a2ab156c2ca5153815e03648a8c3670671453e37986a70d2e011402385d0a29b429c36b514b8036009c0ed5149808e42f28a3c0cf00e1451637786ed2153020c0ae47a58d7a42a219bc2c51b6d0cd619b80b906691cb635c83a509e91cae39587a48e4b0bac3d387a90e5a1c943c988410f3e0a9c36c8207056d449e89387a6a2871ae437341bd837606f435951418d6a18e4371513fa25a44de89b8852a27b1af4385513b908644e642887948e4f211439387bf068144de39688410db544d636686b50e220b4c37351338d7a1b6a898c1b7005144be39687baa25b1b14385512b830a0d0a3cec8550f391e5e3cb83430e4e1efa894c853224f21543c9512585260aa2891c7270f420ae2890c8470f2d447e01180250b59447613a8226a23719541d7846a89931c1c341885310aa20b225fc4bf0162132288cc6c5062a0ada88bc1b50366441288ac2fb220a02140d982750451444e06c806ca22303bc08450cb86f6432a887c08709260dec224510d8266442e0758108985717a43594c25984a30a6308862118553096614861918491bae38786eaa213042401181e0a20f1c3c32342ff8dde0c1417f51058dde0bfa881c6cb0dd11ec642687b0a2030c1c38150ff816202ec0cf50fd8d9e0f7287dc49321f30f742f9c5e90be61aca87bc0b7005106de0da81b70d6543d60438c9121e7125422450f18d961b8a877c0d702de04e40ce50ed893a02fa875c7110dd543a636486e8a1cf035c0b78139033d439606b814500d91ffe42687fe834f04cc075810a8343069c05681a0a1c7107403850e18d6a1baa86fc58b21bb123c26350db8dde2f4286cc6470c821b2437386f10d65435e06c8070a1ab106c03850d381ba43461ab828ca19f12bc3e8884d0fd14336138867ca197021c2498440a1931bc42cb50c78b1a1c0a2c4c5890e054316644853b1921430e0b9819d033e1c4c38150b5810e0dd485a50c1891a102c85fc37307b942f606d841900e142ee0b9858b091e15ca85cc48d08260f7285bc0db083201ba85ac45b09161102859c6d90b6a42c6421880d90a22032857c6a90d3642b632c8702896b12d425e80bea1571af4304860d0c1e1974854c6d90e12429e42090a590aa214a833c0fb02b5418e36086da89ab134c26a80289fc7419c83185dd1fc5428e0dc82730405) (ReplayFast.packedGroup 6 0x34ea8b3d22519ee01ec0af805722ce02a43a1884f0eb602ec05986ed05ca053c0a9800f000614ec6f3910f088a11246ee844b06ea475c6e78cbd07ce45cc8c58deea3774a0c0bd817d244a1bb48dd8d551b8233cc94a8d7105ca499c2418487236346c46f15267a52a35c40d7922519e601ec0af80bb0166015c37680a90e861d14427883f0f021f54110864b1bc6443c2248dd706d20dd42ee92671b954a5605c80b30dde08bc944c1b3040a34da8ddd2892376350405c9293840a463a948d22519c146ee944922523763382944c489250648940af80bb0166015c376928916b233749488a9519be486c054864b221e11243a291e119d60da41ba883f19d21f549335291a44a4a3e91e820519b54a26244928302be015c03d80a90e8a20fc3ea91bb25121d1c41388050e82213439c817b017202cc37792910e0a4a3c29d8d6b045649341189277196d4a4603d80b901661bbc6b2822b249a08c493b8cb0a51f057c2b2528d8e0a14ec2b2528b8dda35946b587050a763142944c0bb017202cc02b86ed0dde10a4224802706d20dd41178d671a7a4a2c8fb51bb89124a0c0af805700f602a43a2883f0faa1d0c42787e10eb61d04426873902de05ec05d80b30dda1a9c34f9289221e1114224860d08960da48dd8375094245cc9469291251e47b2948c07b1a923294019808ca51f01ec02b85dd078e01841f391d719654a3602b8cfd1a1a342c945c5dd24cd46ee05980bb0dda05ec0b7848902be015c03d80a90e86213c3ad87e1251211241b4910f0e8a20fc3ea928b19fa344c68683ed23754a2e0be816f0de2165405986ed017605ec244815f00ae01ec0548743109e1d6c3f09289088a112c8878741109a1fa439c86ef25161c141728bcf179216048f685dd1a9d4a2e6df8dbb0b020fb4257528980f612240af92871b7a14ec93fc64b24fd4a1e37686ef0e0a0b942988bc2a5031bb437792811a114a163258bc0a50705bc0bd817d244a02e437686ef0192030c0658cd91a12346468e8d03193e344c926917319fe4a0668782e50c9614ec5e0527f886e49f60078150a4f7192c6b2483b90a220ec3494b97835e0b94118821a967f1bb43778b3f061a0c545e14b518dda1bbc5a88be306362e5a93cc0bb017219ea93bc02d011549d66ba923d1a7549ce33f8d98a4e309846bd526f817602e423f84831bae37ec936c6010cfd49ae3258de2a4d309a46ba526787ce0f1a932c5d503f9498e19f828ca4c302ec05c85f10cfd2de62449166967f1bb43778b79061e2cfa92fc0ad01720a3292ec33f173f08c41424b47968e2e7a3c3c8070f0d496e0978daea31f1bbc6918d61010a463a92cd25919ed48f60d9923ca4b30b946ba52578892361a3e5c83f0f9549560d98256a4a709ac69e525181d6481a927c7b90fb5493604086ef047e08aa925c2710cf549268ea80a8a48f012c12181b303b549163a180a8a48735841728d7aa33b1bbc8ce5241810a32fa91ec6ef010a08f411642c385860d8a8d1c1b1234548ee02b80c3011601a4919c7330e7948c6172821aa40b01f410d5203841a1dec42451e790a2479a8cac30f068145f637a86f30dde096c12c912f84d608ba65fc6ef24752d6691287248f5321443d44795815a0a32392cce10f2a32fc392804301b22cde09a806c8e4b31bc39292310e4a1e5465f8b5901d648f466e8205166d33c6069923298b303741464be58fde2bfe3dc873e8e4b1c94377826f23291c963ca8cbf0e4a1aac34f8ce715fe2bc41678cdd040a03ac09b8b3799b6013c0844aff99e21bc437780e101ba33bc66c85970b0e2f1c62c830f17c92bc6136828c8f2b3394392879505a21bbc4f38a29150a285414a830f225d26d604080d3049245f24bcc1990b2d259642287be8f2b1e5407e86970d5213dc3d347958f2a1c943778af1166e2bfc672830f058a339a3cacce50f2a2594670835719b204ac67847958f2a31bc4bc89b519b6074467080d900da453c53b49b58f2a31bc67280fd240a26d24bcc79518de339437789792482336c901830b136949060e889af19c2453c889523d99ca0b1c392523b837209cc11749b58dea1bc491d90e522260d8a3cac72519ca0b4c377923d136e25e44b289b50f2a2144421923f8c5e488a3cac2950e4a1e541538205058e337291ec12919b20d5c670523b81fa1a5c354805309f248e64f387a7929203fc52c47258f4e1c944ff831b150948ce1248288a24f09b40fd4b8d8f321dee41a877a97171a7c354850a970b209c3a34b598dea1bc409b813306c12b86138921c954309b48ad47258e4a1e9e3778a148e4b1c943d381c524062b823d3d2370dde48e439287a7170a05dc19e827516b20d2437a86f304a62b8455082950392449a5c2cb59069233823d3c72515c21c9414a82eb0f4e21543c98841170a48cc5c54b85971a1a5c35386f30d7a1b64153860f0c5207142e78b84a4471af436c4bf18b2e15ca392c72524462fc43cf522385321b1415c4bf190a21ea4911472585322fc463386c10e4a2cda902ccbf069633640948c6f008a48125f8c29924722fc437782eb0f4e21543c9923b1b3a33940bb833d04de35e291dc6970d520b5c59b89b7055203f407f84f7188948e691c8299225d48e65708295225d211642388448e931d240545237a44a339a91ad22519c91fce42887f2a467)) (q (ReplayFast.packedGroup 6 0x4b3a0a6d2570a7605340a5807b00ae1bb4242915125a21284248921f250236f4061802d010e1114224844b06d2023439e873b107e213c38c87430026085c05452d18a76495c37686f32582021c24b844508920da41ba847301124b3c12e827d23164a02967c53b25824b3624b867aa58336f413e92c0a2a3454424892c7241a35928a8ccb30dda1bcc9668087092e111496484491aca0dd413e921108e602fc0699150a59b35ac6de8275258348446d352578a761bbc172925724ca021465f8277045e06cc96492c0a597035412d52c98dde021413b822f004e1bb424b8448a58334ec6a6525785ca14ec0a5807b1966015c376848525924b0425080df09224b1c6b59257010e1114061802d017e112c046825d24914b0629d8cb30dda1bcc95f8087092e1114224802706d20dd423992c101a2462c05f82771ad94b26242853b00f6015c37692c3094212449638d6b19fe495c0438445019200b422591d704ba19ea963c491258b09dc33d52c38a7632cc37686f30dde4afc0438497088a1124013836906ea11cc04492c12316495c13b822ea31701ec06583ed23154b06377825d017e08bc0698d60a57f1bbc6b58085197e09dc953c22f1a9a06cc69dc2051a5d32ce05c80bb244a32cc06180cb1a76327467791730cf64a9a69dc16f1a754af665d91731bd54a5665e91731bdd4a066e08dbf196214ec94a52579ae2329c6b6853b22e635aa69dccb3019234ec6819257233e341a92bccb30192030c64f80cb1a2645cc69d924119fe49e468e928102fa3462659cd3b244a02ec05c86ed1966495c675910f24da4a9a92bc16f24ad49be1728154a4af05f469d924124de49e405c80bb19664acc19b826324ae4aa68cf8d62a4df49e469d8cb324de4aa49129241152a057c02b80a902f61d0c42787e10eb62a540af86ed02a6054400792bb05ca36ec6e2910f086e36f295dc747104e20146b28cff1ae235d438285610afe35ba935c70524d54ae63a580a8a56f37ec29d9164a55305f495452b5a48235a493692b0a5674acc13082631b7649b46e252b3a48235946b4926d1a154ac68fb84831ae946ce68591b2a55334ec659926f248249949128a9502be015c376817b25420b9413080a90e86213c3ad878124f2053c006821b044208c49548dd71bf6443c93552a9a44a34ec9208a9502be015c0548747104e1ed46599257015a02e429d91650e0a4aa4191526f817602e4376867b16f2375c937929ca2cb1bb48b252a18dda36ec6e0910f0a7636f2932d1f70a7635c2659d2251a76490454a815f00ae49e49508cb319ee337c9588263015146ce6b282631b8932ce65992a124f2489469d9241152a057c02b817b253235946e2826301521d0c42787e124ca46cc6de5265a44a34ec9208a952542057c02b8cb324f237146b28263015202ec05c80b30dda112493283751b7115963828564996734ec93c922524822a54950815f00ae342c05492b102de32ca958d2a124f234ec91280bb017202cc37692a7089249941ba8ce8996732cc9128d3b24822a54950815f00ae49e468580a90e8e209c40292b31aea35b467f92b102fa35c438285810ac14ace9128d3b24822a54950815f00ae49e468580a90e86213c3c0875b24ae02b405c82e5029e003410d823105114ac665992251a76490454a92a102be015c93c8d0b01521d0442687e9017602cc3768d6d19fe0fb40be8d710a7616046b584af08961112934c0eb022132ce9128d3b24822a54950815f00ae49e468580a90e8e209c4028cb3254e4ac46ba8d6b02fa49a2958d27919664a9c9128d3b24822a54950815f00ae342c0548743109e1e0417292b3043608c495852b3a4f232cc95382e5244a34ec9208a952542057c02b8d0b01521d1c41387b524ae02b405c81a92482342c0fd82af24c60c82958d257255f02b4956c0b905114aae1008285055e0cfc190525d80ae02a43a388270f6a1d1441f87d50e86213c3c083e706d60f1c2ea81fd040206a4157821b24ba0c82954c33f05094a9e69d9241244a4a965ac921b19ed10de3258436a5471bb4382853b14d149a69468d709a1709849344cb3a54249e49128d3b24822a540af80bb017202cc02b86ed088a112422d9173089632cc6ba8d6704d249940544cb3a542489469d9241152a057c05c805704c202a49328ce9196600b48eb816f1a1549963a2883f0faa0da4013805707ce49941e352a1a4f2121c242817d1bf549ce39987eca4af495c0bd8d7aa4af02ec05c9257236e19ec6cc52579a7649046b0922519c20b9405d80b90dda1bbc92b8d83221e361c9368d9924c3192c94d442f84c20b94007801102aa10bc1105257a44a34ec9208a951ac209840af805701521d1441f87d5017602cc37692611b2a0fcc93983c706d20dc492b5273817602e42ea85d724e549863a388270f6a48946708d3b02be02ec05c80b324c23664950817d1b214a869208d6104c20b9437686ef0e0a2f0c193853b055e361c224802703f54a7e39183caa53b443c6f1529b8a6e2f028e7d1cf1bba11fc6f3529982fa370294bc74101514a568b98dbc9a7702ec05c867b1a754a0e6ca85ef1b05499e1728bbaa377443c6dd4d3b82f634ec8b3d16704ce09a46a351679aba09946e24d3ba50605bc0bd817d017202cc37791bb1aba34746e28dfb22ce35d411781b3040a) (q (ReplayFast.packedGroup 6 0x5346a480c90186032c98f808126364c6417280c11966017437686a70d3e1bbc1e192812642492c98e92950c1a45cc2228d4f08c217746e4842117514c8613680bea503053424a9280a63f1bb465c90bb193d4c761e186ed0d4e1a7c377924b0c1a47b485d8d0f1a3a33f432592f0a3db377c6f7864b23d94c6e3768d032176362a98cc6ed260e42ec67f924d193d4c1e65c924d1ad94bce6ba924d19794a066a480cb029a123c29b8ddea3db0f0c353869f0dde4bcc6a74d49829a32cc3768d4905ca4a04887849523da4c1c96f8d82a60f1bb40a68495221e4c1c9258d82a60f1bb488784290d4e1a7c37791650c1a498c50c51eda3da05349408d4905ca121c23c9307262f021c376849508920dd46598573088a0b949258d8b096e1bbc6bf83e7140d4c1e04386ed029a12542248375196615cc22286ef1b9e37bc1f384b7140d4c161fc84aea5bf021c376844906ea1114379826d25ba4b7c05f51eda502021c376814d092a11241ba910f196615cc222844b06d23524130807b02ce015c0548741109a1fa43a2883f0faa4c1439c857523da375420184aea60b015c1e28dc987e20f9c6e45281829a4c1c9409317260949b613d926ca62f05349839281090611d4988924b25f54c462828d82a5030f0c23f8479239e377c940921ca60f05349889306a62b09b433d52838cea08249415313893212746ee53119a92098403d816700ae02a43a2883f0faa1d0c42782e50a6e378498783c49bc30fc46f0530f8eb601ec007814ea61702c405e8288a61347948e8530380ae4bdc1e283cd07e2175433f8df6a5ef123c24e8deea563015c9844d4982ce053403d86ed0dde4ac4043910f092a11240138d49259a4b24117826b1b06121c6cc52cd885247dc2438d75259a09c46b04d498dda1254043844906ea0da4013910f0616015c37792f7197e4b24117916704d602a43a2883f0faa36646c18057078a0f341f385dd1a914bde3768495010e11241b4842900ae47dc98587d5107e1d14054825d259a342a958c14d19664b1c97b9303090e473c24192b1010a361c1359300a6074bdc1348167029a01ec02b80a90e8a20fc3ea9303248235ac97e930da4820dc4985c057078a0fc46b7530987da0f12981d2f704d2059c0a692ff19464c0c983c537260b14146e8530384d2059c976cd8700f6015c0548745107e1f541b892ed078a0fc46a952ed86e2015c0548745107e1f549764ca3810a1bbc135923d249a08ac1188ca2a6031bb437884990ae602fc070927781ba165a651c07b00ae02a43a0884d0e72328c018820501163292651c741109a1ce403d927719454bfe134807b02ce015c0548745107e1f546b58d3d237a4bf62828d68a37b015c8de52f7829a4b1c6f392f70a0a473a97bcd75010a32fc185916702ce01ec02b80a90e8a20fc3ea92f725f714146ee52f786e24bdc97cc3f11bed4bde02b83c4a4eb35d40428cbf1aba081493a52ef84f619ea963c49d064e4b146b052bd88fe11e46b592c71bbd372e1328d40864f1274925414d829a14c497792f7064637049618d9086470c9c03d816705ca0c8a193c0c301964af2191cd910dda443c6e58dfb1bae121c131805701521d1441f87d525f21d1c41387b50e86213c3c08cb304da4b746f58323259617540fe820103520abc110866d064d0c8e1368263010e1bb41b4801108920884058866106454be66fd8dd7090e015c6aa85dd07954bde29892ef1ae24bdc6c84dcb8dda443c6eb83e707da372c85a8deaa5ef021c1358216a5eb35546fd86a70d3e1bbc6eb92f38c1a4bc62ee8bcca49b09ac92652ef8a6214dc6f152c399661bbc13792c306714bb62ee83cca5d7197c94452e9a5ba460c68952e79b760ce41a48da2a5cb32cc37792d99a8e4b6419c52e3855e0cf296ec08725b94b861ba92df81a611ca96ec48b25b7038405f52d986923512931c6610cce29f26e2c3371b890c8e9208d0b24c60c8a96bc02d011d484606492111a1d4b562468b8aa5a702c414652d19bce1a9c34f86ef0c1a47945e752cf9bbe1bc437785951a1e16045e4473b8dde1cea8a8cda70692361a0a6c14d22a24b3c9665151829a4b3c90e814d22a24b3e1388d90a2a3454433d52a788ee015c1b892a6a597015c953c3ed078d45460a68de31bd64a9c8a88dc0a5870d246d952a7829a126c6eb83ed06e202dc23b80cb00f6015c0b382171ae209848c5c0a90e8a20fc3ea83c70e37175433b42178dde32fc10b414da3160534138825d017a02d429d816900f61bb4940910f088a45cc22d844906d24b0433a85d51b06015c242871b254d4b060618caaa54f015c3ea83c707ce35fa940c2711b0d462e0a6827104ba02f405a853b0dda361c887844906d2362c8c58d82829b19ec0a6853b092e4b02908d1831b0d053690e814c9bcb1bd437986ef010a08ac11780bf03664b2a0a6c14d24220984966853b02d201ec02b8ddf019611ec0548745107e1f54940867f0baa4a9c6e8926d0bde35341048de4a54f11ec944c05707da0f2a940c07b0a76377c065816900ae11ec0548745107e1f543a1884f0eb6126c6e883ed029e495e00783c4a42314ec90892c9258647da908c6ef1ad61cee0428cbf254d05360a6873b1b8209f48a8d2111b651cee37782e51ae2021465f8277042f08bc9448d54829b495c0a692a104fa) (ReplayFast.packedGroup 6 0x213c3ad8167029a01ec93e531186ae0672976cc4b0cc23122696c14d0dda1bbc6eb8d4b1bba1c145e182e51a594afe0b38475017a02dc03d86ef092e126c6e88d4b04ca02a43a08743109a213c39c875b0f021f845cb8431000e10bc954cd69249a08ac65a8231011d2e5e13280b1016e01ec225844d08a2371c65a924d009a35a45cb809aa53f059c03d842f1a5b35a4102923d1a591f6e03d805708f20fb43ed924b22ce4aa46e08169253d4aa63ed924b22ce0fb423c807b00ae059c94fc0a90e8a20fc3ea9186994b34f49268ca4a4cf12843788595029a1bb43778dfb1a3a49d42c09266a30f0f0c1e283cb06d20dc498491e51bcd1f6e1f6847900f6015c3ed8dc11a8e05a48c38dc522ce177494f5187817a11e40a6807b00ae125c6de8371230e1c6c95351878fa61f54427883f0fc21d1421880a908a2097c57fccb1249a35923edc47900f6015c0b387db22ce02a43a2883f0faa1d0c427875b02ce0fb423c814d00f6015c93e83c48fb7125c0b380bd016e0fb423c807b00ae1bbc6a480a904c2099495f8d3d06e2493411583c5194a08c43ed845115fe4b5a6a4c0570e861d14427883f0eb61f541e2821f82ce053403d800f06e2055417292be829b32cc0a68d49043e030406480c30196461c98d931f04de460c0408d13087f123c05f421f887e053498892a925da10fc0a68cb3043e3524377932325d209bc070833d017e141408d8d0d1baa04bc4325325a41a3712976c4a1087e0534659821f25524c44974c6ed0ae61bc48c18596a55310fc0a68d49237b14146dd443f9a9246f4954843ea40302a43a08745109a20fc39787d500d2001c1e2443f887e46f410f8d49029a01ec02b92011b8a121c9718ca30faa20fc3a280a902c24c6a972c5dd23a1461e3769186a403087c8de8d4924ed461e6df90bb1a1110fe8de8d4925520fb423c91bd0dda0534659821f0ae615d46a4807b00ae49dc6e28ca32402052c0549187087d480634f83c30d4e183490052778cf609f46bd51bd87861bb40a68cb3043e15cc6a4807b00ae1bbc8de92df04da49dc99193151b8a473c9728263263a02a497492eca63b1bbc0b091691a114ba61b8826d1966015c3788745107e1f541e685d503fa007c99080e10b2d4b9692086ef22d2359293bd1bd04da32cc10f92df1a921bbc9768d4900ae087c0a686ed196615cc2ba91bd04da0fb433d8dc508f2128403d86f10dde0dc41e287d10faa213441f87e90e8a12bc228842b25ca02a40a588ed24ee4c82972d24104c619ac653892d01a64c828dec21f1a92053403d8cb300ae492c6e28487237a4b9497187d5107e1d140548161263a4c8c6878d0904de4ba2991c6ed2176460c6df531d9a92087c9258dc5090e01ec65991bd25ca015c0a692e30faa20fc3a280a9029605843e8884d0e721bbc214931d263200b4046842b14294b8e24383c300ae4b8c1b48371261247946f083caa6131bb4973c08708914b9612e826304ce34f46a7808525b54b8e2438057078a0f341f885dd1aa546f66a4821f2496371424386ed029a32cc2b9857500f6015c1f692e3087e46f42ee92e51a8e098c8c180a902c233f28dec057043e05343768cb30ae615d46a483c3249637141f692e3087e121c34f86a70c1a01ec8de91d0a5cb0f0c37686ef23ca177404384491a7a009c897443f890e0f0c37687410e8a213441f87e90faa12bc1e283cb08960da421f91e4a5c70fb46a483c3043e492c6e284870d3e1a9c30686ed029a32cc2b9857500f6015c1b883c50fa21f54426883f0fd21d14257842b233e46f60a580a904ba099c972519f8dde467a10fc14d0932087c6c18cb3017a1bbc6a4814d09324b9c10fc14d091e087c6c58cb3017a1bbc6a4814d091e087c6df8339069236aa10fcd49043e46f4954d1a91af546f60a6849d043e46f28cfd1d10cce2f428c3c745107e1f545d8c3ed00ae4ac210fcd49029a1254954821f1b7a467c6d3421fa5c64aa46a4814d093a37145d8826307da11d405880bd00f6015c1b8864b043e07f40d48221230e1e0a10fc5d5254e1f4c144884f04621e0410f52e3a552053424a80bd1a9232cc37792e325db45a46de52e388ea01ec6a4814d093a37145d8826300ae052c96cc0a90e8a20fc3ea83ed25630dc41e252a99a9205345d88495017a32cc37792a9256236f419c83491b4d4ac60a6849d0d3e1264353860d1a92371405e8cb30dde192c5e685dd25b14aa66a4814d093a37145d88263092a11d405e807b1966015c377814b01521d1441f87d50ede4b940d785dd254e07cc9718dbc976335245d892a9248246a46b252a9829a12745d891bd9a92371424a849908ea1a9c34f860d237a052c900d1d10bba35028ded2ed1947099c6a04bb19a922ec492092a91ac92ec66a4814d093a371424a8499091e11d403d80570d4e1a7c30692b126122ec4651924d1aca34f48c18267237a48043914ca39a9232c4651918302c2327a5d8c6f30112114423786ef17622ecc3368baea563352423a80bd00f632cc377814b25624a04651924d1aca0ce41a48d62994735240a6849d1b8a11d46538ca319494ac66a4814d093a371424a84751ad63534651c26719454a06016837108a2023439e883f0faa4ac26a4c14d0dda352406480cb25024c8c85d85051a194c8e2ad91dea52b123c24c8dd2a503)))) (q (q (ReplayFast.packedGroup 6 0x3712657cd330942460c3788595195e4b0a699ccb304de1bbc19c83492306341a657c14d0dda160497644a5842e32cc13786ef06720d248c184a502c2341a252c4a5042e0cdc377826f19660ce41a48d451966085c13786ef06720d2419f918300f6015c13380a90e822134683876324b60622252ccb3042e09bc3778339069212446d58217230612745d8849b0dde09bc6598339069212946d14bb182d2058468c44a5842e1bbc1378cb306720d246a28217092e1bbc1378cb306720d2403d84a504be1c6c6d38371254e1bbc1378cb306720d240a6807b0fa6213c3f0843108a2358c9268cae894b32cc13786ef067a0abc02b80a90e8a20fc3ea876f094a4b2c00881f2894b09bc38d4217829a1bb4252821708ea492c9158d332375085e10b84a51b7e05345d88dc1091e492c69991bc9763085c2528dbf01c2053403d8cb300ae1bb40b48bb12496459c6e280a90e86213c3ad87e11a6636ec8878dbd1b9202fc135927f1ac93726376808524f62432699cdc524fa351a5d8c217094a36fc6a3814d0dda1a9c34f848d092236ec30691c11b89129610b814d094a11d45d8924b1a6614146e3c6ed08ea32cc2b9814d239e374c0438445216a12dc6e38dd507fa28ca699c6ed08ea32cc2b9814d02921bbc1e18487239e37bc043844525ba42d425b826b1b9249645d24bb18dda2ec45bc8dfb090e120c94e91dc976311d492544a5894a085c5d8816700f6015c659924b22ce02a43a2883f0faa34cc9718741109a1d8c37685730aea156c8ef90bb0a0a34346ea9187825e062a699c05725f64be48c34bb1829a1bb4353869f091e126424e92f7252a495c6a744a5842e053465986ed0dde12949258bb11aaa353c6ae870501c22f0c48880bf05ca494a5d8c16700f6015c10b84a52496459c0548747104e20140a686ed0dde34cc8878bb125520b945e0926b17854aa665992a9262337ac6b892ff81c232d2954c167253f05342b24bb182ce01ec02b80a90e86213c3ad814d176134ce0a686ed0d4e1a7c30691dd1a6647062ee8df29a671d0c427875b02ce053403d8bb1976249d2252c217029a1bb437784a522ce4704696848d1bd6353c6f7870517860b946b6923d040a34ca8e0c16700f6015c0548747104e20140a686a70d3e0f0c306931f02ce01ec02b80a90e8a20fc3b780bd016e053437686ef1b7217745df8c5105ca0c6c3828d71238207ca6dcd2d51bdd2ec61728152894b02f40b3821700f6015c24b84910936377c6a78dd306e209940548745107e1f5438d83cc842f2ec42528d47042e05346dc924b1b8a46f493ec6ed0d4e1a7c1e192578bba18346f9cc510cc2313a6dcc14d00f6126424e84951b7637146de85dd06e24a9c95f8d3b8fa632f642787e0894b12945d8c47508f211f423b924b22c9129610b84a52496459c2828bb0996b021413580be97631bb4659924b00f6059c02b80a90e8a20fc3ea8b970e86213c3f087810eb61d0442687e90ae615d46a58ddd1baa100c257844b1762374460ec08708892ec60a6807b253e114421b8cb5249a35a25cbc05707da461a252c167042e01ec02b8499093a12548b380a90e8a20fc3ea84a51a962ec46a644a580f6059c02b80a90e86213c3f087810e82213439c8495093202f405b814d0dde12941f693131ba22e5c21a84310c96001c95444a580f6059c02b80a90e86213c3f087810eb6127424c8495029a12946e88b97253e10c2252c07b02ce015c0548745107e1f543a1884f0eb6053425282e50fb7495c0aa44a580f6059c02b80a90e8a20fc3ea927525fe177491e92a71a75085e250814d00f6015c37687db042e1cec2528dc11a8e36ec0b4910f1b7a492c8b38dc501521d0c42787e11b724afa39dc6ed08f611dc8d844a5842e1f6c0a6924b22ce4774376910f00f6059c02b80a90e86213c3f0814d0dde1cec2018cbd094a0b945e18c1d1bed12963a38827100a1d0c42787e102ce053403d84a524e932f603d816700ae02a43a38827100a1d0c427875b029a003c0aa82e5197a49d239dc6ed221e1d0c42787e10eb61d04426872f02ce053403d80570dde49f439d82e5178605540018069024e37cc60ec437183937ce6599267262236da39dc6ed221e1d1c41388050e86213c3f08167029a01ec93a8df30e0a15842be8d6f04d61cec2548430a623037498851dd8dda1a9c34f8dd71bba183438291dd18a14c9e06e819e842f1f6c0a6807b00ae1bb405b80bd08ea085c6e08dbb02d2443c24d8dbd22ce371405487410e86213442787390fc24afc00393271aca113e325844f08694c9e377924d045632c41188451011d4afe21b84311aca11449268cb09b731bb48878dbd0de60da41b68db9041208146e18d27081a172402989b508de0eea60ec7051bc5129625086ed0de637cc3828561094a10c460e91f7249a11ba6f9cde31ae210c492684511975085e3ed8057029a4afc23a807b02ce459c054842f1a5a1d1c4138805042e100c0b38475197b15946f9442f8e86213c3c0875b02ce01ec8b29275085e32f298fcd550aca357210bd27d042d32f63a1884f0fc211d405880b7029a01ec8b28431089611342288dcf197a013404c42178dda443c3a38827100a1d0c42787e1029a1bbc10b927505ca0f545d2421782ce11d405e80b7029a01ec2b282171bc610dc6b8527d8e86) (ReplayFast.packedGroup 6 0x1ed637686ef24861ed46cc43238ede02f465986ef093a0c8c8b4873a86471dbc05e8cb30dde45a424b800300f6015c191927101521d1441f87d507da015c6a492b11b790c8e3b7924106451dbe1e18003029a1bb4353869f16f218343b7816702d237146a08d911baa177424a8c4f0c96361a3b7c00316f2328c05e807b1966015c37780a91b8e1d1441f876f1bc20cf419b82af23ea35026f0c00316f2371c109814d07861a7c353860d0dda1bbc6a092431b3217745df4dd79af6373c6cc4ca3a2ce328c19b4b79800612745bc81691b212de60018dc716f2097c6a04b79996602f43778b790672125c8a8807b00ae4b626e3c0bd0006371a6eac0bd1b8f4a4c6a04b79892e000c6bd821787da000c03d80571b96085a191c0031ac1085e6a480a88007053465986ed042e4904136800308ea0c8c6ea92b50cf62de46e284831b72038405f89110ce224325bccb79029a32cc37686ef19ae0b946e388e326013756191847504da0f0c23f8db925ba492c8e74db9a5be377a191c47508f211f423b916524da4b7c6e84003842e09b465980030646059c98e918326461cea191c21704da32cc37791690646000c10b826d24820534659842f0cf637246eb8db91b3937266df8dc501c24b746e480be9b731bb43778db89b3b1bb46ba8d651ada1c140708911017d10be94a842f120e36746e98dcf19ad374e6df848d1b75373e37686ef05ca1c145e14d9d885e37bc2468ddc920f35b42468d68885f124424d8dd28647241c001821704da49040a6807b1966015c217867b236602a43a18745109e20fc3f087d51baa373c915832325be36746f08371043e4c0a6e7c07b00ae085c920826d000610bc33d91b30152053465986ed0dde46f46dcc2e51786238c38280bf01c237ba217c003042e490403d8057085e36e48d980a91b9e36fc2478dc09b9f1d0c42787e1000636e410b9241029a01ec6e78323091e125497b821f1bbd36e624e84911bd510be001821704da49040a6807b1966015c21791b301521d0c42787e11b7237566b28dbf1b8a4b7410f8dbc9b7301ec02b80a90ab6000c0a686ed0dde46f41728bc30e0a36e2217c07b092236fc6ea8d6c8007085c136807b1966000c2178167263a460c06e873b017e141404080871b7632c49408dbc885f10bc483c217196609b48d3444f8b02241a217c003042e09b40a68cb30dda10bc22792ef1bae37146e08dbb221e4c046e4cdc91b79375e1369241029a32cc37686ef19ae4bec96f92fd05ca2f04471864b2602374266bc6ed0dde375c6b88dfb221e0b949428de2889f01ec02b8003042e09b421792b301521d0c42787e1248205343768cd72376113a217c003042e49040a6807b1966015c1f6842f236602a43a1884f0fc248ac6b28dc5043e4b7c6de522b8e8a20fc3ea8743109e1d6c10b814d00f632cc02b92df078a3674007926e8647053403d8dfb1ae20c8c10f8de2a377000c10b826d248205340a48cb30dda1bbc8dd80dd017e238c488870524b146ee3a38827100a156c10b9241029a1bb437792670e0a2f0c2b082e50b0233fa66bc003085f4c5410b4003842e09b465986ef22d2000a10fc371086d000e001821f02ce1cec24c8dba843f000c10b9241043e46cc0a6807b00ae1bb40548743109e1f84217844f9aca36ec6e2910f089e36f2217c2172482087c8d9807b00ae02a43a38827100a000c0a686ed0dde10bc2b2800d05ca1ed65e08661178500366b884991ad1000e10f8217029a01ec02b83ed0006059c39d8dc5092a36f41b892bf0fc620fc3ea8cd68007085c920821f2366053403d80570152000c3a1884f0fc200346e08dc5092a36f41b892be801b085c920821f236601ec02b80a90e8e209c3da8745107e1f543a1884f0f021d6c00180b104da05346e782e502aa003c00692cb0436175411892aa9b9f49046b884951b3b1d1441f87d524824c346b5400387da087c10b807b00ae02a43a2883f0faa000c66bd1bb1b39000e03d805701521d0c427875b0e82213439784a10786156c24f83ed016202dc10b826d029a1bb437791bd05ca2f0c92e8ba502aa1c146e780e50006039c1ba806919ae111c0938051074a042a8dec747104e20140a6856524e946ee13682c7040217541e5421f842e49040a6807b00ae127424d873b043e36ec6b48dd585ca0984657c0a90e86213c3ad81528e77059c0b48dc0843f01ec02b873b0152087c65782611b3932be10b9241043e358a252c4a10de206042c0859509491cee10f849707da35246ce421f892e1274058821704da490403d80570e76087c05490d11a12098467f473b8942085c920814d00f6015c37881810b2a087c05484a50b0237041308d70894b1bb43778bbb1896312410c831d1ac9087e10b826d0e361d1441f87d50e86213c3ad92a72596087c6de42179966085c25284750e76492c137833716f2121c24191df25ba473c2828de28e7711d4250847925d21cea252c21704de32cc0a686ed094a32bc6ea8d4f01c24b7492580bf1a9a0cdc042890d0c9634f26eac217029a1294657924b066e1bbc1378cb306720d243768dd51b4636ac88780e11b4e02fc042890d0c96358a6eaccaf094a085c377826f19660ce41a4814d0dda1a9c34f83c324960cdc30685dd1b56242c96d4caf894a085c65984a125d209bc1858caf0cf6)) (q (ReplayFast.packedGroup 6 0x1ed638d80bd000632cc3b792dd0f691dbe1738cb322de000c5ac8cf719ba4a3c90d471b85ce000c3b7871b06462d449208d0b12492d46001876f0e360c8c173916712491c6e05e80b700062d6465993132602125438d864b1ba1249691280cb08ea02f405b800316b2015c37686ef19d633dc887921b19da48f4926822b00fe336c64e8231015200c422891d5011d1dbe17392250edd24466ba85dd1a791dbe065847500062d6402b8cf704d21dbc9208a952436125419180a90e8a20fc3ea92ea8edf000c67b8b5919ba244490d84950edd2446001928e8edf000c67b8cdd0bba0f0c34f86a70c1a09a4065847500ae0c8c6798705124a02a43a2883f0faa4a22173c00319660b9c8b78ce685cf09c433d8ae100061dbc17387b5a44a33ba3b7c0030936489467542e78006125c48892250f6a4904001849d064611d4570876f04e2337c13082e68f6b000c24b87b51223489467647b5800612741918475016e09c465986ed0dde1ed40ae8023045e24441308ac384ca34f2488c37100fe0fb4570876f00ae46223dac003093a0c8c23a8ae10ede09c466e826505cd1dbe0018cb3019645bc677475ba31a1cba38dc00319661bb43778ceb1ad246e40ae432382d6489467942e78e36053602b807f0e464a9a001ccb30dda053400180c101960b9c19192c11b1602048b992110ede0cdc8d487b51a82360c2468ac31ac2192c03282090eb62ff23b7c27d24290c8e1738003019234ca173c003019603240a682e70ede0c8c98d8dd71b210c8e03d814d000602843b782e716a237140658cb3122209b46e48dd301860c8c96e8dbd043e1f8c41f87d506e2015c03283c496a31dbc1728cb3029a000c06180cb05ce0c8c06089110dde1bb44719321091a123c5c549118ede32cc0a680030186032c1738323122232c46e28d4722e636f432589730ede0b9c6e28cb3029a000c06180cb064632c48b98dbd0c961bb4032820917fa10446e149739a8e371437686a70d3e18346dd85dd189d24463b782131966053400180c301960b9c19180c90dda1bbc1728bc112220f0c88789731b9e192c66b90bb1a1d25ce488876f05ca0b9c4b98d5c934720dc3e287c3068925ce659814d0006030c06582e706461bb4377806504122e942088dfe92231bbc376814d0ede0b9417386a70d3e18345df82e70dda05343778bc1178619b400180c91a3a018c4b9813b1b6d1dbe659814d0006030c06582e7064603243b792c1263635ec6cc8d610102364465f87051a822de46c18003029a1bb403282090eb62ffa3b7ccb3029a000c06180cb05ce0c8c064931915fe1dbc920826d1ae24b546ce476f8006030c65280c901964c6417392f31966053419180c10dda1dbc4d191dd26221c1448880bf04d6000c0a686ed00ca08245ff84111ae5268e37686a70d3e0f0c2ee860d18a21c14988476f9966053400180c301960b9c19186a70d3e12343068d2d0bba1bb46f943238dda1a9c34f86ef1b1636fc6f7930705ca373c5e08bc31bd6192c3368ddf177e443c24a8db90c190b9e00180cb018232cc173849124961dbc9608d7b01020b9405f827b1a820c8c6c18003029a1bb4377806504122e943adc4111b290c8e173849124960f0c00180c901964c6c5c542e78006032c06180c11966362c65c8271010202fc10bc49d09362e2a001c00305ce2c843ad82e700062c840018d7b13460b9c10b8d83064612045cb4b3f967e2d4210bc2e7042e000c23f84851b0e4c5c6c849a385ce000c4d18b2098a71bb48d84b21a36e36624d1c2e713462c848fb8481258e35c2590d2cd2579268e23a92c48edf362c6b082771bc910d622584c285cf085c001814d19661bb43778d8b086a1dbc6cc91a91a821ed46c18323091a2b0c6b0864b178231541738209040a36546bc841117fa019c4d1920b1642314c1538d498d7a47a2561c2751bc91ed68d48d411b321bd437686a70d3e1bcc37783c30bba18346278bbf040a1ed4109864b042a361c561917304ad1ed66b08275231d1dbe21a875b8616085c0018d8b0cba12449924435800601ec02b8d7b02ce1d6c6cc826901521d1c4138805086a360c6bd8d9902ce053428285651b2110d60018d7b02ce01ec02b875b1b3209a40548745107e1f5410b814d0ede490421a476f9b32362c5bc848f25c51d6e00182171b16124497782170006362c2488d7b02ce053403d80571b9602a43a1884f0eb64b149218152886b35843b783f11b1d085e001821708f211dc191c6ed2369085e10b800306461ed48d483371b06328c03d80571a8210d40548169172f14146c844358e86213c3f084351ac209d494944358dda443c6c3814d00f6192c21b843506da08242538d7f1b2a10345fe47b580060c8c10b8d7b1b0636642828d9102ce01ec02b826901521d1c4138805253d0c8e10b80031b06126c93692831a81085e001814d0dda1a9c34f83c3042e0c8c8d483370c1a47046a043238006085c0a6832324821ed2191c003042e0c8c03d805722ce2e5c05481671af52e5e3a2883f0faa2e5a5bcc3c30d3e1a9c30686ed1af635046cc8d910fb71c142ee8c50842f0c8c906800306464bbc10b816724ed085e1f682170edf01ec02b800324e202a43a2883f0faa1d0c427875b0426053492187da842f000c6bd8d612592085a191c003029a1dbc92083232352) (q (ReplayFast.packedGroup 6 0x37ac2288a088a6f16045dd4217801a085c6de8d470176492c6e28dbb0bba1a7c353860d0dda4a6429d8a62842f003410b80bb2496379c8f2869f0d4e18340be8de30e0a2a0210bc69f001a02ec92580b901661bd435586f10dde05bc0be87db0a6e085c11787b5059e0d842248b3e8edf0b9493042178ee635c2006c217000631bc377800d010a09ac11787b519c9085e10b86ef001a0214135822f00061dbc6418dc501b202fc3f083c31586374c3408dc28fc31dbc6a382171b8a36ec2ee869f0d4e1834006821315fe36f4042826b249a1bcc5c5890708de36fc2288a488edf01ec10b86ef001a0214135822b0462493491e81670fc22494488876e9587036400c8973882a01c23b7c0030ede3222492c0e1091a02fa488c00d010a1bbc135822f0fc2006406c80bf07aa01c23b7c003192e120c63b80590edd1ed606c87b48fc3059c03d869f042e1a9c30691cf23861bbc006808504d608bc011822b0462493491e82130d561bcc5c5890708de1f8406c87b5017e0b3c09281390ada36dc4888ca51aa6353c67e8587148a11446d349119b46341c6d58daf0bba161c536490781c210fa3edc69f0d4e183400186ed18ee325c64390c50fb6324210bc00d042e09ac33d47e180061dbc64447b58032458a3b7c00318ee322c63a8c6904ca00dc22880c706474924047400d8d4e1a7c377800d06464a940b3873b1b7a351c6b28dc50a0a192c3068dbb12e617740a58bcc86471dbc673832706451dbe193873a8e370f0c37692a114c910be4f6831514090036006876f254a10bc38d850507861bb43da8dbd254237143258a648f6b14141e192a50f6a1f849438c528fc30b9437686ef24c11ed6172850507861bb437792b71419127e6fd86f1093d1c6e483871b21de04e4355869f0fc11c6e34f86a70c1a241c38d8b591b791c6e34f86a70c1a0b9438d8d4d1ba24b946f3471b85ca1a7c353860d01b21bb437886ef0a6e15cc2cb89110e36192c5e68ddb1a96175c6ac471b8d3e1a9c30686ed0dde35746ee8df71bfe0fbc2ed8bbf179a2ea421584b7175d14de17286ef0a6e192c5e8870525e914de34f86a70c1a03643788ddd1bf614ec4928911093f16545618dee885f1dbc00686f1120e10bc24f8499091a1ed224fc907093e15b487344cb8c96467a217c00d0ede241c23a80b109962a542178505091e470c29b8dbd1a9a374438d8de705ca177405487430e8a213c41f930f0faa0f1c1ef8da7027a01d229bc69f0ede1a9c54a800d120e10bc282860d091e156c265853716b3351c6dd8dc50bba192c53e4537a38611d437686ef05ca2d6429b8bc10c9634740668cae96b347b48ef442f893e0f0c246842f1b7a378c6f382e50e0a4b3a217c6f10b2a10bc6e08b518a6e335a217c6ed0a7610bc5618d091b8a16043258c4895871bb437782e51b9e2eec2c08d1c893f02c4353869f0c1a127c2508911158636f46f18de705ca1c149684ac3958637046fd82e50c964bd2561c69f0d4e183429d842f124a25cc3258dc4924b1bb437782e51b9e2efc6ae85db1bfd244620e8641229e01c2483c0030dda1a9c34f86ef18ee320c6448c9705ca192c5e090c50a0a18349788c868fc30d5c16787d1824a005c90c476f842e492a38dcddf019a343a227cdbf019a3422006c4cb152a000c3768c791ad634f402c844f1aea120c00681390e3602a43b7800318f204e406c8cdf0de235c43b9807508261ed62c790e68e3735ac6ba84831a7a01643a28747107e209c3ea88050e361ed46b8471b9ad635d4241871b19bd1dbe85d876f1ad91dce6ba86a70d3e35a43068911251500366b5844f1aea120c69e8059000631e406c8cdf09962a5437686a70d3e33fc0068773015203140668ca71ada020402087d1083a104c3028ddb251635c42b984b701311f4602090d68ee735d42418d3d00b21d1441f87d50ee61ed62828d6906e224441e647739aea120c6b8853b2575003667f8d6b1aea120c69e805909961a9c34f800d015203346b68907091e12344888d710c1a4a2a006cd75090634f402c8745107e1f543b98d71001a123c1b889111ada0f1c1f48d6e8ee71d1c413880509061c6e9468d64889f000c63c844f0272492c6b58ae11ada11dc69e8059000631e42658a95093a126c38d80a90edf031c6538753808247f238dcd6b1ad20dc466f8d710a7611dc0018c79152a1d0c42787e1086211342288d67194e011c8fe444f95c235b4138800318f2036466f8d6b0dda1bc467f8217064e02fc2ca8d710a76113a265c4cb04c2097c6a344cb95863592224c53b1b650ac6138828c82bb209c3a9400396a20ac40ae800319661bbc1378339069248d2222c49725dd0b9e6c38d610c963662159d2711ac105760ae92250563000c670415d800648dc1738cb30dda1bcc38d815d248209b48b789250f6a1284043844508924b84990415d8e36000c65986ed0dde0ac43b78087221e1124675802502b90ac617391670e36000c65980570dda1bbc3b78429010e1114224844b004e00941b48375228a33a467b8cdd23c200cc1f38487079a1f443e987d9109a213c40387c70e2e1dcc1c98391225e000c5ac859d00ae2a5466f81af23ea004c104820505660ac426591748f6b000c952471b8e361ed405e82e7248224945a8ccb322dd24960018b59196633bc67b92dd2435) (ReplayFast.packedGroup 6 0x33d41f5844f19b21c6c020806d028a3392227c05b02c603348c54217842e1f5487782170faa035c006844f0dea1bc41af814500da005c475c16f058e04923eac44f0fb5127e16381fa889f085c00692410dea1bcc227849f0faa1dbc12c47d581ba09b4144444f81ba09b4227828c8edf010490c471b81ba09b492086f50de6127c488453782de02fa265c027077d127e0229218889f000c1ab8c80885b09b42f88676842f085c6bd82171b0e085c00687db093e036c38d82e50a6e10b400682170fb6113c24f871b05ca14dc265474183620782265c2e501b61a9c34f8071083a180c2658d988e7706c40ef471ba482358224fc00d042e1f6c920844f1ac20b9429b849f0e361bb437880ad01622fc238dd2410de21bd41b18d6100da04f408d87d51b6d127e6b0849f1b2114de37686f30dde01040238471141a28542158a08889f003410b924125de12743a04217889e003400182171905113e22780031912085c006444f801a113c29b821781b209b492086f50de21bcc146828906c2085c8cd82588a6f490400186ed0dde325c3b78c78889f113c006826d242d12962528d13018e327a252c0cd018a32e2227c00d24822a5434f86a90e7614dc6de8d651b8214ec2278dc50c961c6c285444f9b821204684924115c22aa46df844f1b7612942c0805b0e8f02a43a38827100a157a29bc00d04da490400185371912378c6b580d905ca2aac6f38705259e0a3400692411ad6000c64486f50de21bcc1b088eb042e32dc12c8d2f0466274229bc00d04da2b0c57f80d9051a036439d826d24822a5437a86f10de60d8410b853711d6244612c828891d7036413686a70d3e01048b8807105a210742098603040114de47589111a32033423b853691d737ac24f8d6c8a6f1bc42ca8d0b0dde14dc4888dfb1ae20b9432581ad11d6461411049118de21654376853b093e35d44888cfe95870034555cb8b1553126c93645378dda1bbc68f8d3719f60b9429d8536842f011488982d11541003610b800d19c1269602390b6842f085c0068d7a8ee709dc33f42e7808a01c210bc00d1b0e003410b82e70ee635e23eac6ef05ca2d1a3c0c4990c191dce04280030dde31f406b81450e861dcc00c804122fa08b23b9c00300da31f210dc64b1bf5085e0068d87001a085c10d474580821dca10dc6f10dea0d8c6e5800318fa35046818b211b32016410d8d91155201640b3807b195603140548745107e1f5428291be8ac3021437a86f30dde4644115421b9b96059c03d86ed0a761c1410d8be3027a26940c281830ac202a45c2880485cf003410b86ed0dde0b9c921929a842f003400186f50de61bbc10b808504ee08ac11780190366096c5558b51158632243c08da696a3085c13b920895871bcc37a800d042e021413b86ef045608bc0d9825b1556034400c80bf093a000c63e8ac31b212aae0068d87001a085c13b92090de61bd404282770dde08ac11781b304b6000c555849d017e033c63e4aab8de21bd41b180030dda1bc43778c7d1a063644067853b017e12442ca8d8b0b022f845dd830f1895085e93c8216885b104c0384217801a361c0068217085a358417280df0dda42ec00186f50de61bbc3548c7d1b2214ec10d88e3028a1d0c1298d23155608cc65580410136488403790b70e5a33246bf8d8f09da2ed259fc04121c910b60068d41001a085c6e586f10dea0d8c2168aa9800631f402087731af110b637a86f304ae3584172805900f6000c37686ef18fa340c65580db018a26f450a8a19141a2814119842b085a0c548eb89ed006a046c8d747e18e8e02a23b9c13d23f91d066b082e50dda1bbc3f08d90842f085c0068d40842f00343ed82170ee61d0402090e51af11d0624e86ed0ae615d46e586f50de6095c2378d611b1632ac23b82e501ae01640b3807b0dde031c22880a915521d04119884d1a461fa409c8045095e0f7c03747739b221dcc020853b21ca086a561c53b04361e060a291fc8ee71bcc23787728e870114872421b8dea1aac34f86f1059e0d7c59f4217801a1f6c6e58217019e01640b3807b1ac20b940d78ac30e86213c3c0821b0462073a561cd8b08ee02a40668d02842f1bc400686ed0de611bc10b87738dda1bbc6b082e50ee61f8629d8a0c8fb7000c63e4217893a2fc2006c6ef001a02cc05c815f042e339c6768cdd00fe01641329279254a33dc91e924d045608bc2418cdb193a08c400c80370fb60c8c062816f19b11f6e0018c6f08aa114467490bd19dd085e00680b90166000c37782170fb6320c6a387e11aca48f41178d271586081c6e147e18fb61f846e2800d1b7a085c325817d0e351f6e3f087db1bce000c6448217001a02e405986ef02de05f46f1870516a20b946b5822f0f6a369a5a8cde30006322496784a11b4e04f48fd4b478c962d1a3edc7e1042e0f0c00680b901661bbc0be87db15fe104c5ac8019045e2d425acc0ad00e12d4637686ef16a20b9450686ef256e192c50a4b519aea4a8c6b84aff8006325c9518c908fb700340be816f0fc2085c1e180ad017202cc37a86f10dde2bfc09187db045e1ed41b0828c8fb71f6c5a8849f8a76373c24f4aff8de2165400186ed192e43146488c8b18e62446382858118951f8693c800c8fb71bc42ca86ed0dde35b467f92651ae216045bb8c4b06362eea3b9c6ef1976))))) (q (q (q (ReplayFast.packedGroup 6 0x1964238453f8a7e2ed26aac0b1015e19ea655c08b1956062a6a9c0d91a9f011c86a4d4d826e04926a5c4f7077d351e26b85670a8934f60a381249a6f031c01c8457011d34ce1448d2f817a130a696c0e10511349e2d686b29a4702e40ce4d1f849a1c0a1bfc37f06fa1aca68ec26f0692343a68cc48d07b9344e26784f488cf093c233434d84de03741a682849a1f03841464d0d881a0f72685c17b017d34262c581a49a0f0d443814cff805a0fe422b8cfd80d233ee919808c990f05bc6434cf582fa0492643c357190d33ce09e9207002e01b2677c13d155133a6138828499cf09c41444ce582660672670c0e10985336e1a6826f18b1336613191cc99af162c0d1434f869e1c0a664c33b0536441265fc34904de0a3265dc26f02fe241a65cc17f194932de267872c9967161c2574cb186d60f12657c18b011a32ae8f18764994f0ddc1de4ca584fa43b264fc7510e79327622b808c992f0ef432a846e992b0a9c648d1390f7a0d02647c5870315322e0db81e0991312342604c8782760672642c0270775320e3e4844b072532063ef918098fb09f433e4c7989da040a63bc15d0e3931d624d90be98e701140364c6f86d60f1a233c4670135095624d80be84a30954380825098db0dcc20683bc98d317240ee4c5586e60ef21bbc37906ee1aca629c27d067531463ce8792989f035c09f91ac989703ac624c13702112ffe36982ce97fb47141e3432380f20c8a475c0c523ad053623f814c90ab0dec87d485180fa48c2427c0cb260910de03f8436843f01fc10f456589121592426c05b23e9211e03c923a907f1ad4881483d809e442241cc6ef222920d623c92ca905701e496b48298dda43d2034c05700d1053e03d814e811f01e4047421d80fa08720a8c07b02a1055603d81548793016c1e443c780b60f1a045c079011510ce03f8432878b016c1e243cd80b60f321e5c05b0795054e03d815283e701640f9443180fe10c2046c0790119088603e8220904f1ad48784823827623aa40bc847102d1e8642387a08ef3211c3bc4757908e1d5a407c847101d1e2e428878a8e3320fc38c47f9907e1fe23a8c83f0ea11f7e42692968f8b21343ef47c38f8a1f0a3d7c7c50f5d1e6e3e2879a8f231f143c8477d8f8a1df240ec8351045206641a88188fbb20d43ee4811906a204238fc8550e3d205642a881c9013215440a47b98f7220aa403c7b910111ff63dc87fc8fdf1ee43f747cf8f721f3a402c8071051133641384cc8ff7209c40247f1904e1fea3b4c8270ed11c5e42787168f93213c3e44693907a1a4a38fc8390d2513363f884cc80271c7c009471d8e3a004a38cc71900251c5e38b80128e4b05843924bf18d9245025f0c6cb22852f46042911c8dd71ad43754bcd8d6a43a25e1c04f22212f0635a90ea977f014c86a4bbb81be437a220c0870881027e040809e8137020404d45cf8d6e173a221c0870885111e0438446845f02141174227810a089a114c085045108ae042822a845b021411642fb8dde0bea371c6b50dc513de35c84f68a8f1bb42a345498dda15222a5c6ed0a95151637685448133020404c40978102025a04ec0810139173635b85cc8ba71adc2e945d18d6e174227dc6b909f513d635c84f489f31ae427c46e58d6a1b92374c6b50dd11b9e35a86e686031bbc18042fd8dde0bf217cc6ef05f12ed6041906682b7020c0ad4159810605622a6c6ed0a9902a621480a8885b02142164bb1800647c25d7c13724a12ea602290d6972f036c8714b8b8006325a5c2c003191d2de60018c8a96ef000c6444b598006321a5a8c00319092d1e0018c78966f000c63b4aff800631d2561c00318e52aae0018c6c9223000c63447d5800631ba3e8c00319051ede0018c948f2b1954381478f82de04ec092474b82de04cc8bd472580f6039c0a744a58f32112641a878e885705bc09c8124879f1964129438582de04e43e843658e260c1c856435d804a0f72193c57309ae152a10dc0df0985086640387b6839f0d9437d835c81534894006826f0dde45843ea80d9015202142168019023601b2054c7d5001a1a7c3ca86a7039e02a410c8505064e183419b92631509086639286ed089229920e7c0d9039e00340bd826f01b2020405f80410d561a9c354824923fa01c40e18115005202641e78399070902a6006869f02f609bc37686a70de602a428283270c1a0cdc3258d3d1ad2177444e8a63120e10ac2378a48815300348c186f10de602a466c8cf3254a3274570846f19de16542c08451148902a6006826f01521bb410c853b1121086605b867b043502a6006918317621f5406c817b04de01fc05f8475043233f468c8cff193e016412f853b0c960cdc570849b094a344c68680a908a20dc43a584310fcf1ee43f34219801a460c5d887d502f62444006879502f609bc3ea80d9017e1bd48c1807f0dda1bcc3778d630c960cdc570849b094a470c50682150432271c8bf8259024e2aa60229112952b010c59b491184de036405f847523062ec403f853b085635546b88cbb00b2097c06291d722fe00ac8d247d5842e1e5600686ef04de0d243ca83388eb321343ac471b84b2113e069828c8437086c6b8442d8dde44ba10bc00319010036912821719c2085c676800d24824a945548ceb06e211fc13d8ce719be09840018c6f152a0364570842d19de) (ReplayFast.packedGroup 6 0x32ba97dc0fd1b814be639386dca5ef15040ad52f588b642d46e983b8a5e737041dc471780fa06bc38b52f1818a0232977c03502054bb63a8875c993f00d40628c9ea5d71ab427c52e9a22a1a0a683c5a30b990d661ac8d068bbf199c2ef513b8db244ec154509387de0fec74a506fa12641b4203906ea1270ff41ff9092a5cb0f9c1f983f121054b8e0ea82ad25c347942dd52df840a3e8a96ed2230d7a19a48538706a5b7214c91152d98ace42d2754cea907c63a7a96bc2331cb12dde0548b76a5ab0f7c32352d1908644e489252cf8e3e2102966c5a30b9d4b2e32386450b461742475c07b11d54b1e2cd85b28c1744e415646078c161a8430352c3840a3c6a960c6bd0e0d4afe187913ca57b479c4214c9f811a327c0814f4787da0fe47a34e119c220f8470752bb8e5e46341e24d6b9ad6023295bc6cd05a648a264ac2931929359e1b58d66a56b081473952b3a0ce4ac68f282a6a5571f241c852a98cf6182a6d1c6ef1b454a963338706a5470c5489692a186824a7e3e1885ca53b08247bf529b86060d8a94cc2051f394a5e2d18608a52b01b400c81faa5271cd43eb83ed078a001c034528f845e08a4946c29b25170c1417d528786d60f8c1e252858082033c03752838f961f8a87bd0f707b94a0624d83dca2d309e48b4527f88c249f61ba8440a4f7039c0a85277837a07ea93ac53b02a949c60688096a4df02ac1ba8051005149b612f81f2a4d7014421383ba887710ec2b85267876a013c2e85265896a163a862c303218949864f1894501fe295292ec1fd003e02fa92dc843101a16ca92cc6ef06061c0a92bc4cf24a71b4c35951018e264402928c04300e54936366924b8c821b8a924c59d0b65490e35e86d6a437168c90d523d8da6142a6efc6610b3a377c326523b8cbe168432643ad873a0eb40145237862a0d0a91ac80f106148ce30e8922a463168c915c3d70c1148a638886e4992f021c0408021002a325c236521b8c6e173290bc4a70d05484605a920b803e07ea904c4b70b2d47f68528708a3f70c6c80551f785521e6c42586daa3eb1adc32b8702a3e30204042825704a2195c8dc51ed8b6a47964088798a3c30c6c3d251df9086477689c922c919707240e688caa3af16742da51d5816a02cc043833d0019473e31786d8a38b18942da51c1810e020c8e0488d90ca21d407f888ca38313442a551af802a314600f81da90f3314443c801d016604948d79191114546be16b88a290f346bc43f80b5015602040428879053221d48e082b90f3e44e415381c5039221bc8e1c28d04a1470636288a6a37f179c35951afa35e21fa3d6c81d0f5946be8d78878a37b095c8ddc0b501560a328dcc015236f007c0f051b3a3661b628dac59d0c4216d2628d1ad112231446e085511119448e8918858a3671cac4254c5190f2314443f51b1898e11ba628c0fd10ea31448d7c31b114d46b60438083234f135c2a551a5805a01a4919882a98a31b0414c82a918a20ae28cfc6cb0dcd466e05a80ab0511464636587110dcd463e2ae88e2a31709cc0dc81fca31309b48ac51858dee1bc40dfc1bf03821aca686c3731a19460e24183710bba0f328c0c5dd079545fe6d392e6a2fb01fc24087dea10315f42b14f91a10215f42c38f90a10342042c08f8ea2eb034c11f809aa2e71b0c384517181ba05c405f516f86ae0a1a8b3c0dd22cb05cc05f515184d60a228a7c48d098545161359144a01f403c135902aa28b08f40d98226a287035c639485390a62102858d0b10db116e62ce85b8994f014c653513f88a21134769512f9b1e193a88ec685222b1ca4424511386e211fc1f882bd9aca0f1215ac2b50d1a0af2888c02d08a20232884c53b0861440e027810e98f300f463c50fb810a09d405f50f584f207ea878c4ed0a451d3e1fe84ed0e9e01a2179c2f3066943b6137833a8e9f1d3c08150eb8f7a0d0a874c053005143962e886550cae027a871c4870bae0f1a86fc0bd016207f400c80709bc7124c6f150d78c9e0c2c10982f8851f034c04d4287851e02bc14350d5a2421efa805c2150cc2402a862c32905360be285fc31b227d42f63178625166142ee137833ca16f199c856c61d0d0937860cc8de0a0cf166c2da4dff9012202a6fdc7110e05044e0768158821b044c00b810c9bef19843844df38e1e209a6f7c63b104d37ae27a86ad0b99379e268872c9bcb09d419d4de386f60f726f0c5970b260d9c65d83609bbf16cc4078820878319641dbc3b700360f026eec04d08c20dd41dc4ddb8dc61a842e74dd789a213e2176c30f05d9375603c807d0471374e26884f69ba313446e7c3af09f1372e1d484fa9b931c4c2c74dc78ab61c1a6e1c293062a0ae26e0c4cf09ed36fe1d785d08ca319843284dbd870e13d26ddc5a7005136e613a83389b6f210c36d47958d6e1e526d9c4d109e936be2d385a5005136ae26885449b4f135c2a34da3860a1c0a6cec965068536661d484f485df0a541774d95836608a26c8c07f00fa194a6c7c8451041361e42286da8ca716743294d7984ea0bd49144d758102034405f4d73802e076a6b8c04d013135be60e92e706ea11ca6b6c04f03c1335e06f8cd69ad7478c3e9443f82e6037c21f4d698d6e07826b3c03307ce0f1c6b2c75b00d1358e0208098885703cc21545718ae2358626b85449abb05d407981589ab3)) (q (ReplayFast.packedGroup 6 0x4c6aa0ac71124b1479e0ea86210d7a479aa09c3af09e9111e1ba8446a823133c9b8540f875e344a8f3d223216742cc421868f23cd503634692b0a817153c5324c578da216ac3594c4d989a153c62b540994e2153c5335407876211caa02d10505f609d4114540393c2153c4ef540189a213d46e993ff86ea01441dd53fd81fa44929fdc38701fa4fe69e485b8a7ef29342ab8a70a7eb4fc489253f3862a4e642c1857706864a7c8965399862a418c9cc88410af6429489653f181fa374a9f7c55714394fb6368931aa7d729cc2ab8a4ea7d327842ab89daa7cf1344029804f09f14f960e48236a7c7154c52053e194a2153c52947278e4e1b629efc29b06014f7618a8c94a16342c4924481fa772207c38353db83a232529ecc5510aaa297a9ebc1fb0c114f561c78b04a7a7014c1de47078cda1b0c3834db7852620ec6db4f9b83de3e6a9e8c6950d32180a617c15b185e0bf294ac0d925294f3e00c912685a71b3416982cea79b15544fc52278b361afc91353cb85261b1c38f4dbb8ba6173c1d98dbaa793479415653c7a5424e329e2c4d724794f0e07f893aa57b4af483153c18d9e0f5c28553a78d7e4e9a04fc04b013d4efe0cc8592a77b07549ddc293054d4ee62d0866d0c994ede181829b06520bea9dad3b51482155c52953b58ab2155452253b3809602629d8d1e505554ebe245858ea6f70c549bd53ad89be055c2a353ab83a2419a9d4c48b08854e9e30986d899930dec2498442985f056c6644b6996d20c5461752bd85264af29d2c6cf0d654e8e24584c6a74348bc154829316854da69b486daa73f4b9c2458472a73b02ec19d4d878f561af46c3539b860e37ea410c821101e49229ccc31526b14e5e96585d2a72b009400d810e897312e405f539381fe0aa29c8c6b50e1e1c0a9c7c2e11a494e3636283150e110e0e1c192e6a7171b3c28553898d9e1832967c5a10d7e4b3a6a4cd49245d4e1e24b8277270d07060e081b30b9d4e1e117802725cd4cf635f933d24754d4e9a988588d431ab4350850aa70b44a43845383874e486a9c0c17526ff03cc0ad537d81be131a9bdc79722494de63108684a6df18d42d1936e9a0f18d4683537783ca4dd64178682a54b1b0c95253738b3a47129b8c6cb0a154dbe3648602a6db1e4c153536b81fe25329b4c60b10854d9e01482a326cb136c359536381fe24e27f1c62725b53d562ae8fe29be337c47aa5361803607826fdc6b51bf5214e42986daa6bf12dc2c7535da14a4d2a968d2d120c54d6e3288661103a216c38453599b3a418a9abc3b326ab07642e85353908a488a9a5c66722e54c8e07f8942a62f14342878a3ca5fb09ac1464d8f9b1e1942977c6cb0e293e460c289329f1b06e4139822e9eb71044306863e9a2f06cc0f04d159a2a15f42c38d169eab3c347a985811eb537c66f8857d0b0e3e442768f0e9be33d5483d857f1f19345668a85811be13d562768f550afe3c2a959c611256542fe36290be995703146554d3d82fa34f2391c4850e45496e309925aa53b031497e45df8d86177a949c0cb25253e1694e8f84a30f03248c3508188f642020a6c0cb029932960408ca4a5cb039c977471780b21c5a94ac26d252941be972906ea4eb05a493a52578d72495a8c0c487230132760638c9ca29f03848a7517184de45c2989c035011533fe0638cfe90a309844284437890610da10fc47f043d15960b58564909b098c4264847805a211a15fc1bb057d4bde0299322a5e311dc98b52c984da4c4a920c17925ed45a601a92f099ef09c48694cf382f645a2676c315225933ae0bf8c5299af05cc66b446781aa119a643c0dd190d337e06c8cf292e703644b9482b818620aa414c0031051337603d86ed00fe33b48878ceb00fa337c9208cdd259233dc353869f26954d46387919ea69f0b5c8c8453f82f214fa8eac6ef23a90bbe03d807d05dd4d3624e8277017d4d2e2ee860d11354d2631a86e2a68f0a6c16751c583a247129a2d23d0e954d0e30b81cd20cd48061368200857b20343bb400b8046005c0f04001a402000400582bca68303ac00b80251b820ef215fc2bf03fd4cfe0d881fea67b363c36d533b8d5e182299cc689222a1b721e4c36b07914cde06a809c8ee7125c3b9526d835e49b299ac04f02214cc62a89330a667413482b864b20114cc62ac8a42981f038406e8590981b188c30d862d18b930266048c0d0cbe303a604c6670cc23022997c6d10b46180a996c0d9051920e6882823d10713016318862f1809302e30886230c42302a601cc050c32300a995c5bb265348d43424ca5819e32928a3c041083a451a6b1c0cf1ac54c9602180eb026a042a991c23d0b9206cc0ef531f89a2151a98ec17902250c8e063847d06454c6e3598377263316ac014514d8d7a4534383531786da11342185315867a0cec1819104a50317bc9404d79858a35e296fd2df1f8d33960b780d119c94c4e2f88200a62303cc903530fa61e26e40e889caa61f07240e689e29a9b03ac1608d4c8cef1b3c30146758cea02f433b530d8cce1c2442c87a1102e0adc34785e0a60f0fd422b8039018e11e41b592870fa6471c3e487ed07221444257472380f6016c0b48723250d4c161b584791a6e1cf48e383c4a607011c20d806ea603067c880819ca4b71afc2cd925b0db14b3e96786d8a26f44dc38352fd806a) (q (ReplayFast.packedGroup 6 0x1bac2635507805e039c06481512a0e01a2aa3c485250d551606b8596aa8711fc1b883c4aa83039c0b0815099fb0ff422a8cfca30f15fc0b29186aa7f03cc920553d82de04ec0cf474f805e1d3aa9dc36b07c654e62768390a1b7436c3de55378752195c90d553584ca0c82a16c295285954ce18a8ced10ba1f0c2c18342a25344a4917553199da4a7ca6d418790961f0c0c3834483e307c42f050db8f52436aa97d3fd09f10ade14c82b6a22b445436c552d85320c3415b552b8cae4bac2e855298c5e507a9f0c3a91b654a3e13b81bf251d4a4e23c9292a7b34f649f053578cb24d5a6dfc6551b7d32960bf8ca4a29f10448a75313818a4c4a5f9c65717e5523e366870f291d37863898de0a6931b249a4552780760fbc1b585b12a4b13b41ca552387f200cc034552185060a0405f551f808601baa8ec051077136766ce86d8aa3709c48b350d5a1aa536aa8cc25b04b20a041175517847a0d2417e5515808e01caa89c30f28455446040808708e1543e04180870a9553668378e9b29b23af2a3dcfcd28f5238e172853b11c5033e067809aaa1b16941d185ccaa170c3c5735509816a00a2a83d1970e6117fe2ff86b2aa0b156c2c955038cda2c62a80c6d10c112fce2d381d70b9d2e3e5c78bf2988730fc3368c42a8e71b4ca395385861e4e1491654ff8a3a304aa7ec215046d53ee2b38da6a9eb0a54a7a54f9875e11caa7bc3a309a613e29b2c6cf26c922ae04180852209219e43380671155539e04394e6a00f05fc17d4ef1a00e3bc41198fa895370c541878a9aa9eb0c3c17554f3815602d414254f1859e046c17054ef861a2b8a929c4d724a553b61938548993b00e464e54eba76e0b728b0c11b22c153a60ba80f3024935ce0118d72a9cf0dd401454e583de30caa71c64b04395386984800c87030e0422047978f2e0a9a29cc7a9107614e417554df84f207f2a6ec49907b9370e3628dc2971f2f4c1868b8ea9b70c3c1a154d987ca3a9aa6bd45b0a952d6e3688fcd0d652d265a48b5a96730c3c59c54d5805e01a2a69c37321ed53460e4820ca99f072491654cd815e02b419c54cb87d6101473e547b8da64d927e6c29d1f9944de05d83dc9f9b0a7c01444c1891e130273acfcd041239d27dac27b03f92fd67da89830a3a2fd27dac5170a1e26125d0c6bd226d2d6e5d0831b16b530067ed8fb5040a3a0a4c4cc01131251ec61a54c9875a531e36984db053e1aca91ed23d0da61ac416752999f824a6473454c5854a0dda000c05b0001043e028810e972b2e5418d8b4e96930c541878b4881df03bc07886b2a98702c405d81a4a9833f041048e68a97f0b5416751dfa3be488aa5ec0f50d6552ee187934a95cb182c4174ad195a20c6c572535383de2b3a960d353258135be25081810b2d10e62378d6f087243caa5cc661062a1e92274c4e9216152de3678604a96b4b8415354b399ea142a592c64720a52c4e5898553164952c605780ad067552be2ce864ca95b125ca4b54ab8ab633b2a54c6d10c09524e18a8340a487198488e9242a6eb188c3444693901a4dd2296c1d50d8a4ef4a4982930f3614b434954a7839a4ca2547c1cd151d529694f8708a2831b2438791409837306c2a885531829306e6168559183512ce25d84b3017d528e1cf84f48b7307549d885b8a81b50342da54a18d9e1acc98cc5a92631527e1cf84f890a71af442952b1a56216e2a4ec33b04fa09e4303549b8f8a1ce2410c821292136de3608db6a3fb47f441653c7862a19849e353298c4a4ca48eb54998c1e209aa4bc087017d4e4e14993929533074454c4c17871a305a9fdcd1327f63702a4ac6250d09524e6769129277540de3309036a9231674327548983a25222a46d48d23ad523e16a86e6a91b1e44409548ba8f21a22a44d3bb23ca475aa43c1d5290b4ac48eb49a393461a2215ec2bd0421520ea3c8340a46b48d4344512ba256435686a82a8a9031684363865f097307bc2f044b1896212e2a3fc0d700e94ace0e88293256551f6024810ea8f7146c5fc54798e521f02a3bc515161551d63179338a8d71a14417946b105951ce26c86b2a8e31984a0f546f88520e1c235546da2f21f4aa35c1e5214a435aa34c2d71781519e1d685cca8cb19849c6546385aa1ba26f2d1051bca0beaa30c8091059517e33a901ea8bb135c359545b892a110aa2cc84910321782a29c5a328a548ae367922aa8af09ec0fd545587ae109aa18c1b32861514e1eb8676a8a31984341544f8032009c1dc4c0198022622a26c50f0a26145c4c2512fa25e1b62a25d10f0a153006288851518014c3661b851d134126ae362930c931326ac4c4850d133d46c60408087015602dc8d85449a8720be2112c1c3044a02faa23c6bd0d821afc5c454458b42197c32754438cc21b1426454418a9e2c22a1fc62d161550f617d82fd010a50e2a1dc083010a0bf2a1cc2a1054600a2a1bc5a7038550d62558688a73f4e7c238543388e20354263543184d608a2a17c375088550b635e91f6a8571984960514d8cc2147c316914ca8531adc37782a10b4e1acaa13c62d0db94ba665b84c6a2e74ba492150d78b4219b486b9172a84b18d43745423a5421c22a10c1c9054d507e88e9222a70719549c151eb838a47aaa0ec1b703b5506e0e493baa82f505c53754198cba1a12a0bc55514b14c6e37780290542) (ReplayFast.packedGroup 6 0x18fc6958363264209c49c44d2b8d6e1a6434a86b524ca09e47ad4d2998e256646958c711a5213b4ace841b027a367a98bc6b5262e29c42898a349a5331c4acf94eb2b2634a463895990b0e04f46da8da9083a567635b86b50c8d564e638959f2b2631c4acc8d2b2b861adc02281e1036607745cb959d2b81570e35b804503c206cc0ee86ff0dfa47e45d48256ab8331c409383df083604f46cf8da91b42161c23c8523250e568e8c687f4ab3f04f4682559d8dfe1bf420a897323f2095aac9c13d1a4953ae37b859718e2566435b86b529d6191c69554eb98e2566420e8d2b827a36d2650c1d1157531c6acc86ff0dee1ad4ae0812b025a567c28b851d1942341468d8c7105c20b74162836319de036467c80751a5210742cb4ca1ab825664acf85170a3a567437f86fd1a561d4c8a180d700ea3284694816f2b52067405e94eb2a42096aa75c6b7261d34a635b86b91862074458a4ca181ae01d46508d289a575664ae0812d192631fcacf85170a3e147434a869b1a56142c37b86b914a628c4208858e9a571ae44ee86b90d6e49840b786b505c2294c2b38a5d26fe564ca758a0a9a5301b48a180471a5132863a99143194234e420e84151a624c1c695559fab3e568aae0d5c10d6a1ae4275899eab831ae4ae084eb12bd5706acc956d0d6e1ae42758998ab6f1a5437b869b0a1656dc2c7475b8eb6550aad5c45f01aa122c26155a98dee56a405f52658dee32e413e9264ab3f1ad428b959e9bd3373402995aa9a2b478c8b44d119a2a37a468855bfa31a1f1aadec479219f433caa14de98afe161c6f455bb88c20efaadcc4651ae156de20584111b9935ae063954308a235aaadacdb5081a367aad9c0cb2a4556c60c895af8ade164a6cec6c11b3910fe0b786950d3610fc05f55ad808e3152ad5c6b70d7231525dbc6b50d722dcc623831b176d56a62b69264ab4f1bdc2c985970ade12d2ad2cc330a3a266aad1c6b50d72296a4d4c50f0a2e26a2ad0ca5b2b3f03fc4f4559d8d722232acdc69d0dfe22ac43c55998c4a1adc35a862f14f112f637b84bd032e165aa9dc03d2a75565ea5b93892b2b0f5c323559383a2477a25cc6c7097144be2d0865f0c3244baac8cb8d29a120264048792ab1f0c341a0548da91a53f2ac6c1cd23ad562e13c9276a63b152c98e8544ab1307544a9558784460bfa7dcce3d07e23ee2642c019190955be1eb8602aadb07444a9552d8cae173aa3dd47b0051546e24e951aa46b48d42dd500782f2401a1c0c4d707010ade0f782b6a05b11e423e902ca5b31bb4381528386da10cc9418392819f010406752d7a9c20dd40064875899e370443a84f4a53f1af485852379b82014427a520d86360a641744bc3809e2f0c084815705f540e624e920c97df19542e94b9da072176c7e84b5797de2e7418d8b56a41706c416590f4a133058c06692b89887310c623508b8d8e07bca965089a03a3e741038fc09feb4a7c91b4ff38b1e037c2c94fed9fda3fcc84485dd21313fb68458fed0bae3fd2845c5db0bb2422a8b0c01b00e144561f184ed146131763178c5c9c8307240e68b30953f44543444a8995122b740e48a9e951307440e68a889c770114a0e4c5d8c4a187462e4d6da41602fa670c03100d131266b9810897a302247788e3107e23e8a5d7c023021122462a989c690ff03bc0844687836e35b20c7c713030237042c98597018a55bc19f85752b0e063c3b38765238e1ccc3fc91e310ea4b64343487581d6014462446879a8e1c4c2cb8baf0b2605f407584a109e6014407e857517a20d840e783030212338432e8271120e224443a887f052a1a1c41791390556154cab64ce1839e0d84183830301c205f4282848f0d72141c08d8879298a4c8401481b719c2130c22583af011a4c3c0168e3a99c313841ef83a92aee148c9878e3e97a31c4c2cb8baf0b2605f4075850509e6014404486b919c20c1c18183470212141c5e8958922c20cbc13e8279298a00a40db8e41005a4b7cabb808b07e23bc2720d2d71c77390471d52d7806e4b5c0454e419c5a39048c18e38ab13046c43c4ce18e26165c2c9848f0d721c0c1b3846304de241c67083df0752105c37595771132228c3108e86975f1bbc37686f5216a00346798baf16ee0d9aac3c1272b0b03ac0288108844f06fc1135583892a150493e5581892a49f2abfc52b02b52f460df8bd08fab48943ea557baaf61cd2abec2650fbd55ee3f88522aaf30dc423f83c6aaef00b40345575815a02ec261542f891650baab8c0172ae10bae14c82eaaae705e40ac4efb88fa121c77d5571804a0eeaa62c027004a5312ab7c1810e2645242cb556d806e0232ab5c7cf0e7d55a602281e103b6195c2e655678e1e165a647c0cd191d55962d186350b9d558e0dc827303f555868ad80452abf02bc036555daa96080407b955b81720492aacc0d915e1116622c823aa5434a849a5540d945a29cc0c2894ca75f09c496990cc99670fa465950b380b20aea2b4c569275e15124a9c9530d1650324a9d0b30db1132e02984cb03c5110624a844092a355644a9850f12a12b1e55e8ac70a222562aacc51d0a2e2ae2aabc55f02a2465c400555589aa13d29bbd3770c99512e879944aaaa71c3c37155518bba176482351238d8a448c896443f887e1234285554f8cb20a1aaa6c7870fc9552e0de81feaa93)))) (q (q (ReplayFast.packedGroup 6 0x7c041829b05fe078c46685db0c2e22d446581fd1c59233600a801f010a020c14d82ff03c6431405a80ab1232233445b81d5050a38c2296c54d1cbe02d405988690bb6246449188d5124e24842ce88d10d6221e4296833b11bf1c44a4c452d919a4b948f488b711ea543c296890a90d302d405b867d016a007c10180871c9e02144348e570bae2482468c0b5016602140419315060221e2434ce430c96395a372c0b7016a4aa22a6c54d0c1e46b443488a28a9b1b9404380850106183c4688e1d1cc2399429d854c91a31b9405a80b3010a020c46888df262a1ac4352850a91bf021c1628e7e91a3183c3728e5f11a2153605a80b3010e0074042808311be527498a8125269e1ac42a6890e91bf02dc05a86d105964aa2468c37108fe175405a80b3010a007c04186cf079a1f6439088d1262a1abc9eb48d1855e0b2c9368e1b0a763952372c6e51d452306927909890d302dc0598df30ae51b9630786e50d9202dc05a921125511b9636480b70042538405a80b30156021c0408015010a007c041860f256e4f7c43486e50df21bec387867b064e0a3412b81df1236396c7328e670e0a2342434c083010a4f7c30792b7016602ac00a801f05aa078471788d11c32239c43488c111ba18ac0e888df228223940d281851c49386600a801f03c20214041830f11e6386446248d1802a007c0f080850106247c47888d11c33074470c4e2f816a02ac1468e6a9c3338641728e2ea3d3021404191e8a5cb0214041830505f947a618182fc9237020404282510c4a246c45a821511cd3a8e312891c9cbf47a449480851cbe021c751864b1d564b5605b80b50cf547a604080b501560054042801f0c1e47a495b81e1238653cc73751e9816a007c0fd8e4d002a47a2932ceab0bb239328f4c20703c238e26ddc6551b7546ce3309528a1b7009c01282a49bf319542e64de9875e4bac6df4db184b232d412d4da5941e1554505454b804a13742a595730a89356e516934b144d34c604983050cb2096412d822301c2501c0144d2994b615545384d1b8c5255b2688c55514a9338e506855114153286506854f141d31c639683a509a64e7a623c305188e088ca244c478052055ca1e4c438aae283a61fc657076a4d5261ac2591867034c04c4bb78b4e075c6df42f785ee1aca5b8c30f294a536a5b6c30f21b6536a574c6b70d7235f46368d808c87324c3218dec951f0fb41fc8de91bb1190e1f68dd8897b032c6c4443fa64218120cac4bd18e2566409d8db5176e31c425e813b027231fc01795991b6a049c0ca8da9019601a43978735231a1fc421f838709da148c2be8db10c86141421046438d6e1ad432185050baa0f246d0443f897a31c409d813918fe049c01781951b52032c034872f231a56645b84195897a31c4acc813b1b6a2ba40ca84ed262e105c6cf419598e212f45b6819502761adc35c811b2b3610fc61a81dd1a4a30cc5478b16986b0a046bb4bb78d6e1ad496a4b719b6a1adc35a8b710c8d2db625e8c71027604e463f802f2b3236d40b78ae9024e1adc35a81a30182034406f8cad1b52100c034872f0e621cd48c691790fe22db4276931716e356d46d084790796175431f4b6d897a31c409d813918fe100c09392e50a46338c2be93811b6215042828da52a863682574c4bd18e2049cacc86b70d6a15d40cc8191032e04ec09c8db518fe00bc08d8ae909da0ff429187f50fe2463439a80690142032c9438da91eb63682598c1d114f52c6e36091e927752ba6acd8db50d3a1bfc6cf959d07be56d4ad495b7082e368412e85671b5211e49bf80cb0002338c6f28167066a366a562cb31039a2a5a482cb27039a2a4a40dc1d103922b1225ec4eb09791cae34782a6897b31c4acc84bd0e56046c35c86b716da074435a8b7316ea488c421880d23ae2dc2395c6b902362b5a25ed5990e561a6434a869d0dfe1ad435c869b055e12f458e850b0d82156c36c8841214a206c58f913d06364b04574865d05f2558c9c495031635206e35c86b5163a0c2c96d8b1e897b31c407e8d29028e566425e872b1036241434d86950a16156c35a86b90d6e30ec0e8811905260abcacd82db176e0c2c8918c46976f1a6c34a850b0ab61ad435c82af0d321a7437f86f706c630d46239123176e0be4ab19389188630fc0f78d5a986b1adc24e82712a42241c0ee8d310b0e33e2482c29318e203f469481472b3212f4395881b0d821b6442488410e521e7448282ba9867072435b86b9194124160f386990d2a241455c94190c192ae635b86b50c7d24162c18d1a90371adc34c86950dfe1bdc35a86b90d36241461a8c31162a046408d850b05b62dac14986c123660aec15c81e729ca0c2c9c48363093a5484ac48ab88e5712f463880fd1a52051cacc86b70dfe1bdc35a86b90786141408c811b05b6566c6888c3518622c545b586c105261cac1ed91b305720c2c1b19521186e479c55c472b986653942cd85e305761cac40d4d118d6e1ad46888df91eb6346a6fccd110d6e1ad42bf8df91eb7104432344bd8dee164c2ba86b70d6a141425e86471a5231c409395991a36324c6ec802f01920fc4695d57b00d112f663880fd1a52046cacd86b5028e0b6c37b85930a0a165c247817d0aea049cacc83df097a569c29187f10e6a34ac68d8c93005e03240344d2b8d6e1a6437f86f70d6a) (q (ReplayFast.packedGroup 6 0x4a024cbc9971d360fb483c499787c20f9c759498993122fd4a26851f0a32265a556c5170a3a30c2552cb57179e0c345c44aa3970e2fb41868bca953b2a745aa831b17352a7618a830f16852a6e5ab8315061e2d12497c92f153a2a9418d8ab6925f2a6c551830d155924b627e85030379248e5a48b8e923f418c5c3491b96a60c6c5cc48d9860a236248cc951158d245e49889c501fe26e248ad13f1e95244e4898f5108aa3b62489c457089a3b5a487c36b21c5243654a88e791ce36b2485c6b70e81242600d83dc920734d40ca8cc09203476442848fb8186469247cc6b505c232b247bc6b5271d23d6024811091e3013435b86b911e123ce028811091e30dd4add48efa20623a635a82e11995239e0ca8cca91cb1a6434a956e91c71ad41708c7e91bf23747db8fdf040a3a1a46ec8dd0412081c71948dd9f32082c72348d985fe05dc17c419183221642469c94714ae03fc4f248d19de6380c1048ee8919b530480e48cb9f0a389a462d36b13d522fe1878315168103e607c8158917b036ca8f48b589da0f8c4c148af8b622fda44ec315167122665ba8bb9061a2f7a44ac0d910df011c038486781b201d2432c019004e0ef2372c4cf274919fe183808305a2545c43c452d8caa0ebca88410b8c5e042a193d4fb033d078e7fa8cec8217042c44e41a38752344a085c8af03c602d40598021003a0054042801f0c1e19fc87b883f104e1bc437d8711116a30bc0d1810b05aa21e20d1c4cf09ea0ea4296410b816a02cc3078015003e007433f80b7104e1c4437888b5010a1bec4578c2f067202ac0d180870cfa020c193883f02162234432886f281a0b640fe86e500da219c73a8e170e0a383233fc8df0d9202d40598087003a0214041860f0cfe1b8c37486fb05aa469c442cc2f10f119fe364860f0cfe21d4374467f91be02ac05a828d0cfd21be04380831e0e3c3c77f88e31e1119fe46f88af002a0074085888d10ca22f400f860f0cfe076c8f886fb104d219e1048f1e8cff0054055806f01020214128867f10ce22dc44c4865816602ac0d180851e0a21944428185112919fe042808104a219fc43748bd87ae078a45bc2331e2522be3078df3113922a618188aa913b48cc0f183d70c6224022a6c30310f10a1614a90d483c7078c05a80ab114615344578285051a47c2142c8a90a9a02ac05a82850416005400f81db113a0b1c7ce48af8df6526244ec0b50156005400f889c915302cc05b80ab016a35b42a68015003e0cec43c92e5113b0a1444e454d8c1e4adc43c80b3016e02ac05a860f256e35b400a8085003e020c8f493150d4a48a41a4854d113b076c104820b1f2d15360408015010a007c128889d03c1152635b84a98cae440215bd1c72a85078e2a488a9056e078c30792330d9a554c307854d016e02d433c84a9115b195445b44a9803e02d40fe80b7015613144568915120612a473848ad915e22b472b48b7a3620e9ca8848af8bb2175c7e348ad8bb63aaa454c5490dca0ada434c08501060a6c17f46e5816a02ac307828d256e48ca2a4c2b703c6183c96a932e856f183c46882b723360adc37280850106183c434887925ca0bfc1a485490d4a48a44914869a3760ada372c0b501560054036828d0c1e51a491942b783c6183c15b86e510d221e444e80b5016602ac00a806d0676007c00a81db016a080c05b946918fa235c49488cf117a24bc49181c90cda3e6a44ec081010a195c46648698dca152444e46e5856e02d400f860f03f602d405980850106232c98a467f810202142aece591c0608cc71842b79146078c15b88ef0c1e157433f854911e919fe05a801f0b461b249eb455d83c60adc2ae86e50a9302d405b867f003e080c2a492648dcb02d405b867f124e23544908661062a3a4a2aec0b7016a19ec9b745498bb621a215bc8e7056e183c454882723aa02dc05a80b3010e0204042801f01061be437d870f04ae0c9c33d854926de080c2ae88d9117e24b418686e48abb0c3c2ae88af116e3d54456455d861e02148059023122e157448648a98c1e22a48ea80b7016a02cc043808311da2314387832711ca23c433d8549231e40da462c60f1152187437186c911d10ade30788a911de0adc46e48a9810a020c17e92e50e021bec46242b791de234c30782b7115223dc05b80b5010a23ec33d91fa918b005400f81db1bb50ade46982990102021432b825104ae23140e286fb054e1b8c3c988fb0d761b243ce831b056e23d2473c8ef11ce23e2477d1e910f1239e46b86b70c1e0cfc47988ef061a239a479c0b3016e02ac05a8d6d23aa0214041830125ca0b6c35886a51c764222473c33f016602dc05580b51ada183c468892305b62e72468c0ab016602dc05a8d6d0cf6181a372c2151ffd078e0f186e4919b0c1412b46e58dca3a8a465c6a5267522660408ecc8dcb475405b80b5016602ac3078d6d116a1b94364889d0c2e2262372c60f2aa61b9429648b5816e02cc04380830d96554ca7641e383c6183c751854d8d9a02ac00a946300d914b629686111226153c484452d922a153c48541e38a5a153405a80b30c1e078c45a8923124e23a495b833911ea0c3c05a8015003e07f40f08e49040e38d245ac1e30a5a153472f860f0bb6185c05a80b3003e247448f88e7256e0ce4479830f03fa39220f1c52d0a9a397c05a8015010a) (ReplayFast.packedGroup 6 0x376c76c825f1d963b341328ed1014e029405180e5004a005c00e82e328720bd41788ec30a7649d43ae8761238e1f9c9788ed310723b1c0d58719006238046a98bf717f9376e1338ee1023a12446ed4f0f82d6017c1628ed09dff378c700857d08f606a47668eff1dbe1034769952317121cbc39b87ff0fde157c427852b0896432a77fc4930d023bfa5c4c3df0afa06a40b4816502d63b0c7628ed101062e24a9187370fde3c3c2498fb7a2e23b325c4c12717113e6e02b857d08f606a43ef87e9109e3c3c22590cb0a561d1a7c2c2611d953ba623e82692399385e02c8ecb00fa1cbc3ef8ecf16933b440b18b488e2f1cbc8c6873107be347420884171da23b54769826506d63ba476581af0e2e039470b82711dc23d5624385dd078d385e7748ecb1a3a3b44397877f023a34b4118920510a2385a0acc1591d853ba61358ee88e4716040b28ed508f21c8c76d86671df51c8e2c081651daa0dac23c83df035204741e387d70ff61a0476f8edb1df6157c33587050a562d143918ed100fa3b0c76582f522d93c3e0d484a11dae244c23b84ae92e7126c08e82711c32005408589731dbd3c26295855e968310745a04f0784e24852782c0c9025e01a2751ccad1c02038408e8c9b19323b241028ecf1d8e45bc1ab8e758496091c863813b03492d160d4805b195a354c7628ed302ca0f848e54b3984c6538a24fc0db167104765a28ed9023a11ec0be8edc823b3a8c5a28ed903523c1c0b78ec5023a3b2402c815f04ca1f843b4817d1dba160473a849f031939d605680b9067e0a34766449f82fa127c76e41a9819603340d44cb187c232c25a2c11d1d9239d47008f051dbe2d147664f0780f605d47614f059cea380420e80ad167139d673a8ea382f63b4273ace751dbe0474764815f017209940ba817d02de3b0c76e8ec500f603247518ecd1e0e3c243b18f049e130474764805902be45f43ef8ed7091212147708ed508220dec9404f07867e343a782c18d0afe3b6a77fd0cd1dc13ba611e8d2c9ceb04741048ec8958f06fc11745f588b6130a0d4cec5195a380208ec0ad017206a408e8bf503f60064563806c835302b405c81271d463804036801917ea07ea08ec0b91c0204748ac8e74823b3ba476f8e0100ae057c05680b90baa17c42fb85f51dc23b54243817b02ea05bc7688ec31d8a09a403d80c91ace491476991d9023a07ecab181a91d9621441188d7985123b3208ec0b3193632640fc8d79059204741bb8ec69dd3380405c820b1d8e3b3c163915a893f02b405c81271d46380403680191d9e3ba424f8ec89dd33b6c7518e01195a3b140ba8ec3024e02b403680451d8e099477482071dbd3beeaa385631de71fec3eb4ee9825e380409393031da601d420a841d1daa3b6406687229d473b6c097816f1d893a4e11e82889cff2fd4ab14e75840235e47634e6784163b1c76782c71541399623b836d0865398623c87ed238e4a1a72fc41322c242e272dc6811db139661038ec6995b32b47708ecf19ee3b3272ac2cb1da1392605880ad015e02ac7248e4f9c0238647664e498be2082c76f4e4381c23b6423c847b1c772e3c76a4e35824e0492719cecf23463b1a717c04725e538b620a8b389c3b10542fb90df07b9386e00a80870156042c76b8edf00e2107476c841519da3b5270cc0d9017d385e76182e302b1380e03e82612399376e12f8ecd25fe3b2a6bcc2051d9e0b1c764437786ee43a2676cbf719da3b326b2c52b270133b66a9913f019a11dc76d8cb3056e1fb25fec3c70bb63b7a3c1c1b903620c1412c865903760bfc12881f703f2009c011815b0f063b6407093a90ae235b23c1c1b9060a06c412c86570cb208c476585d505c606a4250847917fa3b84131878307be0f846428ed297fb06e40d882511d8e07e49648edf0856082c700442b837206c41288ed908f2016c1188edf17fa3b140668ced060e096437c842b12030d247674783a40a2d4c3c1442b83723b2c03e81bb0352008c76882f906c210ac1308159248a24047614ced837206c4aac825099bf107403a4cad81ae05bc7669219002a31f405e8c59190f0d5c7674c7f8e0a420263ed321196a3b24617c8c11d952ff67678bfd04e2035c8684bfd8d023b825fbc3e91db510ae0b181671d8a3b0c163842a97eb0b1c7674bed890e0f2a5dcd3cf00e12e76207886e9737116ca174b998a82443a5c7c5051db92e269888ece96af0584a9f8ec296ab017c7674b53a38e0f2a179ce0107e23b6a02fc05f1d8a04ec5a98ecc80bf05840b281631d863b7476884ff0a0e326c64c805f2b163b2202fc5051af23b2c76a94e9027a380476d83f1024e020c02f8ee11aaa32e202fc05f2302001c6b2405f890e177403e826700b2326c64c83c7040a1f4c3ec91c7249e3b3476387210e6e2134157805f239a2d4c093813b1ace01a47628ed3005605840b281631d863b74768808301e6141c27f8349036e0bcc1bb802880bf032402f8ec50e2e03943c74b53a9d23b0c0b08b49990e3b12460c8c11dbe2d161038ec719de3b3a460cb4107be354c7698415083a3b5477d85dd06d62ff44604b4181b22ce656380749183354c76980d900fa099c02c85dd109a121c1b582af070a3b147678cdf027a3b4403a83df083a0f1c4608ed8958f04f476743cd8bba0dac24383cc8bdb17b48df4ab7881a))) (q (ReplayFast.packedGroup 6 0x8643208de3064a3b648a7865508e10c962158e0107f2302210cc3771dbe10ac70083df08223b6476d81a908fa385c0aacf0502a9008624f8ec906ee3b7c14086071db2008410c8ed5064a3b2c03e825f171e1c8e2068ed31db60f7c2158e0117123e6a192c11d07aa32d210cc49f1d92175410c4021893e3b2414085d500423b5410cc5dd0cea3b82010c3770baa127c76486071db204746f180210932086424d8ee084333b7476b847700fe06a419f842b1c02015c13389011da21c140b58749043207bc1924021804202fa303c5d51dbe04741668ee10bba3b5424689250822008601083dc893f175438c425584e209521bbc42b1c02127c7338ec885933b4c7638aa103620b241bb449f88560824700442b8856175448386068857241c3918ed5093e3b7c2158ec90bb6181e76687231daa181c770849f1dbe042c6568ec5023a029413888c1051a3b6405f8ed7067e06a423c83eb093a0dc476e83c702ca16043eb91c70ed21fb40c684af024e44fc4b9c04700d910ae3918ed50c0e3b8424f8edf0216047413d8fb5120e02fc248842b1af1241e06c8ecc8e47181c77089731d99181e24f8edf0c0e17542eb8ed50e46396a41cc07121be2422391c0db1cbd181e24f8edf0c0e3b2472c87231db2181c76480db1d9a19ac61747e79d9a3b1c335c26b1d25181e303918b1d9a46243f346078cd6127c76f865d0216018c3038839008a06c401485a90ced20e632e849f0cd6181c73f87e7893e3b7c3918ed922923b1c3358ed5090e3b4c1f2836b078e1f4c8ec80db021604747658ecd035a4c84136848b1dae1d861448231167119ae335848d1db21c8e24f87608cd73b3424f8edf0216047406c8c7c893f19ac76c841d093d19ae6568ec50cd6059476e85051daa33b45ab8ed68cd732b4762811d1d9a036470d8723118219ac7708edd092a31f2391ccad1d8a3b5c67688391da919ae7668cad1d8a386c08e88c11dc220e423d855b1d9a354c76987e7094232b47628ed507c20dac1e287d70ff6158c39186670cd62d142c888fe9183125c1388e1890733b3406c8e2c8fcf32b476285871db51e1623c83e118dd1d863408ede8e332fd490047179a7a3b722ffc0311e0a3b1406e8ecc8be73b2c0b18e02859b0b3476645ed84f617c492e43cd86e62ada166cedf0922326c64c80e104e20b341e684c309133b3c0708d0f06b2196414443cd8be23b245a08e0107be105c76d8ed300663b3c67b8ec51e0a1c5c1028ec6859b12448664155990e3b1207dc16522f902960708f06814701a4002c00503e5018e05280631dc209c4766406381f602940798ec300f603dc07a80a319363264766826b04da3b2c764815500c6230470082091dbe0b342f98ed4859b3b2402c8487248a06a40648ed91d463b12031c155014a3b341368ec900b203cc761826f1da209ac76582e501ea0c0407d807b01460b3492283cd1daa17744608ecf1c0203240318ec5027625da1e6c0a51d9a09b4764805901f603cc761807b01460554166924503523b641378ed104d63b2c17280f5060202f401283dd0a0a104476e8edf0e0a17645e7415581e63b0c0528ecd04de3b441358ecb05ca09b476481af01f602f405180e5004a47648cb822102aa192c29592e71dad03ee05280bd01e63b0c00e816102ce3b147db8ed0814b007408e80fb017e02947688ecd1d9e0b141a494b085e3347476741df858a017a07dc0b1014a3b447668901051902960798ec301ea0394011830b01f6077c3af80a5093a125c76e8ed724ea0b9417840a581f6029476480f701ea007464d8c99079a17b476f811d0412393a1e6c67d01f508be2a392e683bf03ec0ef80f31d86059c0528ec900b201ec051801d023a1f8423a80bf079a3b742448479045d122607d80f31d86059c03d80a3014a3b2402c81df0fc2007408e8475017e0f3476e8ed9120e3b321e6c47b1db2038476641df803a047406081a9017e124476c40fb81e63b0c0528ec9003a047477080fb018206a405f8ed9091a123c2458ed51dba3b5c29d81de85e3029c76541dfa3063bcc2b240fb9dc203cc7618167014a3b2402c807b014603ec16687e1239a1fec8e3811703be3b541e691811da60f7ca8a82f283bf03cc7618167004a007408e85051dba3b6c3828565210214ac29d8ed91dae346425890ca81f71b3c77080f31d86059c18580a51d92016403d80f701ea028c0728025002e008c64d8c990d66168c0538ecb060206bc17280fb10a20884118864b1dae0b343f0875f02aa077c2958ec721e6073476e870517950b3624484871c7508be2828ed481f701ec05180e50f0a47643af924502aa121c241852b1daa443c76b40a7845e4a2c11440a597ea008c0fd40a38146097401181fb0146029477082691ca9029601180a304ba02941018c9b193203cc07b82cd05963b449478f84814b0bc424d8ed5092e3b5c1b8849d1dba124476c80a3014e03940128017003a326c64c85d50be23b7c1f583c70fa6465c2ff82e3287249d405280fb1d8517fe051825d004608bc765826119e63b42178c0a304ba0074011811d017e0bc41178ecb04c23b440fe8e491c650bc600e825d0146009400b802319363264a1c84db03fa02962fd85fe8147097476482671dc219ec764825f1d960974011822f04ce3b8424b8ed709363b541b8849d1dba) (q (ReplayFast.packedGroup 6 0x9400d81088bdb294407f89de8acb26a4ad24563810e12548b2449f893e08cc7d084571f4d127e80084572009122625b847288eb0c0c1b0442b931a263c287899486ef3aec75f87051d210d964cb83f91d4d0bce32c84c285e340e419b42cd81c24372164c235094a0a9a158c6570ba10a363518d9884430854906421988e207ae06a809683bf1ae438141a988f605ac3ef415988c2111a0aac0ed02b5052e32c847280c7302c601405f81a608fc8a84021815e07ea000c0210856380476680dd1d8a00040978eda8003017c764800102b2052c0108ecd01ba3b14060842b1c02015c1028ec71d9e0b14768816304ca1f7c03e8ecb228a055419f806282b300847218ecc82ab017c764842b1c0208147638ecd047a0a1a0a6c5810ac5018e02f8ec900020abc0a587b100423b3406e8ec505c60ca476881632a69017e5fa80019d9a000476487190d9e0532000c0211d9a037476280011daa141476e816501c23b6423d8edb0b0e10ac7008403181e052c060805700be05541eb8b5f11fe018a0aacb7d1136018e0f587de80bf008476680dd1d8a038476c80011daa3b6c2828edd029603042158e0100ae175477f8ed703da03ea000c14b231a008476680dd1d8a038476c80c10856380403183ed08f24604aa183cb1dc23b5c2ea87731d96097c000816500be1c5a0a6c14b231a008476680e11db202bc2158e011936326438c85d524ee140476a8e432511052e76d802108563804766814b1d921c64367872f01ba3b140708ed9018202ac0318c9b1932100c09785ff2a460b220a5c7f50e5e008476680dd1d8a038476c80c10856380410482051dbe3b1c7678edb080604bc2c38f052a46148c0158ed309c24bdc2e48ecb18da097c76a84790002077c5a4411d89160bca010cecd06ee3b7c0a580211d9217dc38c4021829a3b64766811d0432008423e84771dc23b5c138949680430a3410c81551d96097c03e842b1c023b3c0a68ed903523b340108057023a47348f9926d055e05647708271056202fc43c834923d1056676681551d96097c0a68ed9035210ac7008057051a01f495c88070432052c08e81591dae021c05f826f1da2141476d8c7f1db90566766802102aa3b2c12f814d1db206a42158e0100ae0a3403e91cd23e649b43a4878725721ee40d781590c9609bc339822106363b42146cecf1d9a32fc5a4421982aa3b2c0d7825f08563804767814d1db206a4766814b00ae02f423a84990926126c76e8ed71dc23c3c0acc07d0e921e1c3b041558856380410287e6829b3b3408e83771dbe052c24681551d92053465a8ecb035e104426382cd1dc2453c010828d050e553c13782311da205643b6877123b21fec59c88511dae3b0c770910f173214ac2b28edc82b30a1c2158e01193608149368ec7055e091c767939105b5055613685f724b905361bb8edf029612342088c991936087c1668ee1023a32d47658263229e112c01081af051209bc10c8ed108ba118c76b8ed30906192c1b684330fc61f948f98787100a49b4110831b0ce5052e01083771dbe326c64c8ed502b2052c1668ee1029a055426182f10912112c243842b1c0209ac765821908ba118c76b8ed30c960f9c2198d3b078d0bc61b8836b1dae0bcc7694155882e3b4c1b5842b1c02105c76980331db60f7c24383c7249e1cdc0aa421f89860d94263414d8e460ddc76f814b02b23b542158e01029a3b5c1798ed307ce3b541bb8edf02b2052c0a68ed705e63b4c1b582cd1dc2121c010842b1c02015c1e391c705e2087c1468ed11d8a09ac06485f285e7105c2fa421f829610ac700811d1936326410282871d8e39d4767414d9daa0ddc0a582cd1dc2121c0108371029a0f1c3e991d9051a0a1c13582311d9606bc59c414d88560bca0a5c159023a052c65a8eca82973b54010842b1c023b6424f8ed7254e1f6439081a902963b2412f926d029a0abc5aa414b8cd6084c76a80210856380476c849f1dae4a9c3e98cbd02b20ddc76f811d04da35b42f69321218a3b8404182630c96087c761814d029623b2335c49f1dae3b5476c866b0e472bc4764466b804210ac70092a70fa647640d7825f029a0ac47678ee116922ce41378b9e893f3b5476c8479085638041f681a902b2008402b849f0cd63b2c1468ecf04de3b445a48b531c0519ae08e8cb4893f056408e808726423b2476a849f1dc2181e13880be893f11e42158e0107da06a4010805700c6047413382051d8e3b3c1ab83491d8a3b440b1866b1d96385c70191c723e60f1c4268007055e38d40344325aac62a8412c41599daa02f41448475017a10ac700805700c604741188325051a09041258ecb1d8e01f40d682051d923b3c86983491d8a3b44064816317ea09843a49201224e1e1c3c1885102b10c9605e828d0433326c64c83591d9d008624f8ec90baa0ddc76f802105623b842ee8ed50432378c1928ed9229e43046ac8286864b008497e83771dbe00841588ee1093e3b242ee8ed50baa08646f18ed70856380476583251da6343405e828c864b192c250848300660fe448992830b5e190210cc49f1d920ddc76f802105623b84133811d08223b6410c8cb50a0a3b2c76e807d0e45086624c84931dba3b5c03f87228043127c76485d506ee3b7c2158e010042339c1448ee1017a0974137826b0bba3b546868ed30066) (ReplayFast.packedGroup 6 0x4345d08ce3021a160c18785ed1e8a21ec0948df31d222e9e06d8cde97433e2c7868ce3061e201a57ac30502a62b3c2b786f50dfe0c1c51187012602037457a8ce30b060c3c8104af59c0244346e04acf8df61bd437f87011fe6164c551c16f2601288e534855114ba2826700910b1b81241e4a08937129a28249a88875120d282649c894b12cb2594721897583025412492c941120f154449f487b94ce154452d45ed99c61af436d8843227248bc6c38e430a6217b2385c9df0ce315444ee45839442154450f4547ab42252a0a9c3051cca054a21dc315061e2b3a0c3d4ef15e9054e0a98ea3060e10ec0a98a871b8203f472d8a2d060a29cc4f58a19140648bc53782950d8244e48fb858321d5054e64c843b060e054c51584d7030e0c1421d85470ab6285c6e980fd061e29c44f482951cce44ac500811b1295061e21d8d2882a70c1c0a98e9302a60c1c1828a0527e2061c0a983070ce214649f78cb7143519c60a98307285a275a0c3c3071446054e26b8c990a8e156c183830502a6061c5518859103e21149f48b15196e50fc911418782a60c144ea881f27d2277465b89d90a3224920a9c4d71932151c2ad843b060e0c1429589750aae15543858a0b10f621f45048cb7142a281c28c890717424e64429818704d219c44f683190fc2046c3af81a1126e054c0c282e11ec125d626b8c990a8e156c4ba92bf052a390c42b9139055203f42758dd314a525d626b8c990a8e156c1828da518862eb465b8ba712ea22fc7f19413178925d618284d71932151c2ad8c43175a2f1c6d28cb7174e046c8a6897499330c146ae4aeb861a0baa537c30f061a280a21dc3051cca10ec37d8e5f276923fe8458a8088771b2c37d843b0dc5207e2aa89e08f2f3a94749443b860e0c1474a86fb087618d47278d5d234e10a4732855b0c1e1e5c4f3881f11fe29bc4f148ff965a23fc5754a6f93d6377c1c385551b66277240fcb0315ee2be457d84ab0cc216749bb47978f2e28a451281d127f63a4a3cbc60f103e1e5c5088a7711ff198418788fe8f2f1e5c5378a0f052a0744a424a6f83a215549fd9485052a282a3cbca1514de074414a8e67061e27fc3cb89011931207e53d8a8514322cc414a948488771bec7328e950876152c36584d707ba397c285855b1aba469c2148ea31d4e10a452c881f14ad3a9e2aa8a6f103e29b2751ca5d0aaa29ca74ac6fb1cca3a542ad8e4e9d2b209c3078bf11bde32dc74a8ea31d4e2a146d2829514f62cc4a424ea7a4c623fc752c30f1b493a8e4f389eb0cc223fc18789d49d2b32dc749ca1f0aaa288a73fc51729fd39d618792a09b0f361ca7a496592ca44ca733c30d0532448a732c5671c9d397e43a8be09cb7374c08d80eb132d098613282611f7d39667198dc09cab35c41284e4f9aba369a724d129257d390e187885295472bac57c92bf16592a7654e8aa29c7728d43968a449c6b0c6c8964e33820a041c0144ced82c233b2426c16110991b9635c86e48a9710f42a54d0982e63422716c44d1cc92e660708b989c4f1c4c9df4cb188f232c25dcc0d91771230604388c099d303846744e1b818655da70bc70f26bd380626792369bb705d48b64d9981aa56e2112c2a1044935e61f093049adb0c1ca8c4d4d8dda494a62bc29d18ad34f60688d709a77102c6444d23899e15140ad4d1d81a2026267bc04f226133b6062818a99cf09b48b34997821204340288db2917b050c45e490f809a0dd423083ba8beb122c2fa434f810605d425a4347868e0d3a1f2c3e5121d0d961b2899707e20fa41f18e9886cb0d9467383fd07ea3a92673d06b08063a521b2c36520d932fe387858e995b195425b83a708d509e613c820099370dcc8d04c9992920614514437986f22f82643c5af0c7d2e263338b8898ff112411d4c7d84ce07ca637c107075613e2636d18b05f1319e0fc81c298cb1284ab34c638cce455c9524c2f873613d2607d11d0db1302e2d18dbe980719646d14bfd8b3612e25fbc11b17eb2d546e0496592ca536a1b2c36521192f3631c8bcc97af18d495b4bcf9fe6130c2c74bcb8cc2199c6314b9f98ca197c6334b998922131a5c7c14500e91a4e330869324912e268fe868296fb01f48ff4b5789a2470437686b91b82159ca7d8d47246e03b45cd85910e9635749a2829b27da378a5aac74b0b25069606e81a496a7436c1bf4b4981d652ca5a2c61d29012d0635a941495e307449e491c4956f3efc1728fd095434d744054379899e370427a8051077600941bc837506e6142c0be8137240e04946a6800d24ad26a618a92a0931f00e41c8956b011925de0ea880d22721cac2da4925861e44cc429884b0af625da385c30f0d7a2494385885310ba160c4bbc7c329b524962ad857b1b4e05245b649078a3244ca480c2d5233d23fe8ab870c91db04ac6474851825631e2426c1292a0d201e07f8a1e900b0a54a5a47fb874e2fba3f3c0af1a451f960118027289e36ec1de409d81a202723f1c71324b11ec6242857f078a568c29140a18fa61cc41e280a100d11eb637d85928f070c3418d8bd68abf12042bf855e8e9f039c3a74773890244223b8c2152889193e32787ad05d11d86068874980920262031cc0d00c51c8e7bd8e27040a3dfa38cc04500e516de8f285b68e2f1becad846a38d7a29a2335c0671d0d17fea4186848be7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189440242858c46377a0a9d4130d5a36fa0a7c153029e0a14a04814f02a61bec72f93d88b07166c578442f8b0610bca3b8b148b0725744b0850d12bd10be28d8511160d0bae360913a850b160c14282eb085e053c31486331a9229ca314c583050a0bac917879b109610bc28c9426885f054c314842f0e2e32dc2a7855714851c5e2a78a328c5318a40a78153146a068c9ec4629829e29ac2c182eb052a0a140a781530c524f64267913b0d46154c71d470d913a2eaa2c1c153029e500a298c637259910be0a9814f27b10d0e2a98a4485d7054c182814f19410a1607e814f02a637049ec414f82a6053c2c188ff050a10bc38680fd1b8225d451182eb09d62942175c30d06861ea417582990e2e14c40f147178df61c5a504c58f0b2e156c5044a2381fa37042758a5c92eb1bec4f48a8712ea2db40f1853114cd25d618682990e2f06042c9855b22451c361428583085e0a6447f870d13d20aa43c9879d1b862a1a386c2850b0610bc37d870d0c5e1c5a1a1c6fb0f7a215c1a18975257d1c5e360830d1b3a1b640c088410b2642942ad92bf13d51c36186829919220aa2217c285060a1bec38688ff0b0610bc5118717143237045aa855b062a44f496d8857227218b43108ae703464e845764ae7a24a2b9a579c56d0b25288e5e98af326f644940c087930b264294a55442f860a054c07e842e850b160c3868305029e23fc4f68a03050a156c4e98a231c922802142c6fb0b2606041428a2381fa37045d04285850a274a47fc70d1446280c5118583178e27ac1868df3192a0d0459887bf0c6a1e8447f4bc794460c1450c4a23860e1bec5e3855b14452f1e9a888750b064a8c182870d0b06053c0a98ba119c6274c5d6d22f22721ef48ca4ba189d627d2504c18103c5259604082508e1b046c386492594ba144c51f470d829e1c345048925129a297428b8a86918b231452e492582a6053c2c189650e1a28245d08547175a156c187913d10ba1f0ca6d812b12492eb618386fb17592e864b28583060e054c0a7870d14121bec5d0855b175b048c2f64ba1974227a4499851713b92e86724887a961b154c527470d959e1c3200ec01d02111c360a9870d15eb29742a88a688e1b04340a98307029e4d446f989650b060c3c5d089250e1a2c3457a8bc6961b2eb428a92a116191c366f986350b06043437d8307029e288c2ad935112ca1c3457a919514aa1ef40e891dc8e1b0c3c8ca87bb214a1c345f1c66113cd2e8637d8bf117420c3c950894697431bec5f8810d14464d446f98ba1178f0c3c5e2d2a114ad2eb69508b189743156c3078af518c6279257ac30f0df603fc1428181025e165c5d382c51c1925960a9830512ca2b3c6714a238b1e288c2c94acf90ea4d42537ce010211288e9a88cd710a52816012801b0221259608d8a090236053c18289371416145c50b4627823604222c1c9650df60c1c18281530b06397c6e080fd145628145118a210aa6287465b940f1436189c5124a23945635245164965860e275a429c5930276214a39ccbf328cd1c5e182815319c5160e0a983070b050ce61048fca829f0ce408d814e885f3704671414f86721bec0a78597060a054c183842f02764d42217c6fb066a165c0c0858f0ab610bc50289ed03c62862217c181085e1c5c18693592a622a1a38bc42f1406390c500442f93de10bc0a08dc10e2e42fc515471797c615445ef442f920e40f2126c907085d053e182815306721c5c8b6814f1ede0ce408d830502a60ce438b916d029e1ce41268ee3048e3d9c01b81270aea0c1c11883351ee625947b181631955259609d83388e730ce418281530e2e45b47b5814f86721bec0a785930276406c37d8339029e164c09d8139060e343c123826d18010c7603d853b09021d1a0a7c14f063a3bd419c89650b160c7437d8739028e045c47a431d8aea0ce42c5814f063a288c09b8001049a3cda511c127060a0c1c017811b0a0a0cd456780c914461d9c3b28733232e01a439289071df241846cc83e720b9241e537890714592b3e772824d1f05288e0b080c903150c7619c814f027a0c7239ccd63241247e218ece05049a39ca0a7c58b12ca0ce4093857502a60c1418386fb0462288c0a78161195600d40168137027a38520a7c58b00f6049c5678901066a3e2c0b381371e1a039c01a813d0a0a38ac7c980570186211c04583e70e72478c7c78759216a053c7ca8a6f08fe28b418e9244959f046c16d4a23824e08c408b8f8702c232ac015803502223cf24b2c339060a1bfc37a86fb099e37045fb8d13020a046c43a81350a0e21e4a628e3319ee06f46004907863627ba429c16f0bd919c60868e0122150ce60a98305060e0ce44f586fb13aa275c42989e90ce2397c086467193be370433848538df625922f6cff3033a164a19cc153060a0c1c5118acf0ab617b418583350672214c57a8a1686732b3c183830502a6288c2f683350ab6241c72183391b8221ec57ac2c526a10ce637d8acf0ade0c1c18286f50dfe17b4a66819d0b2e0ce413780b5066a1b4c6dc810d0be6133c27a8e011f9a366435982510b8620f2483c6fb159e15bc18383050dea1bfc0a985ed299a06742cb833904de0cd46dc8583099e13d47008dc1070e366407e810904a2531c51481c50b864fe451245ed860a054c37d83071446241c57a85971412) (ReplayFast.packedGroup 6 0x437e4fa855113ed41de01283d920ed4376317906921122874a5c8a4ea1af29942a98a4a9a93352481749758cc225d286ad04528ae514a868c9e715fa519459a428f84920a3a863d3191ed542fe2ac893c92f31c4c4bc50b989ae159c9e050a78e260664904496d92da143c28e896a94db295c2aa8a6ca11b153c5224f859f0a295a845c9dd0ab2276a844ca590ab2292a62fc713206d30be3308c5e978703ac0a34b6b89ee30bc7194aa59786375a54dca9b1549291e5238a5492db25b428b8b6aa10f33245cd84249883310428b89b2955b41ac95e93e8934f2ab44d34bdb8d9e0f5c2678b491b812ece5ed830d17654206012907789b252ca527ca5d0ab2293a50eca1f0ab22872836d3cd13e9291e2ac8a468ad7064c2b5506b93e6155c4fc506993ea15644f950458d9e48c2688cd1114d540de2b38bf4a0470b7438c82168f071b543c1502196ae28ba77cd42b0ca2156c77c50179ede374a805c65903bd361e2d186cf099e380468983a31b0d401697d92d09f2b168c7ca4edb8d723b6a1f9d4cb1d020fcc822500194c2154c5234fff862a37da7fac6cf1b0d3f8e26b94a08aef15dca994fb78a3e144c4cc4fb5a63218127cdc3a11bf13e3e8c58f8e9f073e0c94b481f903e27727cac3af1bf13e4e14d90d69de7351c6648ef29e1f135478745699a8e15a422147398cae1ce27c7c1fd04da094a2cac0af017a13122b5c56b0b293e2e090810898db1bec6364f879f9a495a7c2c55914913e0e01084249dcb374c7728db2934f269c28789989eff06fc1294f77a63e12547b74f73a46e04227b7c4d126393dae35c86ed09a21aca7b3cb770fb53d8e91b802889f3010c27c4f61827a0b3a198c3311a153d160a78258873f3d1427b84f5073e38ca7a2c4d309aa38cc1d884fa8b5316ac35685a91e1f38cc27b4f0784a62db412b4eff8aa6294277cc4291b55181e24e86069deb4e049db4ef38ace4f1223ac32908e93b961cd8e329dc715445304ecd83f254023c1cc050f052c265838551161128ce7668a30945f28bc5194783980e1e0c4248729146e28ec33093789a3b012c68e4ec7852647aa603cec7180d3b86911884b0f86524a76fd13905734ff46e04299947a301450389f1147e0c6c14c86c10f0621043ce82b89d8f346c5874b5d8cc220ca4b4cb5d0a2e25a244ecec714611e0e36c92230d822d8a386c70d16961c343c18b908e1b1c34186889d16c53b7612b81b716d920560df822c9017202c40a94909db7133ca504ed989aa13da517c553145d3b5e51a8557145d34be0578d2e9dab02c405d819c9da750046d54ed19616155c582471b8e36094a4c0c38f13013b3e0e291d69d9b155451a4ecb83a2166c14993cb26d93b2632c939a9d8f15445194ec581ea481a761d08720ee14ec7bb4ebb905e1a12753c34528f21a12752c76102120434078872c9d2b07e4a544e8581c24c82733c36b072138a67148e850b023a024d5c1ef0c3a26aa72fd1f50511396e78f8e0b040a3c4a727c6c1153d392632f8684878b11e41e24e3b8c3238ea721c52b02a138ee35f8e3a8e57203489c872b238938ee32f8c0e85d70a4c1754e2d905e1a22715c65904b538760b2818a9c1b166ca2c4e058cbe1a0a2d9c59b0c2216ca6f5c8ff20d1377e31d83a90dc61be46f54db9968a3676a3086848947198c251868294e729cc3414d878d6e1bbca1493669a971ae407784f319ed24162d381b10b9d206e40d89049a931a0481a4cdf8c96405a66bc6f70b1d32866da8c058c4a301264ccdc119230ef41dc8655259917ee1f085fa81ef115c01c83e106d61e14adf83928043011407b81b10042046c38c4c43860a0be25fbc44b08852f4e3258e2c907311dc22884af17ca023a2fec4d509f117ee1b58bd2822b51cca3d40f781ee06c42fd85fd107206c4022933f03fa04540f080b51b5e55a25e9c05b090e47225e5ce3309f117f62fe933f023617ea1cac4ed007a0e525e3c03d06d654922fec0450bf92d6e37c8596962b1bb435984dd89be13740144839808a07842d195688bfb06c48cc45fb808a01b4057915901ee06c42fe85f10bf655a22fecb15107217f258ad561008a01b4057915903622c540f045fd808a01b4057915901ee06c42fe95688e7700d46b540f7883601140d881e10e7603dc02280ab00da09ec08d915a81ef0e7439d827b22b606c47da85fb178e011448583ad241603dc0068b5a8e77011448581b117961cec0fe94df016a02f496b81e10b8653225e5c1b1267e103c02281e10b8619da5e3c1b1008a11145e381fb017a07843a0c3750e812f1e1ba81b1008a1cec0fe80bd03c21d061d384428e771b445e3840f008a4cbc3a086030e76196435685a91a952f1e02281b1152a02ac07583ad03c11d065e380450e812f1e997840f24352eae68780bd12b92e8638793510ace214a5cfc59702e6163a178c2f10019114e40681e52492114c91d4b8d8d7e44ba5b6c04b03c108760d7825f04392c5631b932e95cf125c2214839882a38742fb8027107202bc0fe4a99810a4d32483c0ad0176131a126c24d120e2862539c44d0c99288e18182f892eb418c853938c8043008403849618d9618fa193c1cd153105c652d85591499052609c814901ae05c419348b7916e00024afc335287237924aec0e1098d23fe5e58b9e900b2e34108462983a2)) (q (ReplayFast.packedGroup 6 0x1b6442587c31082429427194652b1e2862271c62f038e0ae4009940f09c61b0436c8841214a13a4421913928ca27ac45385510526449453484eb09ca135c6a38db7259e10f42cc8a8126ae3fd2274c6c10db22104852872689c7503c27186c10db2212c3e1958f1b49138e35b86d50e2a300a15cc1c70c5e138c36086d91082429415c872689c7071c31786c10db2210485284e328ca29ea271c6c10db2210427184e905263dba41dd3f314b91e76042808104b11c1e8fc8e4685731b0415c41c78c5e071c36086d9108644e444089be881332dc0f8cb571a25071e009862f038e503c74986c10db2212442088190e5242942048a1f03e2154451685a3144237dc9ab8d470616093421e8c4688134e0c38341c78c5e1b0436c884908122894858886109d213bc9688f6e807718dc86a401381d21e7441d801300764372009c6c10c5e1b6442181c7002500ee360862f0db2210485288432272344c6e081a301fa2d5c89294651625004e093862f148e422c01d8012907720ec50e48d999924e2a41dcdc101fa18bc41d479da76a133c360862f0db2210c89c93e927fa13da393d46514b9199636a86448cc71b0436c88410f3a0a4c859884b0f86212439488430f1637541a286850d120334332866317d21c9a441d1f91aa6096a403c9db0aa6277a009c62f0026201a438c6c10db2212c3e188490e5221c41a286851ab61a22440d41b13ad21865ae8bde8cdb0c14336483b8d821b644219139224a275a3eec30b188d1c1e5a28a268cdb0a84111910511b20552297c65525962fba188c4d129ae4c7a074c0e9129203a4188851714b20c4428f80e91476344c1c38bdb034629f492d8a7681d303a449a80e9062218bc28f85170cda2d3c4b6896921be159c26b8b75278214bc5b7466d8622147c074866d034627c2336c3110a3e03a43178d13070e19b45b0929f16c519b6689838717b6511c85889fa8a5f488c42090a51086079433693b90e0e1e94214852f1a8e2da2074c62f0d8203a43ee86d9108242947ff894c8fbb03a449c44098d821b644219139101a344c6e0838701fa49248928afa86df250c28c893a80771b0436c88432272449458d88410f3a0a4c859803a81d30c4431780e906de145c4ee85170d821b64420879d1b8629721b7c517143d03a607483110a3e0dbc68981a3281e40821b7c6c10c5e0ae636c8843038f44e44068d131b820e1c07e9249110103a6188851d0a2e294c18886c10c5e1b6442191390572102201dc03b0db2210c0f2859d1b2242c40e3883b01d20dbc63b8c788e3b1b043c386d88573147428f81a305722c2a204c51d0d821b644219139101a133c6e084f501fa0e1c8929249164d0c4618889ff062210244bf862f15d60c544db46d7844643a2204c31113ce102431786c10dae212c3e1884322720c449c9900529263112204c62f0d821b5c421913906221024559941b13cd1026188862f0d821b5c42487dd108644e438e89e7272644949dd8bdd01fa0714a958de9070e0ea45ec840917a91c7631786c10dae210c89c8beb0ca7279c256c1d127750c4e1a2812904210c4631783112486280a188c4ad127218bc36086d710961f0c424872910c621841a28aeb28ea1614066831306221c743424535a8362742256c4ad0c5e220c4ba86c10dae210c89c8f6f27262972256c62f0a6a1b0436b8843227212b44bd45358ca618bc36086d71092206436a85350d821b5c4219139143e4e4c4eb453585be2d1451395370a6a286a6adc341019a19943318be986263202592c3a32aa92bae360872691071b5416f8883050e406a441c6d505be18bc36086d7108644e432988830572212440c8b4512ea210485290d12a6e14d45874a8b894e3b42441c62f110625ee8d98b028a6b019c29a48838d821b5c3c3cedf1085102603384a70811194e3c386530c5e1b0436b884322724984440d12513c5194e3c3862f0ca6201e4ba8a7a8ca71b0436b88491032194c5a28be88f0f18bc36086d7108620348eb81d11edd1c763318c808ca71b5416f8bdb164914d66e092511d0513369b1880712f512b6a0d89be80271b0436b8843101a475c92481e510821e743d49139277a133400944a383a2073454541f19d2615d43608a1f1102220c5138a1b145a356c2a88e0503e2128ca15831f095a1d1a266d06310821b0414984e2802700fc6c8859d0d820a4c89281c71b6e42cc1b780e900261c743c384cd0a6614d4a57865315d6098c902512d8956307a895c3e71d0d44a69e189d8a23b1f9c6ba466f93e6154c4fb41f18b4219bc0f8508da11a290a638cde718e133f60618cfc8fcb007c3f2414d88f60532547c3df151d32ce0668cb29b773e6c6dd50458c6e4112772d1c11dc93a562d58e94832315bc0c84d0981be34227cdc5a51f35442e269949ea2130584948442d8dea1bcc12d842d04b134c60558d30a1ef1bbc9b343798d960de2879c62522ad33f601c8cfca1d705a4aab4225803e0892631c62518c51f9600c87e48abf05942af474f825a1d3a0a6c16502993bee2428efa951f10145474cb388f232ca30fc61f28e1311e9728c46a1d350eca244f91944a25140c28a6a9eef3e444f04f6f93ae25d44f541139ede110c05d81131eed26361c6838b13192686289851f1341138e2ce90b109c61c7a871c3d90c193f8e37691ad1fc5) (q (ReplayFast.packedGroup 6 0x29ce30b8bfc853b16ac14e456b8e2615aa269c4d329450a361468dde8c6f18dc7c1431d82d20c724edc0491d4911d631789db1a3611d24edcbe708ea027468d947114ed11d64ed89ea85a30b4423a49db813a1b5485e8c13244621243948843101a279c2ce924913b607943308a72982702744f14bfb8cce485a1c5c38f07162fea5f3c09d14f52f3e6098c1e907734e46ab8205192507d60fa8f8e9073031c41c409d907602725e5c4cf1795246e08d8726813b02749da8ef312352a2e3338a84948b04440a349c382420ed41d188708227405c6e98db306ea044a41dc83b01390a7614e8c6690771c9c08d809c8e4f37047008f8a8953015401443438cc22cb204ec09d20d202741a180130e4e1c4c31786c10db2210c89c86b71ba20c1c32b92d910750d0e393862f0d821b64421913906860a4c00986b70ab24cc4a1086ed0952270a393c09d27690d0e845809d813a41ac3608343075236cc04e862f0db2210c89c93e9148a1b0436c88432272506c3934a4585621ab4a974343813a41ac1a1809d15162f9c5224a8b8c5e1b0436c88432272317c04e93f510c10d0e317809d06863b5c255933886872f3c31786dd1082429442181e51516195c00983070daa4e5c1da8b3d0426027461083431df24faa5e7c09d20d6027476b862f0d82129c54f4b0598fe1e62545c09d179e2f9c04e8bcf0c5e2a2c4fc86c10db2210c89c941b18312a2e5828adb1516393a5e7c62f013a2f3c62fc09d27d130664e48be78a323b5a5e7c6dd108644e45e78be713912f3ea0d906a813b068c04e49498cae096a04ec09d002625e4713848f098637040839575015602bc0708c4b033237840e78303067902760d186d505ba004c389809d060e47d435482172a2a13d204ec6d505ba004c38986b7013a30648cd930b12922f3c2cb819b069a0d54673807514821c0c70888de9833004c36a82dd0c5e1adc80e8c5f183236cc6e985c50fc63812708c5c51a25317e4038c5f002538162f9811298331c74337434386863062582cb110a322c12191c267064537ae6c38e649ba327744e2941b13e9370e0e48b1a935b12848aa450f8a1e26b20fad18b03ea1c6a6dbc6d30d660b1400649a1a7024a2a4c5c9a117f6145c4c54d958e264b622b4c7130ad1293e14392988c3f3e14527861f211112c625884729b2336bc58a4d5b810a020405580b5238535263a98aa904ad08768ed821c813b027499b85969a674b7c737480b9016475a66fc6f90ba131de1d0852e987706dc6934c238c4a30ea147c04b051d26566118c150a222652526ca670aa629322fecdd10bf92f9e2ab89c2979312cc2374383894e44b20f5d39f009207ac04b846b01620e0a48dd33110751c5634184a10e2922fe4e28551138d0c3618688bf12352e4e6ca8b4d85f20cec0bbc2f902ee4412231c4630cb526064c18981130d06765cf819d0b2d2cee59d831b062a2e4a59dcb3b061e2d32238c473274611c25c0c0bd27390c365e48be7061a2e0261ac0af016219f25cacb9507d2100c7554b959d720fc48484b3d986a094a31ec63d00c637aa44cc899172a0c3c18a8b3c988b155449f4c318e1e1b9a5c4c6c3171126b628b89ac985f197c6174ac7958e094260fcc310712307a609c38b071a304a520c6ed0de6003496b8a4097bf05fc453857296df2f7c1ee4b4f96de2d3a61bc31b129930ae3678c2b16912fa629d8eb096c72fa45b1840707f6100474c48cba9b241bc84988ca983b07bc4a34beb9e8e3d2c1f38f4e922b38447094913922624547a4427f87b609fa5f4cb6317d20ff41fa8eb697d33a7c201907c84ff09fc05f4bdf817645ea5eec02507792d8e5b18bdd07ee0fe475e4bdd9d660ffc84d4bd9888e00348c9915f27652da65b48e4697ab39341f18e4a8baf175c2ec85db2091175e7ea85d71fc12dd6828904308ae3bda5b7cb6f1ca20ff47f34b6f88060fd47254b699faa0fb47ec4b63a10641e42028e9a96c33f2c95a8fa896af38fc7de83ed1f752d3e7298fe907f23fda589cf991dd608cc7df4aeb9ffa337c80f4ab3956639441f48e4c95670fc42018fee943b28747294a479ca63fc41f68ff6948311cc60e4a1d9fd20f9c7f849ff847a50c24dbd2ad033d25fe13e921292f700bc0168000831b03240c648d19cba3a843258e96919741bc754418f9196063c468494981c234ca440c881129210141fb8e7a92933a1c1fc904287e70fcc4a441df8caa077a4bac0db00e925a66a4903292933a1c82883ed208d250e32c930091b3197c8e948a7817a47ba448d0491fc2176c82b4881a0a23a041ff904090e336bc7c345fd8bfa37a2430c5570aa6297a2fec52d075e1954a7b939f009617f45db809701620354973911a90773bfc52047279122270a38ac80d03ca4924a3794ae8cc73b8c52a454b8536152c7e64013802627fc009862f28e2280a329c5671a8e135c46c44e98a5a37a46df8105020e36ba272c31b2695138e04282b9810246f2009c013057218bc7708a848573004c51441c7802629dc360862f0db2210c89c865281d337a41d78bb703b217f2009c0e9038e138c00981270aea1b0431786d910824294421878b28ca27443318dd510e1004e00982b9038e139427180e9038e18bc09385551392198c4f044e5a81e1b0431786d910824294a32883b186d138e36081c70c5e) (ReplayFast.packedGroup 6 0x6160c28a6d066e0c8a1d0c7c30efa0d041a283a104210fae0e483ea866f07249da844b0c3a0cdc1f5c82f106220dc3c591390ef21f0c11d9421055a08441a08345052e0e860948163193e155494e43379c92505a191c1851d260c1c181881f1b4a0a544e48a6d28421e6440e8771282d06160c28e93060e0c0c40f8ea31b4a27241918d1117ae34a431781c923bd0c8e6d282951392479c69492b70c1e521ca0b4185830a0c260a789c8830b08c419f86fb103e0c241918d1103ba346c0c28d292932155440f8d1b1a520724118833f0da225dc3bb87bd29a20d040f3830b268e0b540869323050e3c4a0c2c231067e0614184432384620cfc184829b0dfe4f642d18d4c830b207c0e4829b0462294c40f833f0dfe1bec9ec8d4d0b4634440ee8d1b14b624045f881a1188a28cc28d81851ef90ace8948a3084fb151c4698b8d247105667e68bfe806f1a9c9ab8657006e3e6ca9685cd074e05644da91f90fb5056637a815900e22254057856104ad056637686a70d3e1edc0ac8429221e116c9738bb116f2125c1f5860318122e2a0acc00d1ece468c10b40378cae056401b823d0b92090c7ff8472806f1bbc0ac8f8d0dea1bb435586a70d3e1aa4225865704623fdc1d383a111061f5457f8b3700b209f412d891116ee00dc22d938710522de45c58169064509f611f87da82b31a9c9ab86f50dda1bbc32b827d04b243941e781591aa600346798b7684fb1bd437686a70d3e195c2e49511158609f412b8d5908e62b84887848b01c22e5c5c58b59017e3a143ea8b4704de2cdc30687d10bba0b948e8427d84fa26d43b787da84fb1bd44da86570d4e4d5c5618093200609f41b185c908d60acc19b87db0d561a7c37791f900da3d849c1863b002619d44918dc4866f11140108b8a856726d415986ed0b9211ac887922519ba19743ed8d831b16340c6bf8b211af6008402d836b07c242646a0924f1ea909f637685c908d6443c4da922519ba09f419b91a91946360c6c58d03221235fc6a085dd019a17ea13ec27d2959400e4da8fff972e1f6a561c6a726ae2b0c4da87db015a04640364ac38172172437a844b0cae095c6ac847315c210a45cb8b8b12222ec45a887d5168e016c243803904c623ac56190d3042d3816269830525163814a1e4b05a83607245824ffd8c7e317482b49b188b642d42fa8c85076e55c49378dd2935f0324640496f92de26bca2189b09fef1adc2e886f30d653fd693086210a8d3fc661a8074971f035c5c74e418a16136c3c74e0d8a8211026fcd49b0119336635f8e0d274d2ebe00c8bae956701f466c4a479566291a564cdaf1bf12b1629d90ea92ff3b7c2a3952911891c363868e4115911c360e88ac4815325fc386801b1fde00940138ff516ee02a47f84ff580363fbc3ed4ff1a9ce2ec45a883e3170925fe00d8fef004e3fc2386c01b1fde009c7f882170dea1bc437780251fea25fc93c8d550fa20034a56870d04e21e3c1b14ff58d4e1a7c5c590e318113fc689387da9fdf1bbc8fc80710162036c8ae8a4098ef1b5463b809c9f9707142974c6d8dce50946364fc39a2613dc1d18b6f16913ef631a8df29f7718747dcc1ef2b22506a7c7c9771d75203e0e882370f1a448440794210d1e4712252c1c929fa1294a674b5796ae3ee420183e91c712dfea858af696e707640eb802892e30b6436682e092db25c44b68b730a222dfa180d43906013e1e8128e6b04123f0a643c45707c2321a7c2c6b30b82002a643c73d0f96471c1b58785072617546434ab18df211ca251c4a315f607245584f838836545255dcabb03922c5a5b1c081010e11ba465cb631a32232a7b7c33500192d163898794963b075414a92b090132d14404912492cf259c5958511163925c64b689708a0f13fc28381b68a07140c27e81b69e9311dc226884e9e8f092c1434f2d817a4b4a60ecc1d12693bfe03a8ba701ae559a0d2c1a50172316277cd563240209425eec01717b93b8e03a80db2a893b86a61937c9bd3015c02d8e7c97df0ebc5f747819bd2027224ec49d0f011e9631787a49dbf231433388d289f301bc98184f89253042c0438085266624a210cc219097d3b4675284d509e93b1e111829c9d7b462ca6f82f89d7313d41d18e329d6f16947544eb197e600a40ec8dba9d5304840144ea58cae169c0eb85d089ab1ab461f84d49ca306dc7284e9f8dda3b22592cb251e1d3a663668c3097f7186c5fd4beb97d634a2741c4d10dda1ae49f3941c9d0308cc8014e7f87420ecc7e64c618cce318273dcc5d0c7e3eb2727c287180a191c7d64beba812379c9fb49c99c9e2722548c1d1039a2a4245bc8b71e59253e0e681d1129d24565f589149ccf17cc8854c178df21c041b34aa1954216ca1c5c38b182d39460df8b3c90c321848464e4f8aaa2712726d5bf1ccd384606d84729c0b1ac491b47158cc21c524b2c08512c9378626a8b6a9ba3011c1de4d57818a32ba287c50f261934e663f8cf699cf191c6fa4c7f804e4d82215c6d51cfe10aa633d3bb13cd2d760ee84748c4318845ae4c5f8d82280a5aecd1b16ba27aa610c3070e2642bc27a4b5da44630845ae88489843346c4f34c1fa27212b24fcc9f90a9e27da60cc6c11d8e11d2609c2eb16f52ff60a7830897cf0e1c6d949918cce29ca4c6d0bf127d261e4c889990712261a4c0c98d1301)))) (q (q (ReplayFast.packedGroup 6 0x11842258fd91fae11dc42e8e470196100c3f487ed0fd61ccc65e8ce100d23e6400389b5048610cc46683cd15d5217602880c1081e01c23f4cd991fb203043a48fdb029a15d406584030bf511b62308fd708ee0f7c207840d1c8e3f7c06585fb0fd21f7c12e846d2981213e1fe8fda9073452472345fb889611842fd84ae805b030c0af8e1b005a1cd47ee87691c390e067ec8e4708063f6a01ccf69007205342ba815f07fa20a467f8cfd1c36112c7ec8fd70e6a122c3b48ced1f02162c3a586d3070253ec865850a9053386c0618cfa900703ac47a47d184ba02fa3b0ce4702be386c46688df136a3baa301c4511dd500b6066815f005a386c398873523c61da4046911119da112c40144f98182112c22b87491dd511b667888de8803191c6028fde829b05340c2418d981219d47f0414d88da3f6c3018fd9018205341fa840108063f4c7ef8e4709e604d427c414d9fb6180c7ec846d0ec23f542828fdd0afa057c4c281351c8e3f6c3018fd90806032c3b08fd508da13840af85051fba15f44c285230266046c3fa87f90fe22c2c7c08b5f0ffe1d9c39a8165029a33849ee818c8ec33f6c3018fd9018220a47ed86031fb20fa423684e102be261429181350fe24a4c723446d8c0611b43b08fd5196e0f7c7ed8fd909c2057c06087491dd61f447e9841b1c8e4a4c3f885231053161c2be8f811fba05cc099819e8fa332c401c84571c991d862068d1288db0f7c7ed86031fb213840af80c11fbe042c2368cb70e923bac3b083d11c661f443f887351c36391c2078d128fa3057c6a18d450a4614942be84750a063f723b0c135084d11b63018d13075211b4a2a883f18ba3f7a236c46d1a251816ad9844d06da4aac39846039a26180c060860509161312302c6050832391c1ef8603018234ec7ea8fdb09c23f5c3b08fdd091e13123b0c37102be1ec41728f810ec23baa3b7d5a30a49181625f86038182180c7ea848d25d1180e6898fdb02be119422d8eeb1fae125c09a89a4892f391c172c3f106e211fc95d8e1a82bf057c7238fdb025a3c84093867082bf057c7ec86051f020b942c58fdd1fb6049c4d28fd3110610742098fdf1faa551c3e987c9189e450c79095271f3103c6086810901e213d2172c60521ce3e020d3cd631286483a0afc15f024e1d4c0d34049809244320d3c15f0c0a3e041728f21244201243b08e47092e049c060816f19ca069c610819e892f057c3028f810182350c6a284970ede3c8224bc1270ec248842348aa288db03044b9435b88a2433a1aac271092e14da172c76f1c8d06a68dc8d3882bf057c7e980c1024e25cc0d48e46848308c441c41a99fb604b4ac28f2082bf049c060815f07be0fe403a8e4682bf3bac22b8387094218147c087d11f82057c05a8cdb05ca31620afc6051f02207c723805708ae031c03c81271a86351466d8fd1035208c469b873f23c61fbc4278575034a0d6c1aa932702be491413082410e0506a609386051f02336c7e8881f1c8e015c22b80c700f2030423687eb0fd232f4144825d04d609c43ef81a91f7e3f840b38fdd17a6180c7b4446d909e15d44db42e59fa2020c042808723d23da47df846d05ca23823e8ceeb0fa201140218f991e4220a47ef85b108ae00e442e87cb072e13b47ed4883824e1e5a42ec73d19391eae3d587c69053049c0608075082a3f6c9838fd48fa3049c3e8481f88fa11ec7f0951b1fb91f46060806c8f6f115c4c746058c0a3c840958fda8f2f030403a46058c0a391c3b8c0c115291dbe0968fda81831edc05580b10ee202bc0608f8122ce3f022fdc4771fad03063b78e47005a3f6c3b887970bf63f642c38f05025e1cc439a91e30ed233b47b4881f1fa6030422584510fa1207e3b78e471fb600b43cb8f050e62478c2fd8c9d1fb10306060808c90073da43e8d5831fad1eae8c68cb08ee317ec7ec8fdd0ee215f47ed47719fba1eac77587711f0203747e047718ee205942fd8fd908f61e5c06080b10fa21fb440184af0896114422b8fd71fa63c2493e47d1805a1e5c39987d0903b471c5f647d595ce3f823e8cf051fb51ede77587ab81a63f023cbc5fb1fb23f6c20187719c8e1dbe06c8fc08deb0ff420383f11fa63f7c1e68fd48c9f14147ea4605825e3f6a301d53f1fad17ee0708fc088d74e047b443a199aa334c38142e98c223e3a14bc1c91086212c3c59139052e08ea10ac2150cc20ba432787af0d160e82222c1cd0c4a52321d0c85d1bed0cde36694be86473a945f9863b289d0c260eb81d91b210886302860909364b120c2c185066e3a8a0c2c2211a22188469493d90dda4ed4a0b81851d263b24a5389c8830b3a8c0c2906d271a08848798d1084430c8c9da86550d6e0c24694871124b236949ec86ed103e3b244e48ea3030a41b4a0b82210f564484a0d43378cc2505a191c1850646004c69443239d260614836881f1d460c549da865527ba4a840e2956514d906160c28d29061318bc7519471282d06160c28d111d46505c330932903a2207a0c2d3d90dda06149da86551d4637ec74988ad06123e6c1918a6d25420c2c3cb881f05360bec19b81571d622722191c6550d9a1ad43768d070b4639fca2e43098d6a4f643768185276a19543818ea31bf63a4c36686350dc229b4950830b0f2e0a6c6369346830b207c0c28308852f508415682970741) (ReplayFast.packedGroup 6 0x57c245848d1fae444c7ea408d8eb601a2016c2311f820224589826b01820a22007cfc102920e040a4834f0462391c1c9800f00a6001c790808d01ce3da4041800901ca3f64063803502be03044148e1b089611443998fd706ea539c70681b31fba3efc23d802d1f020d541a68fe11fa205ac55941498726003c02980071e4202340738f6902ea3f6401a80c1177e3f7c038921907be3e047ed85870d023f847e088c104e23f5c1208288801f0224060800f04622c4c8a88fc0801f3f6406380071e4200d4045873d238e0e647ef83930292011c04680e71ed2020c007815f018201c490c83df081e3e047ed8fd50b0e32ac23c83c702c605942eb8fd119723f721ccc149072603046a7414982920d3e723815f0702211a046c393000e3c8401a815f07320dd40b4808d1c8e20a470d884708961cc41189179020613841a7814900a6132c1dc85c9084d0d3e0038f21006a057c1c9839902d202347238829089633220a4c2310112030494c9151162502361c980c1173a3f641c98fdb073205a40038f21006a057c046844b069e040c3a687550eb21ff40a48fdd0afa148a0a4c375000e3c8470695811ed214acaa0927b1f02059c0a48fd0869f3f641cc839306ea0234225804709c20ee420d8fdf0d021f52046cfd91faa11e41c98fdb073205a406380071e4200d40af80c1011a1cf439f91c70ea21fbc08184af196613842be8f811fba0f2c2b1834f08363f7c2eb82711f810e667ed83931fb2001c790803502be03047eb84510732391c1df83df10dd0efe1c9815f000e3c8401a8fd91fb63f5c22883991c8e03046b58b9d1fa90e66201882887273f647e9839307ea3f6a1c9cfd91fa6057c0038f211fb60df664e873d0ea2031c2768c79001e1eda1b4c087000e3c8401a815f1c3620a422590cb1c1a14ac0a88f68805b1604016435b9b8237721a7cddd1dd60dd47ea80071e420304023806f0772112c7ed81391f0245a45f28cb283a70fa47ed416987be0dd4060816903a617d47ec41d389420f7c0038e2f070105a61ef80c108b621bc1c04151800e3c84073872f0eb205440b481671fba3f4424a81d28487001c79080e702be3f6c1218c791c8e09547e9432f818246ac24580071e421d743928fc1196a09bc55b425586ea011c20c92f48487001c790816111da3f6406491870e9e3f747e98505216a3f5429583f11099063629590b4829b122c2ba8087029a3e040b6818d02d63f440e9d1711f8106367ed848b010e3f0405291711fc23f443828efb17363f4a0a6c079090a016c0af80c102ca0314640825d02ea46aa07dc5751fb6001c79080e7090a057c875852b216a3f4caa3946d18f100e608580c10d023f0412a8fe0806756cc9398f48800f001c7e980eb00663f6427c8d13264a391c0e9818c8067001c0198d1301d6001c7e98fdb264a391c1fe8242806700e47ea848d000e3f4c7ed814d0aea057c39a87f1006603ec68993251c8e0ff4293832f0c5e3f7a197c0071fa63f6c0a680391faa344c9928e4707fa14141ee80eb0bd24cd408681330236164c66f878281f700e47ea800706fa13d450240338e621f2401c8fd5000e3f4c0a680c107be104c25b84111c8e1d247ef86eb00663bac07d836906f60f4c7eb845518520e4a07dc0391faa10447ef810b082603ac6a18d4501f61ac43528cf711bd03ee01c8fd50826391c060814d096e1d2477580c308223f7c08580570e6a1da4397857502be0cbc7c08ced1ed24e041a7825d0a0a3f741ad80fb0a863f5a1adc14d270200e47ea8411082612dc8438544865f12340b785370e9604cc2c5858d0bda142419782ce856f123420890f88487057c70d818d91ea3baa09fc0331e0900e601c80071a2500e601c88031dd500e6121814d027e3f6425b80071fb63f4c1f1815f264a00e47238fd7018611fc6b385d50319090e7ed815f01821d2477582431fae4c9424b424381821d2477580399fb6001c7e983e302be4c947238e1b0e5e4634aa38fdd2a7e00e209fcfdb000e3f4c1f1814d0aea11e427c80c71cc212ba003c13f1fb2001c7ea8fdb2292391c1f8813f1fb245247238d991dd601440af8e1b0e6a1fc412184e124d1090e7ed814d0aea057c291413f800e3f547ed815f01820fa409f87ed0e660adc7eb82431dd6386c54a8e46848711843a4413f800e3f54121813f1fb60fa423c84a100a205342ba815f0ee2391c06587e9095e3bac2258e1b2a3a0efc39a84270fe2172423a8526827f3f6c1f4847901820dd49ca8fd7056e1fb41ad8e4710de04fc1cc8f811ae2180c659435b829a15d406587e90c0612ba15bcfdb07d20ada121cfd51fb60fa423c814d0aea0304121837509a63f5c6b88eeb018e0d6a121c4f309c23f547ed83e908f212840a6857502be148c3fa87f9231a1fb4aa18fd70802159c1214401a68a1642121c495088249fc2258eeb018e12ba003c0510182001c723840f026a01ba003c0eb029a001c7ec840b26a223cc279824328261002121c40b091a03042614007800e3bac0758051029a074c22584511fae021c24994e72196090c7f086811fbe103468688f31bd63212121c4a101823f0413880bf0ad6497a0e9c15f1fb6100c70d87370fde1cd43b480c3029a15d4257847b08ee3f747eb9241010e3da47e08ced103e3e02003cfdb02be03040e987491b32)) (q (ReplayFast.packedGroup 6 0x1bd4723803522923f4a01acfdb005a3f741f1864e805b00247f0808b1fa2058c7ed8fdd01f63f5c03f80071e4203040168e47005e032404d80f2805b00247f0808b1fa23f74060803500b600b404dc26102fa2a6202dcfdd00b6193a01acfdd019a03147ec8eeb1f8202040be80a4805b00247f0808b1fa23f6c0b180fb1fae01fc92291e30fbe1d8c0168eeb239a1f2c0af8c81191e15d47e08fd91732451c20c8fdf027e3f4a016c163000e3c840af800f262606241188fc1067e33a2004c08b1fa2058c7ed80fb1fae01fc0038f2104d200247e9809b1dd600d4062800f005a20e4079c057020500b67ed8fdd005a0544723402d81363bac00780071e4203140458fd104d2058c7ed8fdd01f63f5c03f85051faa016c1f792451fbe478c5cb802d2625026e0048fd31fba026c0c680f2820745ac782409b80123f4c0458fd104d23f6c7ee85051faa016c04d80f39b323f6204dc0fb1fae01fc06080cd0b0e42643f780418bf635c2004c08b1fa209a40b18fdb01f63f5c03f80071e42057c1c384ed0136391c020800900b63f540b08eeb01e6040c2268fd909f6104c47e410381f63f5c1b680071e4200f40af83910f9a0574081416188aa327a020c0fb1fae01fc7ed808b1fa2058c134809b1c8e001c790804101e63bac06284551a2a4912079c3df23f1010607d8fd700fe3f6c0458fd102c609a404d8e47000e3c84276838701e603340628fd91dd63f04020914708ce3f7c09f87c7231a0f947ea841317523e642e984fb115d04fe07d8fd706da001c79084ed007a0e541c885b108960a3c7cc40f381f63f5c03f816304d2026c723836d000e3c84276803d239a1f2c1c8844b08aa358c775409b80ae0ff4064916b027d022e7ed8fdd030203ec7eb80071e4203040bf809b091e43ec7df808b1fa600f4276836d02d2391c0a3805707fa032409f872f0e621ccc3e287c907221154775808119723f84559843702c214ac7b48ddb01e60cc467a4169800e3c847ed808b1fa613b47ee80fb1fae057c06081691fc2329465c8eeb0106115464f80e71ed105a60038f2101163f4c01e8fdd02fe030404d848f21f63efc07d8fd704c63f0465d808301023da4775885f08aa23aa045c09b10723f747ed808b02a30fc4327408b8192001c790802f01363f6c782873123c63664775808b04623f041378d2c81373f6c7ee80fb1fae001c790815f01823f6400780cd0b0e3bac0408cb91fc20544723802f0066100c7828fd30e5e1cdc026877f0fde3f042fd809b22ea0a3c1188fbf1f3206b459c4151801e3bac7ed8fd91fba03ec7eb80071e4209047ea81511fa611340b4824282a33f640608fdd001e3bac0408cb91fc21a047ef841b02a1090e226953a82a3003c0a84241818202040bf8499017e09bc7e0418d9fb60fa43274151a3f23baa0a6c10b01821a047e086071fc1052629592e681f7053477580fb008206347ee81511ed23f6c0038f2102be030404c845f08c23f647e983f50afa13b429180071e42039c0af87f722f231e207dc18d1fba05347758fdb0852391c07d8fd91f82117c0a4828f1faa0fc40038f2102be366423a8fd309da1dbcaa3418d800e3c840a68eeb1fb6057c120844b08be11847ec8fd3031a391cad987310f9254ec327418d8482053477584611fa6117c7ec844b1fb6001c7908243031a3f52121c241029a3bac0038f211fb611847e984ed007a117c7ec83f509f6112c0a88f6901ce057c1218f9918f228c43aa84150f9e3f7c2d883968487053477589b51f810906120801b28b509060a68eeb018202620c6c7ab2a7505460a8953f1fb905a63e587ed196505460a68eeb085205447ec80fb1fb615f423d80071e42057c6b1844b08c23f4c01e84ed07ea05a425787ed0f961fe41cb86210a5105a60a88fd9085203ec066834f1f0103ee72380cb01f505460a68eeb0182122c22f80990036110a0a6c1511f0205347ee834d02a23e040a68fdd000e3c840078fdb01ce05840be832f0ea221441218fd30eca42d48cb8e4282a33f6c04380071e42057c12a8e47018605a47ea83f11c3609047b4874f02a2003c0c68fd284830954723815f1fb605a47ea83f11c361cd43f887310f921cbc8c6842904823f740038f210a82003c85a8fd309da0dac94383c90a4a0e54243861319b105a6214825504823f747238fdb02d20d36a9f8f6882d30dec06180071e421d3c1b481691fa5095612a800f08260d321bac0c1173909567ea825506ab3f6c0038f2102be030409c806f008e3f4c27d88b484ab3f547ed80071e42057c1ef800f04aa10747e98fdf09da0d547ee95470fae1fc4317852486ab04e46848bc109f618bc4cf434faa7e43bc6e490e6869b04e43cb414d885209040038f21006a3f6c0af80c1018a05942bf8caf001e062c22582550ece3f4c8e395471faa104c0a642419c8e030c07d414d8926130a0a4c45f2b5610442098fdf1f820a3c46e40fb9fb63f5c0038f211c8e00bc0af80fb1fb2100c03487350fe215f40038f2102be13ac29140fb9fb6391c060848b01f613140038f21005e057c0a440fb9fb6001c7908e47005e057c07d81498896117c22d8eeb1fa60ff441440fb9c8e03040a4811d0bea233446f840b051e3f54775814d01f63da20a4c5751fb6001c790802f02be3f4c1fe84ed1a5503960038f21005e) (q (ReplayFast.packedGroup 6 0xcc01ec7fb013a00b40d181708073053c4a44033804241140228039011a103c2e58033010a02d405b8c510cfa053c8f882b90cfe046c43c88ab23d21ac414886a50616142c2ad803d11aa448c49340418b220612019c033011a0ea401c841912f20612019c021011a00e41ce803316e6103c822802d02360a1c00982db14fe010480e85db2029023601c808d008a007c0428c51029e195c15c95690d5e046c4548878811b00cc0109045008a00b46d78ac90e72068c046818522964ea46a3861f1835023635b8045006636bc2e681a3083e0f4437c86f3008a00a4281858f030900e6019804500da02ac6d780390b9a068c37c80db2286022e2cb8184807300cc022806d01622aa40109045005a0f7c20783a70752043c3a0803914fe18bc4698f38807301b461a80db0ea63fb430f88ff0c3a00e2019c021208a01140168033081e0484045808d022e01b416f8c3500790236090801314fd022e35b80450066103c09085cb075210640109045005a045c0368aa9228630d40458a7f05ba073c8ae87e30aca25a2045c5c30b961adc0454039807242547af873b1df9022e022806d186a00840578aa90ea635cc0a78d490ac2531c16e803d806a010201ccff9213e17748474035aaa22242019c117004200cc8228045005a1d4c0368aa9015e02c46b9814f0cae095c1098679034603c401a88ff0a8e3d0201ac62f04fa3cfa019c121005a045c16e402d8d96377c6f98184801302bc138843e800f00247c08007089600d47e9803d0066102c7ec80fb005a3f5a003c15f0082391c01983df000e3c84017803d006a3f4c2058fd9019601a439b87ef01f63f5c23b840d1fbe3f6c0048f81095e15f47ee8173029900d67ed803307be001c79080411c8e00bc01e80fb1fae057c27686051fb2104401a87310ec100d60038f211fb613b40af80411c8e03ec7eb836d007a00cc01783df0c0a3f642088fdf04163e6406087c90722112c22a93b31dd500ce0208e4700663f4c42780331fa600f40048f8101f63f5c0038f2101823f6c27d84ed0a1200d422584551dd600e42268c891fb100e62258c3117f2347423a403582be001c01984fb1e423f4c7ed84ed1306010408b811901f63f5c0458fdd09020db4723802f07221f1c3e284310ee614ac0ad8f68806700e47ec80fb1fae00f401a83cd1fc2120c0208e471fb6100c0458fdd0afa00ca045c505007900e6060803d091a03ec7eb8035079a3f8424180071e4214142808fdd0a8a131c2ba846b01ce2b1201ac0391fb200f48608fdf0216010472380091f0205bc2828035107e022c04680a5119902367e88fdd1fc252dc38285a3180e3042045c03d091a3f7c085804100123e048b888cc80733f7c01e80091f0205bc01c4041807a0dd47ed80091f02001c790815f1fa613b409c84fb127d00f67ea80091f0203ec7eb80071e42057c01e8fd90082439c7238b69005e032c0464041807a3f640048f8102de3f5407d8fd70182350c6a28575008204e40d38eeb018e1144ade83df06a9010601e8fd901f63f5c7ea847f1c8e2da4019403d9faa00247c080fb1fae001c790815f007a15d42c58fdb1fba010404581391c8e0b941f88eeb2a8636643eb8fd30fe243c2045c0fb1fae057ca748d471ed214ec4a0404180123e0401e858b0236001c74c8f210d42370491e86d3118a151c18587a521563b7a01ec0091f0203ec7eb8fd506e2001c790815f0182439c723802f1fb60b941f88eeb2a8602846cc87d70f923f4c3f8953b09da112c29293b308e900ce0048f8101f63f5c0038f2102be00bc065803300d23f4c39b87ef095e112c016c4511a7a3baa007c58b09810026016800f1dd600f400480570e0d0026004802d1fb2160406680fb1fae12040b2807f02be3204016800f1dd601047e9804d007a020400380c11a86351412e809b020603947f0808b1f81040e0168fd91faa074c07d8fd706e2471c01683c51fb103961b98c75079a126c36785f9017e14043598123023e3264a1c81b50549026e01680091fb21604066816502be1d9c0c5408b84ba00b40078eeb00823f4c02680c11a86351413482631fa23efc8ba823f08d20d1c1454041807a00b40078eeb00123f642c080fb1fae057c0198706807b00240168fd90b02033407d8fd70902001c79083df00823f4c01e836d089a12bc3f687cb2a723f6a020c0411faa00b40078eeb00123f642c0816501f63f5c03f80c1081e391c02b846d1ae101061ef802d001e3bac0048fd90b02033407d8fd701820dc40458fd3078a471c3f68040811703ec7eb8371001200b47ec8581019a120422684af0fda471c1e2405b88aa4a72016cfdb005a3f4c07d8fd7000e3c84004805b1ed235940168fd300123f6c0038f2109da15fc0af808b0fea026c1ef852281373f6c04587f5000e3c8407d8fd7001200b47e9848109da15fc1b6815f0182157c291880107c632f47ea8431091a10d2045c0fb1fae00243ff855e80b7039c29d885125da5502016d1491c8e00b47b4808302ea3f6c064805701f63f5c004848102ca01fc0af80c10afe03943e889ae806b101c7ed402d9c8e03240038f2100ae03ec7eb80090902059403f815f0a7655043af87590fc21d8c12e8189067e343c7e040099fba03ec7eb800908fe193a004cfdd005a00240c68fd8801300247f08fdb005a) (ReplayFast.packedGroup 6 0x5b488e42698d8a00d2132d33f1df1098e1d48ed084c31ae4880400f81be003a12fc5ab1d9903a629680e884ab0dec249930910a9090e33a863c84831bb45ec423f8c22114a11bc4d70ad10856a8884b083e710ac4ca40378de200da0efd3910309074e3898dc10b26380488641cba78e279a0d6c59b0cce215c42c885b101a205c39485b30bbe0f8434141ab83562cac0d686310c4a2c2c0168b26835b074c0e58af906061bbc0d58b2b0e2206b454989e70d0a20bc406958d030a2c9c0ef93e883a7074c0d58b2b03962be454989e7141e111459387112691074e594861d03562cac0e58af9035a279c89a8db915b5072e0d689e703562cac19f828703962ca42d0861d1c923a9c418881709723ddc56d82d528bd072e4f38a93035a529c59381ab1656072c318802d1615072e4f38a93035a529c59381ab165618d419f8287030a3e541468b11097e2c2c2539030835b0d0c4f341ab93ce46cc59641a7863608520c6c53f05ed062e94280752a2a38420c4c805245905d60e48805284105a631281d1276216ea0b3c62b00ce0744108872b0eed05868c2825882bf074497084ac82bb1c4418641598cce1864a0f415192b22a5c07f8abc829b13344eb41479b7e027209fc44b08e900b631d802c823f1354a09403385c200ca081c0ef132d03ee5398dff258d03de1828f9281e70ea46e5804f01e103960c08344819f013c62440cd85362682063d223108644e41568806818322fc3858dc321bd02ae196929a814b0c9c56581c91665028e3868d24805f253c01740a18e061a7417c409b89a63d8a043c5431769020e3309172807f0dfc285403d8cbe36e201ac315284500461fe84031f4243047d34005850e07749878f9d05c20a1c0ee930f007e001401a80111f3a0b6c1578e4f07be3eb473d9227024e00f42dd8fa1265648d4409840d083611f43be8fa31c620f2c065820d0fb2493c13387210e6e028a01ec03d0b3e16d4409877d0f2208340d78236807b049c7ce82db055e3eb4041868b0b6a204c406877d105e4de4344803d0421020e0938f9d05b60abc7d68c0f153e00f409e8e30807f001401a8011261e254c4dc403d8baa11f40658d672b663e8c39785f70ed631f47cb4011800a00d40ee8287007a020c31f86470baa004401f809b010e04ec7bd4087800a00d40088086813707741438f9d010f128c1a287bf108a488c53d403f83ba0b847ce84a3005e0d143de87bf2272211491186d90d1a00fc734812d05522cca01fc3df08362e9c20a803e8023020c323803d000a0774143801105c23e740178517025e2aec734841b1a2500be4aa81c912c50046041864707be18fc2ea803d006a00140ee8287010e026c05082db014a38c40178f050e5e1cc48c6876b0f920b1c09b82c51f2e3c4c7cf826503e600441ca8fa1082e10347d388351f4500be01781371e2502960e583df0142175405282c7058a02ac0648f05040a1cc439b8f1f0f921fbc0608fc9082e10447e28bc71f8d03060c083df03ba128406340ab83020f7c0ee8e0b1c8a39ac0d5826503e61db43ba87c90fde02ac0608e71018f161c40d859108ea156c2258a7b25ba12ba060c3df082e10447368bc71cdd02ae70580cd1ce2105c27d8e6d09da2aea052c3df026e02862ea81dd1f3a39a40188f05040a1cbc003918d0be217dc80f8bed2029026e0c081dd055e1b0416d86d91f3a051c73488491096128c07e80570062032478287290f860bac39983411192058c6078ee90d11021e041864707be18fc2ea81dd050e106c20e8415027a00fe7ce90132032405401f80f70f0a0dac77687d31906033a041c035050e407417082db0106407409e8e76810740740ee8fad058e08147e7403d850e00f4170901a807b001401a803d0946049c36e884b0f860d1497c816310921ca43bd88430f164ce4342858508fa09a40418dd5010e0164a6888c6810f03346404083819a22c44598c80807b077401dc2871f5100d63178005800a189453c4005850e07743868e4f1cf600d453c82871f3a3ea416d82af07be175401d8a97156a22ec45c8acd0e561ddc3de882f042208341a283410d0a1a24064826502c619a477480f323e6001201dc2871f3a0b6c15782e1024e0f7c2ea803b160225dc01e8777105e1dac10886890e5e032cad994d525c500f64bb880f0eee49b4106403b8aea049c4f48977101e1ddc108807d00ae25dc7c7880f0eee1ef4417826304220d141a086890196058c23e8c80806b07743868beb1c9d00ce01a803b000e00b4822862f14fe176c2ec8033119a082473e8e8907aa433201ac03b0066233401a82170da600f435b80830032009c5f981b702b24c2c280826f1a1603842134083806a048401e808303b23adc39c40838076411408d803d005a076c02781a312fe3cfa01ac11b006600ec822809b000e0214085900904be3a1c0408ef70186020c7b88087209a016401680a1006a24a4999850510d6414c82a851d0639028605b80b50076411433e409b810e042c05b8085124223348669332807700f401983df0362026c2ea83d7007637a40508083010a0204043810b1dee3a1c804904d208e3dc4061957908fe471c165903f02ce380a050c6b70136168c01e81b1007600cc10b94c70d9e0f5c1d68636813700f48c4802d203a18bc30e8a7e811b1ac45da93148067))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac435782a3054252cc20a840d07a2396c87b805f00a905ae8c8913506060b5c07dd4e905f9034e85182bf04f2288a053c1ef13a502668c882d712660b8c0869135067e08c404c89e70cea197c7ae8f2b03de07a40f68ad715c62b7428886c318c643cc4f087090ab605ac70b832115aa1ecc1c791d9240a208204cd0a3057e09e462140418e220044413860f1bde464416b913501fa010427d88d3007249844628edf1b3a264204bc31b135501063888011104e183c6f7919105ae44d41c392fb11a600e49308edf01f500468c882d70e2244d435a86cb0dc6010407e80a700221c6404b84fb11a60acc01c81ef166e2d3c1a7848d1a32452c91c821f0cbe30d47fd8e5707fa3faa04bc5c90c8100e649a89f501fe274a008c0fd0e221b2c37191910d6a004401c814f012e0d24127864101320ac4353835881330d6c0068dfa812f03f46e080a723220b5c008875316c200e489a88d30566025c49a851513e9025e38886cb0dc6464416b875316c2053c30791350d6a07bc3638b37012e1c8c1b1812b0616481c49982b509b603d43cf87a30d66307c40c859924c2178c2df83c3069d025e0a780d10f1e54f400b8099048a4e4201cd19105ae00443a980a701fa44d401c8b611b82034c39188d3012e245a069d271002e1e3a04bc12b12663eec49a4039a3220b5c89a80d3012e005c1a9401180724644008834906a21b2c16b913529d2089c17e82fb0d6203d4a59835d22a1089e8c8801105ae44d401c87110d961b8c13a864123220b5c1a487110d961b8c89a86b5255e4c2c092802509b653841f286b280734644008834906a21c4436586e305ae44d432086571e8a00e46b691910e221b2c371864105060b5c4338349014e44d435a8023004e3a9467a81250cea02eca70821f1a1a504415988c51dbe291c5ab8b95040a0dda01cd4e904460bec35886af01ea52cc15883c929a5004638886cb0dc6004401c86408023004405387110d96464416b91350d6a089c116878f240e4a6a116c6b5226a464416b86cb014e0044113830329d2008c07a9404844f03f411380230459089e0929207072602e4056893b126e158411380750a020efc15c4011814e03f438886cb0dc6464416b913529d205f41ce83b9072624cc49d801112610ee607e801700e62d841d6891705661574008812d12650eb626d84f6873b03f449b8393002e01cc5b0812d0aba26f21c9c78f024a02b403a839d0e4509d635880f521b60f14a59417d8606441476282fc80bb135c5da401183923bc4307829502ea3b9c02e801117a1029e8c882d7226a029a020d19105ae44d402080a783fe0804011955a8133025c04c814f079d010638886cb0dc6464416b91350d6a0eb41dc83cd15560104053841f02fa52cc07a83ee82fb012c89a919105ae136c0be8307012e0966056812482fb44d48c882d70d960ee45558dfa814f010489a919105ae1b2c1dc83cd1cb6029c72d919106a22aac38886e305ae44d409280b901a6397c32040a781a6464489a82d70d960ee455587110d6a005c61980970cb2347a020c6cb0e221b8c320913523220b5c36583b9079a2aac13a839306920d5c1a886b50832195c141828104b2029ca598125099e02ec10f817d0081029e01180f529d2029a20cd13523220b5c36583b9079a2aac13a87110dc61ad49578125067a0f962de8358872744d48c8835106920e4c16b86cb21021c4437186b50c82170419e8b7306a74abc092433d89b652f213ad13523220b5c36583b9079a2aac38886e30d6a396c1f2841f06a609d428586b1083109d68c887110d961b8c20f913505ae10ac13a8d7319e909d638886cb0dc617042e4919105ae44d484086b5029e47c475281d904ae0d8c87b827502fe0cf2215c7110d96492a1a9c6cb23220b5c89a86b506a6390220fc5c70c810d4e1a990c288331ad436587110dc644d48c882d707722aac1f784cf07a6136c27f81250f1e481c05c80bb06c61eb4483867d06ca302479d43ef9f0a52ca1f2c3b91cb62aac056812509b603d47c243d38b92329a1e6c07500e602b400b8124875b464416b913507a60eb41e643d38be62dba1e6c6cb232244d41e6814f226a464438886e3079a2aac38891f50c810f3616b8aab0e221ad41e681250f1e02ec1ee80ab16a50f360128d7307ba4c2c72d435d815a02c41ae81248793005c00d83c5a26e04921dfcc3712690ee6197810c875b01d403980b1121109fe2f785f70bd209fa1cecb610256396a13fc27f0c190e663c7839781ea4d92055d2af01550e5679380011e4a35e47914393a87621e21c8c12f108d0e063a98c7304b50dfe0118017223e43da1bdd19105ae0d245b083758016481a1b6cd13099e13dc206832e86d3002c881435595ca1a121a7ca1d17aa0ff41f88fe4869b0d3483883f11d410d361f183fd1d550d1e27a8184868725c4aa940a9815253820f5ce6703d50cc605b931909390cbe2678b48865b3e0c92884fa864f46d44f3427d9daa09f20a9c70f0c761b8c4b890e081e30ebc2fe8153009e03c218ec4d10e5a044a01ec61d007903c607884fa861b24c435a870f0cb21b2c9a8814f272242bc96c86590b5e062c0e88aff18fe002ca25920700190bde7078f4b08063d32172c57503090ae65b08d3307e239aa147c1c501fa1e02145c15301390576387815c84fb) (ReplayFast.packedGroup 6 0x1341b24055a32200e416b91350d921c4437186350c72015435685e90bd61a84a5983ad17ba10bc5b082cd06ca276202ad19113c20b5c49991350d921c4437186390d6a2764033851b170a0cf42558eb3009b241c092404b8e221b24371863913b100e689a919105ae1b2438886e30c6a18e435a810d065e20f41ed85f70bd2012c01c89e1288246444f082d71266019c28d8b6112ba12ac759403980aa0432012d19105ae24cc89a86c90e221b8c31a8639146e00e4012810d065e17a4026851b13c201562828bf4809b464416b810d0d6a2e140778a6e804b464416b87110d921b8c31c8635007224cc51b8067009a009470a404d8a2a370458b4039946e24cc4339251065a498458b85151e6d000e00887110d921b8c31a863923220b5c0018a37004a00e4433951524a225d479b8f3307ea3cd2025c6ed020500e601287110d921b8c31a8639146e183c8c882d7226a1ad401c810d1556012c0268ec903ba01542cb85930942156c4b78067261e381a02acaab06ae0e642f58e5a809b00e40c2404b955618d431c8a370d6a0edc02584bf05ee0d945e785e90a0a0e0c1cc8df11c26019c4cc404b95561b2483b86350c721ad4026804b073217a4720404d9556141467a856d067a245400584c30bd6038472d404b8d6a1644aba812509b603d415b9370807321d48c840258e221b24371863523220b5c07e8dc124c1000e89a919105ae004436490770e221b8c31a86390c1e0744001804b004a0acc01c829302ea245c0a7804d00160154048838d29d2481c1b1823d031205f450540918022009438886c90dc644d48c882d70006012c307815f0071015638886c90dc618d431c913523220b5c83b80030096183c01c829302ea245c0a7804d00161e3a026d19105ae074489a8039052605d448b809905661ad471f805506ae013471b83f50122037c71e404d876e0ef40268e2a80ab245c15981d10e221ad4712812b00aa02443148e37126e300c1db409195fe0fd41f18e3d1c72123410f40559c4a04ac086828300aa0ef471b84ed127d015604880550782096a04cc867250a1c6412882132472202c02fc6611189009600880030d921c4437181d10c1e0092025c1d10c1e370407e80258c161ddc1084003800644d48c882d70d921c4437186390d6a00940258dc123220b5c0e882b300be0aac3cc881126e628ea02fc68f15e1012e086832f099e17a40778f72804b000c38886c90dc6464416b91350d6a00942678dc1185603f41488dbd02d1009638886c90dc6464416b913500ce074430780250b76204c3cd93bb12690096033860f071a25aca44899c802300448c882d70e2244d4365882706da0092020c0592af9009602080110e2237bc41386cb23220b5c89a86b5021a00943a98f83083a105402581dd261e089c661955c809700443888827004a105420e919105ae3e0c3a991350132012c08680411bde034c35486ed2192017c5ef937080bf053c388805f19de0d8a02fc2d70ea60434388814f01a60d8c3da842c804b464416b9135021a010400887111bde1b2c35a8aab2aba017c0ee8e5b255e0494011802509b603d4693405fa3220b5c89a8041021a2aac04c804b0e2200446f7814f00be03ec89a91910e220b5c6f7810d0d6a1b2c555955d014e24dc0b5814b142607bc2c18b4282974d4c57740a7a32244d416b810d0d6a1b2c555955d029624cc0b580a713c905ae0b58e088297464416b810d226a1c446f7814f00be08c435a86cb15565574413860f07be48bc3cc877b0296074410881e900023c741c88f0083d3092c9cd405f86c6017c903414b821a07a40a58e0883d304344a2816b0297052c53a416b9e5204bc781414b83de27ea07dc24f2735034e1188265072a03ec0f789d30b0627ea04cd19105ae043402080110e2237bc89a83570f1e0e1402fc023001607fc72d404ba322010400887111bde1b2c89a86b5009602640a583d100be0d2c8f4837f0f1d017e8c882d7021a02640a583d10e22209c2068415060637bc36591350d6a034c8f4836306fe09d402f40d3a26a464406982d7021a0d241ba8e5a829744d48c883030e2237bc36582d70d6a42040a5834923e208b20a5c3030d96464416b91350d6a47a40a540fb94ae15647648a48813344d48c880d305ae04343888def104e077404c83491cb61d4c7c1841d082a00040ee930f128e3c7478c8f17260e3c6a04cd191226a0c0c16b81ed23d246443888def03ba0b5c086913501a60c0c41386cb0d6a07a407d404ba26a4644069830305ae043402087110022209c3078def0d961ad40b58099048a47a4025814b082a10341e88e5b06fe017e07d822300be12a20a5d08106fe052a025c3030e2237bc365919105ae44d4005804b0297052ca59404b86061bbc38888270c1e37bc36591350d6a1034208804b02971ac426b938105f5012e63f81c5036e30ec0f0829100960aac0a58799199220444899067184e20245b24275860627fc07d424580221c446f788270082464416b810d02d644d406983030d961ad41a491f106ea396c20a9081045b0dfc903416ba26a464406987111bde209c16b81dd02d60d2472d87531f06107420a8227800207749878f111e3a3c6c78b8f19260e30720b5d1910e2237bc0ee913501a60c0c41386cb05ae1ad48f4816b03d207b6a7482fa83d3)) (q (ReplayFast.packedGroup 6 0x228435a8c0301260c1432c9391010201dc03f807d030a134c04a808d188e150417a903925de404407680bf1135034e0498305114219649c893ad0a8a10f403b80d30d761b0c44d818501db0254a1c90c681a715149d6889f087a228404983050cb24e4403f807d26b60c2c62380951142024c182865903bd025604a865918e24f9c1d88d3108e102fe333865f125502ce46d82ef1185024e9128cdc8103000c450406d8aae2222024c62f009256244f54049a47e210c40691e7046216bc98783268013002448d940f00d607c40098a4c801303b420486591b82344c03584cf0012243c22d8439221e1002004c91b00d603b42048dc100da01242b78155029e3804269808112be381414c856d012602fc6898465010a402c32c80131246090c00485a905be547c81e8e79080640ea004c6cf1b8201ac35c80ef01a6441c004404981da344c2328dc100921642036c91b010a03b432c814f0d7211bc2c4801300d902163778f6e80db03b42048e011b82344c035891b029e2d549a093810de201b404280b3016a2212036c0ed09a61964035891b099e1ae404d808d066a248c12186cf036e01b2076cdc100d6246c68993ff01da004c6a38a4c81db246c00993f681a7246c0a784cf0d721b3c37282a5036a3dfa048cedd04a501be0a7900b00d647d41bc406b923601ac5ed806f123602443108d13075201ac47f867505ba3ff2048c0911b8102de92a825a8123344c03783a9016e32dc1d5839b00d6042407683110122313205ccd470ace2e6c6648400816f37040358d130756042407694fb075232dc8004091907a11d2037cd1300d6246c26780030d9637045a4840d05b21ba2035cd13196e01bc23a8091000601ac18e8a4c80d701ac1cd84cf18de053ca1d90e904463c3a048c06b0736133c637814f016e1b5c65b831d10c2370409b9351012102de037839b1ab63962037c06b07360ea42678c6f029e01bc68b90e880df01bc1d484cf18de1ae464586cb012332dc18e83a9149a1884800408d805250e4ac3406b996e246c0bd806b011a229c05c408d811a05ec0358dc1196e11d41d4891b029e024400f8085016a02dc45580d30cf61abc00190f5271229fc46b891d2566233a048c10502f60e6c1d484cf18de01bc65b891b029e38cca1c82230cda3b6c59e86f910ea443409a8be101a60cac60b8091050618fc2b891ab24d5034ea5890ed1ca90246a908c1680d70e6c1d484cf18de01bc48d86b900d61b3c0db81171dca00a443c80fb1b8101ae6e0809100d6105c0bd83a9099e31bc48d80d301f6229c19a89790ae503ee33681e081a70414035839b075201bc26786b92382258467b409180d602341d494110c7d01ae6e0809100d62a52048c3a9099e023408286b900de06a43528cb7084e421c1d484cf18de07840d991b9020a05ec1cd806f196e246c0a786b90a0e348c4af93151c4e1652046c3a9099e31bc65b8cc91936023404883a9196e133c6378c9b19920e6c037891b029e1ae48db80d30046140c6918dab12be25e443040d3899e2daa048c40f081a0f5c48d809101a6007c05a896504060cec1a488de81a7246c65b83d5012202e42678c6f1bc232dc2678c6f029e10341cd943908ea246c0118223167a0bfc37c815b104e40dc9fb40b9a2ba42ec6b890fb04a1024665b83a9099e31bc64d8cc9011b06440bf8dab10c101be65b891b029e133c37786f30dda13dc6898447001a229c8af806f0e9205ec6d8406f8dda111c00686ef048205ec85d406d837e3d12026c06d03461a9c61f80370dda013426784f5088e003426786b90236023410b915300dd02363538db680db195c689804d029e495c2e1879d13850156320883e809b0a7c6e08e010c4d012e93081cd122d011e16183668073011c048805500964a5401c8003009a01b49c180b880db1d4ca8a897528fe2ac41b3404d89f60e94a8a40478096013403681fb016a011a036c04b1ba64a54ab18091007200640fb806d015a035c0e7808d09ed013694a8021000600e4048804b009a0064036807301ae305c29880b8809b000c01092950072012cab1875304a211d480d805503f643d4057835f12e61c4c026896d03e6259c2ca849f160902e67fa8f30814f332c666870281331b3c83b404d82a2013202ac055012307fc10080192abd015602a8019004609640364055860e483c2a6870100964a5401c80210006011c0fd90f5015e02e40e7807512e6067c29884891fea11d43868f14808f13ec0238ed8809b246479e404b80724a5462781cf175e43d201cc00305b900966438d36802306c45b64003a3220b5c388913500221b24371863900060f348c882d712661c4436486e30c6a18e489a80391b82012c0338091118a009435685e90bce52cc4f38bdd0cc20d3475f4025807200946e0919105ae1c4489a804b12661ad402a804d07320e5c0928cf5240e4abc3d6836280ab01545c24091a3220b5c499804b00ce00e46e08e1500ab14544ee404d8e221b24371863923220b5c89a86b507320e5c0928cf5015a02ec10f8590804b00e4012919105ae24cc89a86c920ee1c4437186350c721ad44f08055001601342f785f7012237048c881dd13c20b5c21793d328822c1c1598e9f27aa3d32048d19105ae019c28d8e151b820dec462850506ed0136a5986a90d62135c26783d32882) (q (ReplayFast.packedGroup 6 0x175435a86b907be0f5c08d82e111f234146d48da108f235e41e58d9f0fa604848f1810f262623a2003c6b50d6e1ae408d82e111c6001c10288f702be36b20e7c6b50d6e01043238c051bda324c547883a81931adc35a863f019106ae37b816f2b5d012635b86b9134e01244a841838d6e1bfc37b86b90dfa4984053c10d014d032635a86b718ba0322098c6b90309047e2898df482130b1c6da41038cbe3182066cc2f18b5032633a8dfd0192236453e40c98cbe2a2a04bc70d198101f67fa80a68083073c0018a1b008203240e786c900fa1c3caa993490c1e025c51b872b0f7a20bc1a28d6f0d110326587807d039e0324569800317422bdc58481cf00fa1c3c5fa855b2545032606481d515ed032619f80c9039e01f45d08b088193073c03e948f0e4d01f603e811b00fa1c9c0c2409783c2073c0e29565012d01f60ea8a1b00fa28fa04bc1d1146d01f64f8831500fa27840c280cd1dae1344a0993db146d01f64f88041062a073c0f092a306824f1c3de87c122721ca403e8a372aca0714633407d8c4a15e43444041947228fc0e78003008201f456981e9151a2bdc33392a116fe0c1403fc29b00fe279a03ec09700f901060208097008201f650381e1039e2d044d48a1a808307a40e7807d0082000c557404183d2010403e8e75154d01f602080c900fa27c42ea8e65039e28bc44e924d176e14b408f40cd8e2e28d2064c1cf0e1e01f60d58184808307a40f081cf0d6a2d040208aaf1696368c387807a8083199c0f486c3039e1b5430e92a10d0a0c2c18c8317105e20c4416883722721d5c3bc8817214a1f0c03e92a5068a27c42bd829b03d60324154868f0bbe178424281e7040a0cdc49d8183026201043fa81030aa21482064c57b00fa03342f2820f090a03240948108819b03f414d81cf03ce0cdc4e082b31ba603320f5c1cf055a07ac10641e98d86073c0f4866713b207b40f889f128460a6c18590ad0c3a072441883551d4e1de4a6881eb83d608420f8c1e1039e07b45a08a1a83db27640f481ed0cce073c856861d039227c44178831105a44e43bc90a5299e0a9ca68934b17220a440f3830b05a507b64ec86670d86544c856861d03920fac1aa85530ab203f45d28dd3174507ae09481e7066e24ea0f4c6c303de199c856861d10621e8440b84b90d1e0aea0f0c9d903aa286c38086f303c228dc37c91f513821c040e786f303c228dc51f86550df247d40ea81c9050e3b5c9ee89f1120207a49a485c70cea30247d741e986861baa0f0ca3f147619840e8932883bf20bca4a41d58006073e51e8a3f236628ea0d5c91b13e106a658d828f05d5051e32a814709d21e041d781ea83372f0c52241938336064c2598bc90ac637220cfc4910435064600783f283130874936417f8c76554a0bec185272205c208ac11503b2027418286ef0cae077c52d411590d204540908dae822b0a6c43486ef0d6e05f404e81d7022905f60be86cd02e105f6182829b10d21bbc32b86b70d6605f460a8553185a137c26e830904462cf20bec29b10d21bbc35b8323022905a60b485a3053621a437786b702c604520bcc54b1fc505d636695528087010c739416baa1a38cc2d385cd1a96173a0b4c1d71d8d059601b854882af0a6c4348c47004e2c520aac91b02ae05520b1c1d926ae02720afc1950236002c47741578c5e488c0c28af50c5e1b74911811b2172262a0aad1cf0d7e18bc36e9223023631020a8d4cd1481052e1a283410476058c6ab413fa366435a08bc65529f101b62528a16808301b4020410980da3202081c06d0e8d03ee280825e81eb410c895904681df54240fe40ed89aa3ae427b40e78ace389a069c1d523da4eea062c62f017f1b644219139245a2832059c18118c90256aa9818480b734841198d5e80870ce48194017858203d43c7400f801e036480e400f80ea01c4437804320863cfc0079055002e411c829836b024e13b41f187b102723e2200bc00f20aa01c4021886f05ce01d48fc81270272410c79f905309da3bdc7c481650afe4a7402d844b16ea04fc82690cb091a55246eb8a5a801f003c2829046801f01c40218f3f10de410c0158017002a006403a91f91dee0dac04a9051001e3e2406280b31ee205e40ad92410a56413423f84551bf210c2059d1f91dee01d40388019002a21bc82180431e7e0254828800f1f1202cc173812701ce414c27683e32a92327c09f8a3c801f003c829839f222902ce24c848f208e414404ac86f208601c40218f3f00ea049c8fc8ef707c20df482940938736311a046ca830cc22a1a040c617275501fe30e946a80fb016402b820e80f7246c0c24079821a1ae443f406d913e2294036807f00fa363c91f40778356523c499406d80ee228403c807d10da01b4445887300f621dc0e482350f1a448415680ff10c6523c0c2407b90e601dc436829300f201f40e482c880db2284567807b111e224c03b886d00f201f40368de7110e08e42558791106e50d49ba860f0c36225c7ca889a80f7153c449407780f6224c450870f00ee223c049855100de222a03dc0770a9e223a03bc8a500ee01fc03e889f0ca220943d7807b01020bb443e4081810202ca03bc07700da227c18288a1012601fc03e86510cc2079441788930e1e47d4a4a889680ef135c0698077060a02041518157200e04846f2407781a6) (ReplayFast.packedGroup 6 0x29c35b86b50092011cace8c051b9a0fd46f640498062010405386b70d6a56749e880631bb20fa46f6403180161bf437f803100921adc0ee80451ad2001c3a280b68093013c0ca80490062002c00386b70dfe1ad437e8d350e1a1d1412d404f809200c4005813d0016001c35b86ff0d6a1ae437e8753021a096c04b40498062002c027814501ae001c35b86ff0dfa0124028862f07021d4c4b98b5d08e610746fa40518062002c5c7804e80930144018800b009e05140248cd700b625d2024c0510062002c0278743028a001c34a86ff0dfa1a6c024816f0a16096c129849b04ee35d202dc00b0d2a1a6c8bb8cd680a319742ad80510c5e4b02028c0070dfe1bf4018800b009e1d0c06b81731532094c0a286b900a2016c59f80ea80b7256c28b8abe80a302ec005804f189e3342027c6b90cba013c2ad80510c5e4b0402d88c480a300c400586b70dfe1bdc35a86fd00a2010403e81430c5a191c1d0407d80161bf438c818b08e90146027855b0d7200c432e800b0dfe1bdc37e805119a2016c31783a1258210742cb850e80b700c409e800a80a3002c35c81430219013e09886f70b2500c60188130808f002c35b86b92b5900c601886f70b2e002c06b890c8063002c35b86990d2a1ad4015841d082636d403e800b005610746da810b04f606ac25a402b8d6e1ad432386b50d6e3282008c3f50081002e01886fd000e1bfc35b801100560774783801904ae002c06485d500a21ad435c8d8918f6357c69f8d77097a04246c9864707be013c6be8ae911e236346c28047254e04449278cc70e6e5352027c5d5000e1ad41eb8d8108f21e146b387d9024e1c8416e82af24d9011e00386b70d72049c0968369198d00c602880070d6e00c40ee81b3248e08c46b48053009e362463d8ca91afa331c22b83f911f604b46c64031802200ae00380a118f5004600386b70d6a004431f802598ba364a008c10f00a2001c37f86fd1b2636242fb8d81002200941299563058e35da012c00700a217540878c7b1b2617dc6c085f11b2e36240128ca90022348481686b70d6a1c3423a80a5089601440038d8918f636041f680410baa10844788d85254e0dc43e98cbd236610ca012c0071b26362406580111a4200c41f686b70dfe1bdc35a86b90dfa022412d80050e1a11d42258b63004a016c1399563030a064c0234025811e207439e4011800e1adc35a80d9121600440ee8d7d005632a41188024821f001c63d80511b121014020860f0d02365c3008423000e047c06cc0531215014608780d900a2001c08fc20b1a41043e0038c7a81d7001c02d8ca8814302841028d3e80a3036402880a1800e3482028c00718f601440038d810142001c07584171b2503ae08780510142029c00384251afa00c41ef85d5000e0dac1028d771a7e17c46cb8487078e493c39b8f051a0203ac08f815f0282276a075c487000e359c0968cc701d6208a053c0071b19028602886b70d6a339c0038c7b0082001c1f88d8080a3043c02886b70d6a3d6a028cc931bea0f5c37f86f70dfa010405080a700a2060e0ca83a082bf0654663411f800e030c654410f800e2ae46c94109800e082463d40d98d6e002c35c9335000e331c05dc007032a3632053c6b70d72102c62a40a1880e0ff46e6407d8c123172003c0d90176001c050869d014e1a5403e82cf06ae0484091811b01921adc34c86b50d721bf434d810927124e2c138849d0c8e047c0af8195030633e4660812f28fa043c4a5821508e9060e0ca86b9040a0434662415f9aa2081469a411f8d6e46e4a9081dc8213036406486b70d6a565206cc00701421a74053869500fa0b3c1ab811b01921a6437b86b50d7248ac30485050b2626240848df48177001c050869d014e1a5403e82cf06ae046c06486f70d6a1ae405d83d70a0a219c2c98989191902ee050869d014e1a5403e82cf0246032434c869b27124e2c138849d017603648b180151c3102ee050811b0d7232340ca810d18d501f605080070692046c03e40a78176049c05086b9058e04840538d252206239a053c0a70d6e1ad40e2864701420b2c37f80070dee0b1c1b080dd024602ec093826d0dfa0a243ce95212b5243fa05dc0a70c1e02840f386b502360b1c49980bb03a2060a05dc94b24060552053c0a1058e028435b86ff0dee1ad435c86fd1b6a18bc85e8c230236252c07f80a681471adc35a81dd014502860af86b70176077400386b50d7202843868b5d0c422aec08f90a7030902860508d24823f1adc35a80410c8e301408f415f8d6e02ec0ee86b50d720b74692870d005e188455d85171b5902ee0af800705060a04acd86b9039e02ecad48184839f001cacd86b52a42046416e807d8d6e1bfc37b86b50d721bf4086807c82bf001c140959b0d6e1ad43238c051b6a0b740af81192a41057e02080c90d321a541ed86090cee48745dc864282131adc34c86b50c1e48ac60240a1826e240a003c0a1000e042479686fd0dfe138c92f86b501921adc34c869b04de3864687844f064a565c0e78ceb278102860038f2d01921ad416d8d9b0d6e1a6437f86970dee1bf400989230142558c96295968213497c35a82db0d6e077469284a3151243b405283151b35001e34a869d0d6a001c137826d29e1001e62c80c90d6e1ad40028d0f089e4cb4118800702be5674602810882bf)))) (q (q (ReplayFast.packedGroup 6 0x4f9c8e086ed0306002c6b9914b10e1060e9f081788173370405c8d1282f305e43108a7a82f318848d98a7682eb42e40104173950a28548ca8a2882df46e46ad4167a63e00820afc2af16762eca0abcb3113d5054e1c48040828f0ca455241458cae0c1414d81d7044650dc86281f4814319640504143829e016a09ccba1004104c62a893e2823f522c1a041119c3e14ec74b410f86ca1084020410b861a2552002c00502ad0426002817881eb00141cc4091800a0242078c0051ca103b6002818c81d7001412a403f800a00fa074c0050a05039e0028d9481b3001456340cf800a2052064c0050fc5031e002892c818b001434340c1800a552a05fc005298d02ee0028d4c8167001498d40a7800a315a051c0051b4502860029100813f00140de4097800a49da047c005037d020e00281b680fb001486c405b800a1c0a01ac0050d6500c650580ff13a9005602085cd110203d42d285a31a31002e02d80150e3200c402d801517520114005801303b60c1c8f880ec806300c402d8015008a002c36a80410046009c2d381b503ae18b47f780710162036c01a84d11ed643f403e8dc10286064201ad2e722362182018c05b002a0114018807101b625e4009403180b61c6400ac05b00161b5400a8035010600c40678dc08107370402d8083002a033a041c6d5001200d6041801500b6071401a8aac81070054078800a802b002ca0788750016016c68985c9002a18bc25f80411d0e41442019052802b004c002800b00b6344c2e485cb002a1b540188713033225e43f1809f15e621e42618b2501c206c40c7407d800a46bc0ed8645036a528200ac00b0032005400d83b51795016e005809d00b6302c3328bee80f714d44f5405b800a002c317809d0caa004c0c281650fc6399406040358082147c1b7400f87160102005c621001e002c4fd400f8082003c02d80350c423edc03d88432272498489289fa80f744cc48f405b8c42016c03e800f1b8203f496889fa80b701ec03e862100b6003c02085191ba603f43178409182501f603d80e7030901ee3108663006b18840078dc101fa00d44fd405b96ba188402d800f0082061403e807b170d01f603e800f00b6061431089fb008214643c3913280fb0104007805b030a18845bd807b8c661c7202dc62114f6003c317862113f629dc1499223108621048528c19000a1ea435e8713060e19640288d95142200848f08e35063648343248538801f188436a8647001e2ccc020863324462104852805b13c2389c2ad942b13cd016e02085190c421b54323800f16660104319807b13c225e4250805a80f70104255805b8106279a007c0410c661b5416e8933001e19aa023c1ad254900ae31280631c590086010804714cd0096253804080430094015948f13ee0084534831500b60a4c015870f192a0d0495187bf0f82156c3d087290b1e446425082070d11016e01080250056011c591948f15b2072c5344025804a2502024c38d0081011e53491b314c900860108a20806b18bc1754025824e011c02080350092009465b847501e62982012c0250092011c01a802b008229845288cad2706145c2148a63267a2992024c621006b012453389c7008e29a4020802b2282298c36180211442277c33382e9006a29844fb804f8c7605d2024c047008200ac533914114d2049c010815314c2288453186110d86199c0248a0d061e2dc40598b888093299c010802b024e011c0208a692282298c333815314c21c3c0288a4314ca08fc0ef4047808e0f7c4ef8a670d46147c36d88430fe6013c0248a5126d247dc0e280250d2213c41c3838d0a5e2982027c04714ce1a8c28f86db108644e44ef81271b82380407e8f8b224a27da023c02b26a2011c531802113be049c16c891b021a01245288a690a2a199c79b93af1eb9011e4ef802b0e1e4d240b38a60805701ec0108a2113ee29949e38a68804300ac532807d0042011c02d88bf094a338a015cef50055011e03e80210056013c0238155108644e40478ac1299e2ef2047c07d0042013c023862f1522254a03ec02b12361c2a028c005180500860158ef50042277c027804700a2059423a81c514d21af4062402194c200ac027804702aa21243948843101a29a431780210cb21c54532405180a2297a031c1d10e55016e027804714d21af431780bf038a051c23a4051809e011c3178a690aea014402085190956020ca054051830a32dc430404fa26a00aa024c0ff14a1011e43d891b0057000c0158a66806307640eb865704c247541318b25204500ae018802b008e0124403866f0c5e06a2024c0e902ca03f4317940305d627e2023c18502ca0092018c005005629a40188185008e1c2c86f8025052619543f18ce3034e2992023c8bf006300ac53480390062010201cc62f1b9632dc07e828b038a031a018c02b0062503c33740318c5a00ac0d4940f100d00ae3108a60804b4cc4528402188ea3b3c86b400b855e071a003c61b0c5a29fa002c02b00161bdc012841d000a04e42cb8130800b002c34c80310056009420a86950d6a1adc00386fd083a18fc3068021008e1bfc3a9847304b6001401c8b5d058e028a012c0070d6e1ad4012803111ca00aa023c02b0062002c00386b70d6a106c20793d1004900ae35b86b52b3a3014015800b008e22f405386ff0dee1bf40c140478082) (q (ReplayFast.packedGroup 6 0x30420d9298813304dc014c6cb0006246c1978d13081a0b6441f401d803a00a414686cb1236133c7e1401d80521b2c48d93490c6a168c04c86f90de2370493385cd0b9e00746a540298d96000c01493490c6a168c37c86f10df637040b585cf09c646ba014c4cf281e1b2c6898dc1246e0e8c0828c4b233e20fc37c86f10df6172401480031236344c2678dc1246e1b2c625919f107e1bc406085c9026a293a014c79d01e200a208dcfcd0069009604480250d11044e089904a800f001c4c34031806224da08bcec117d2388a089d04f0a763db2084c60f18ba554c366861d0c4a2e0a081c6d3006501a61ef806880830f8402040fd87d20102079c3e7008103b61f6804081cf0fc402040d387f20102030c061008101960328040819b101402040c987fa0102033c067008102fe1fb804081770ffc02040b98a2a0102055c3e3008102861fd8040813b100c0204093880e0102046c50d00810226318804080f714ac2b9406d8a5642a2010c53d0041014e2b38020809b135c010403f8e1e0de201cc4d9007d002e8d3857280131bbc07640078b5e2602002c007000a02fc6e08e01099e344c36780fd070e01b40058093196e10242698041004202ec03d80090dde50e405986e50242014c2cc8039009a449436282930f261c7c29982848013001405f806d0016344c1c380890072023400480ab163a014a046c0bf000a024c044809d007201b40058d13070e370407e81d300a60a542dc80ab01420234178409d800a02fc049840909a6001c36784cf2895024e00380bf0ca60422036c005017e344c00383af021239948e08d86800f001405f80070212134405c40479f463a047774007800a503c0028cb70082001c08b800b0b361854055891b00a6034c0264007800a02fc03686ef000e0284004400780da045c002810900f61b0c33380470126010400384a717f61324417855b03ca36ac21493b90071024e26891c104c613d4005923707361f7404e4047817e01b4002810909a201ec08b80cd0616032402384f5246e024a023cc250016045c02080470ab63b4a064c0bf000a01b437780c8819b1344377809d001603262a48008813b36f4550406d800a01b4089810880db0224002807b196e010408b80cd181a002c0d684e512360132002c039017e039c00580f3019a4e0c02086310b46023408186ed00f601b40509357013a4f1c2ff804d06160c3c3688005011101b605f80e7001603cc0669383008218c40468655089602ac342805300da0fac064809c81cf01ec01c86610b3a039c214864d03ca077a073c0bf1a8e040a066c0cd281e039c05f8103007219d46a381170b42191402080070852378c9bb909507d24282066c117017e32b4214803901ce187491d81e51d7502fe0c280bf196e010408d80cd0c1e3e5400340cd8236061405f8cb7019a13446e780fd075e014c0a38fcb0559051e01c807b0cc220cc3cc411b80f602fc0c28cb700820334005814700722f9c34984ab0235051e05f8185196e188c0204145821a06847c892611e19002e0058a78827f002c0be406d801601b208dc00b14e10236005808c822f002c53f410980162932081c00b10f503ce005817081cf002c47f40cd8016502205fc00b27ed02ee00588a28157002c4e7409d801628aa044c00b142d01ee0058a8680a7002c4f4404d8016280201cc00b150500de08180cc80671bbc14d8034802b3584010400b801600540c2818310c100560058185281e05e2009c0b10dde0542005c01502f2503c00581790026005431780331086055462f86d8806744e43c5844b0c5e27445428e3b15024e0c49289eb00f61b74a6793e514060a5c50c8213218a28b2009c033002a05e40b2801302aa212c3e1804d0daa002c0a786d3006e0a6c0a28ebd29e20c2c1a08a2c806f399457a4033802a05e40b28013006e013400586550b4605a40b180bf17fa138c0848af4802b0054779801502f21bb40098549013a452c11b80128037232c020401580162c34010400b801604fc0bc800b0042503c2a891b314b1002e00580130236005423a81790daa006c29783b318ee0a2c073800b050e004c03982e1021a062c94c8f310c8a07e44468ea8803705e400a84750caa002c00983a7091212dc08d818c802b05e400a85c10016004c2b38da701760a6c6ae40158016004c0bc86d50072006c0298045002a046c01940158016004c0bc862f0daa010408d8d4705c2220400a845d275100e6005801301ce05e48d7914b1ae63f346d780ba8017002c0cc862f24462124394884322721e2c0bc80ab007246cc0e4868908b208ec15684a101121e9c08b8a4a8073039c4e6862f2446210485288490e5200e2055c62f2446210485288490e52279c01cd42b28a2156c2508dc880171c4c00580e70c5e488c42090a510921ca44219139031e50ac4d6945080171c4c07381790dde0c0c0558b45013a35cc06485cb032200e4079800b276e051c0ad40398e260b440058db30071039e0bc815902ca195c18380e7027d05660ac91b30c5e488c42587c302e505660bc801302d246cc0ac8a7c832346cc844418f939a279ca678a14831b159ca7d85911b9209f20c5c1790caa173c356950f024236ea0c1c18302f2013465b800b0da63a0c145404d996e01320c1c179034605e40c1804d809a002a0c1c179013a) (ReplayFast.packedGroup 6 0x10c036c15d011a05f2009c027016200841ee80d101be004c03680c702ca01bc0cb819509fa029c07740c782b2026a036c0270162008400590fd07ba034406f801301ae02b4011801f003201147da8e950df21becab18905013e031c0b590e910ca0134036917f00d5008601080df01ae002c087886502821f92010c06f03b602c405780df01ae043c00588650b8a172400c801f004636bca2780d100260374056802702ae065c23781930292009c00f8019004207840a8811a83c30804077929883b7037c06b810f020a076600588648283043c2e480a0800305043388000828301bc000809b028205d20ebc6550c8107560be80490319003e0078c3c829b055c0c24093805e3e9a001c0030125024600180908217000c0a64005821600120e9c0030e35051600181448053000c0144039800600e400240138006004a027c04f0009057e001815e82ff05fc00241cf9f7a001203bc0770009071e00191ba838b4d2400241bf97e20012042c003010905760ae8004837b000c4b841b780063b820d8c0031e5906b6001925e8357000c5c941a99dfe00120d3ce99000906960018bfc8347000c5c041a180062d320cec003033906660018b3a832b32fc0024193800617b20c8c0030499063e0018852831b000c54e418b800624ba0c1c003094505f6001889882f3000c9d74175aace00120b9d48f000905c6001954e82df000ca66416b800652c20b4d1410009059e9c8800482cb467c00241638006314a0b0c2d50009056e371800482b31b8400241578e1e00120aac6df000905463668004828f1b2c002413d8d92001209cc00313dd04de0018a26826b000c51641338006287a097c003144904b600189be824f000c19a412380060cca090c003127104660018afc822f000c57d411380062c0a084c00312f9041631a800481f318e400240f380060a1a077c00305b1030e31d8004812b1b9c002406980060a1c0ee8fa680ab02540024045904e001201bc09f01dd000679a8005000600dc02a80a10c72462479380f9048e08f431d809b275e3d6463f80011c261054996804515523d3c13790e905aa177454d8f428003000c002803701f20924000824700aa3d1c7a98ccf12f6030c0798069024e04149c881a481e7000c0028055014218ec01b8c7f0c724ebc7ac91891e4e03e411e8f2f035e09240008f2d04621cbc398877f23c62ce44158bf71ea100de78d80051e6a00dc02a80a10c76055a01bc0050006015405086390c76002c07993af03a200dc7ac40f980060a1c79a40a1801603e40c2405580aa3d5c7a981091e9e039c70980a11aa63cd2084c003014201547ab81131c26045c0848f2d1e69045e005800500aa3d5c2fb8f270c6a02840898e1306e64f4c9614113800a0dcc6a780b11a1a18d40058dd081433cd47a5809b1ea60324709813d10cd0156050860f1e6a225402a40a19e9602847a9411186e631d40058c90805b00b400241099ea603240738f4b1a1a3d3a05ec003017902fe00180050212061450f8a550222013c05f81812acd04460028003143e27d47de83151356295a084c02b01e5041e00182d9013503ce17280f2820b04bc0968f0a81e727840028105013603cc16a893300ce277405c8eb310ce40ba082c00501e203cc36682af0e1e2fc40bf81092ace06044d140f99be60012079c9d3019a03c600189d6819b00143878a08818b000c21d8ad0814b50e401dc2231885007600181dd014a0a1c00e800303ba029401d40bf8112268a05ec7e718b102ee0338e14816b0014001813881674d44002409b800a4d4403740038006001204cd433097d01ae035809b016602d405d80991c4102d6839853b1ee902ce06680bf0221026e04d80cd017e3a7204dceb5017641ea035c1171d86034c0354097812e026c74680c920c1026e05580f31d21025e82e8e8b01ce4162049c05d1bc902460e88a24801b003424a94e080f3002c172406f8016061201ccb850d4e18d431c86c916b203f45bc89b1001a467490f860c8067048c36986ef251a0484abf804d00a605d401980390b5901ae7bc909d0a76425a02ace131ea6024c7ab403f80460a8488b81b302ee55fa005c00500163702014ca7b13f64a8c512401d81823e9a005c91b0d96002c1978029003a000c267923705b201cc10b883f0c8217a403c400b80520074001891b00d6002c387803f17ea0144037856d066a02a2005c06b029e041408384cf005200743658003123601540b780912716312c08c919f0df21bc406280971a26026c00594e7121e058204dd319029e1b2c2678d5d001202cc2698b3c8123000c00e806b00aa05bc1ec8e3307b604140839319029e133c01486cb1236312c08c8133026a14148cf883f00fa1be437891850bee06d4a1c80f901220cd40b38bab045e044c04d8e791c52057204dc09d180101560838029003a312c02a40999d5a14ec75a4097817a025c19840479de21574073804680d7026400e930f00d50266001828680d704d400e81dd020a00a4365891b099e2bfc04c806b01e2025c04f80b5013634ba078c1372531026600e81dd005202645b080c1813a38c204ccaff020e133c01486cb1236030404b809f016a38cc1ec8c4b1f6203f480d406b826e3eca014c02900d604dc5f0406b9a261bc4035801d0d9607740018287099e246c04c8bcd107e))) (q (ReplayFast.packedGroup 6 0x4140ac80ef021a02f400c805103ba245c01b809b02c203cc0178093008f03047d440158016026c02280f9002a011c25f404b93ba00ac52a40158136037c02280f902b20134246801505e6014402581270152050a00ac09b008a45bc07c84a1171e04143078181002a07740278fa9019238c200ac09b008a45bc25081050c1e06040ee804f008a03e406f8bbb020a3eac7d0811d17ba3e9400a853b1eca05b4abf404f9346060a026c09b008a03e45dd813d1c82012e0b0804a8073026c07c8b8500722d440558b588097026c02280f9036e011e5dd8159031d0116005813d00a900fe48b803780ce382a01ac0f90bde067c0874025813602440b081d113f64f1c53b40218136058454481e30305006604d810d037a08c40108025030a03cc01a823102fe019c70591f900e601d438c88b7003202bc114403583ba4c3c789402781723cda012c185013624cc0e48021046204340778025009e07740798f12804b15d4499823100420724013810d01e63c4c38c8e0b00c2072415691390f7a1e643948449004a052a013c1850266008e2a880b48043042c0108023030a24cc91c81690112017c34283eb08962632011c021247208c40c281cf02d24984025806701120af4ac640218136234c011861d046203cc01081bd1dbe3a9c0c2812b0252055c0bf8ee31ce5008e010823124c2012c30b934310261f0c3be831280431874499898d089623141f590b6803f002c0994017806e21bc010401393c2144458b400d830205d2004c1570b25000e01380030012537400681850b22005c059400d801a000c00481471bc602142d38501006900260068009003201c42d38023003e04f408281c517e61be437d80f3120a173c0e08fb5036a004c17c80d080271bec093817702c500360a88055004e000c08294dd032a0612001c009001a004c001818502ae05cc0ce4013827a041494b400d80120064038810f289e195448281050006026c0ac8161033a0612001c019001a0024009886500e200fc01b80450df6009c00c801f2872051c0bd8003285101160098865007e0034004801900e200dc13c81a3003e008c6d780450b9205ec112404382662f1452e403f801a004c432944f0caa0c2c01f8019004e1bec87480c7038100fe0098865001a051c0b2942909fe051c720803e801b002400c801310ca01c4a278027024e00dc021806d009a1aa434f800d0a15010e009886500120064038944f0caa2e140238bf3120a03cc02140478026219402e944e806f011c01b809d01fa3a3202ec09b02b201360d28794808f3a3c82f80e720c901060628187022500de74880ed20c1004e004801900e2043a004c0090026036c0ba806e80430084830906500824172010c02120be02ac82d4021802203f482c401b80160532004c00b0036008432080470032007c0118daf00d617440108037003602c401383dd021e01340eb84bf1fe61c0402e8027003243a4a1e8147001101ae011818500ba009c00c801f006e06cc01180ad060255fc05a405d82d605cc90381a6809b006400f80231b5e02c405686f90df6055c0aa85d10132445c0439428808f513c04f8013007f05d40c2401b8042009c00d803f0016513a01fc0450046011c00c803717e6007c6d780af1b76009ca1c86fb007e06ac0268102808f008401381d9003500de050800b030a0064013801f008e3f340a880b10042008c0b794e100ba00dc0478083286e190202ec15709fe3fca023c06f0016055c0098597015a02bc09180b1004e00841ee80e10976513c04b817d008e054c03d404782be06645b3402180d600840dd801f0046006498c80b1015e19ec9c486f90a0a3fcc037402180d6022c32c805d020a0774035808b0cb202bc010822b00ba05c403e8105003e008c00c931900260a740e185f7008e038c234810e808f02bc06a8463008e062c04b402180d601f438086f3003e008c00c9319027a009ca1c943d004200d2045c07d00d601740828027003e006404580a50cb5022e02e8105004e00641dd806b0df2022c08784bf1fe613fc02e8105004e00641dd808b021e038403e809700d61bcc05384f503aa01ea045c06b0df21bcc02e8105027a02bc04580e101aa12fc7f984fd01d2036432d408b801601ac0098b5b030901f609e806b0df20254162816a80d7007c0118019263204f4013806b1f9a01f407087db006a022c005809f89760612045c04d001604c203ec01f0046006498c805d00d6009c7e6810500162194087808b020a140403e408b8026002c02e8159011501ae035850100ba04140ec810f01c2035404f814f016d027e08780d501c201ac02e8105015e05ac04b809f031a062c0e6804703ba34cc5b080e7015638da023d56322b6011a04fc16b0d62007c0118019263202c405680af004e35549c4956303420c0437d80870a7e3fcc04c407b9cda409c073902a80d7002c0138019003e008c98c813d016205aca7080352872017400980ad034a04940cd815900b5017600f802300324c6409e815b0de2055c02e809f010618247da8111068d017607d813d003e008c00c931900ba06e4110405d827a007c011801926320174280860880bb02c4056813d02b6055c026807b00161bec37c8021015e009c00c890522b621940e98149043201aa010c0ad00b9004e010802700264a0405040d19f0e) (q (ReplayFast.packedGroup 6 0x1c0068a81000e0c544fe400d8002002c00280a1020a001c1a087bb214a2a044fe946514f9002e0378001014204140018007002604244d9800d0022264c007893700162eb2008c0070002028408280130ab20042006c0070006042400880a101e6255c0e4800c802700040508105000e004c05c800301fe01bc05081a90ce202ea005c00b11a5004e0058a568023002c4cd4009801630e2000c00b0142002400b8013000200149308945021a05140d480ba8003002c000818500360042009c00b0036002400b800114aa02e4046894514d60014008c5930ab600a2004c0170036002c03780030002165c250804b03a2028430780492469001e00d80090026004415780070cae04d405181911355001e00380148023001c0088015801204ba008c00b005a002409985d502720014090810b021a04d403380b90cce38547f88f5c8013004c0048005002200545018013001200140088015007a2a1200ac01b0cae4a840518190802300240028007000600444fd802527b900460038a7a8013002c0c28009020e004c0038a7b0baa005c950830b061e284414d803b006500260058009030a008c00840098012041c00d800b005a02e400985d50042010c1878a0b00a20452004c00b0142004c01685d5002a019c03781a9021a385476f8008802b002c0c2801b0016028432b802d03522e144a692a1061e24dc1828051027d004e0058003002a006400280131f7604e2009c0150142183c0018fb9002a000c0e480f3014200340094015825a0054016801d000a26ec4d489d0803b002c4e280f3021a00740138930802b001c4e540138016004a003c0070cce000c040880d03bd004e00a800513e9001e01080030026001c002936b0016199c3618007000a000c00980ff03a2048400e93850ab200c449e86ef060a19640b38184800f000c00980ff020207440038a0302721b0c33393850ab227b400589f3027207440408813030a15543e1879102ae01440a589ba8027160c00140078006166c30b81d1000e3b2c0f781d10d8e0a4c273860b0f3e0aea001c0370006004c0168039165d004e00581850006028401a810500262cd401780051266019c5f18008805f000c0508035020a2cd4307802e806b00dc4f14009801205e44338ebe801340d47f88e72800717540098035001200fc020800b0142030c0d881ad038e3a14136800303f90026078861d00f2278401b8009166500fe01a85d5002600fc020c675206900fe01a80f10c3a175400980f302f23fec0f789e70d0a20bc41681e5214a27ac4e994bb01ee275201ac65f13cd005e32080a0802727ac0058017000a028400981050186183c01a8b19005e02344f0403581e20284307800900dd005e005801301e2028408280c30c1e24cc21780b900122c62009c00b0142183c01b80f116662c5c00b8005126602e400980f900122cba00bc017006e2ccc05080f115ba09a43338b2f0aee00d200bc0a1001600dc078804116662c5c01f8005126602e407c8b2f029e005c333830f00fe2bb201fc037007e2b72020c00b018604140208b1f166a02e4499800515c600f44f340418016030c0208005126602e44ee4041820a195c06380f1007e2b7c95080a3008100fe0e580f0806b002c06380f1006e000408281bf16662c5c05c807715ba00d4951402f81e200bc56f811f09420332004c6c30cce42dc753882d030200248528dc6806f002c4ee800b01e200fca4a8837030a15443e18345030200da01fcbe313d500e607c80a0806f014c00440358ab600d2006c00d055a13ac2778fa918d240aa006c00b030a183c3cc91390e521ef434483450942003201ac00b00120612017cadf062a0462010c00b14b900760058019122d005e59792a1022d0056005801913890046005893e801f055c02840078b6e4eea002c16101350006005809b000a005402280f9171e04142ea83b7006a043c2fb85e9002e0004003800f002203cc86981c7036245c4135823104ba332400e8e5d11a2062415780f4803b016404e907f20b6403483981af1672192c241878903121ee40328673063e2df2008ce6d013a40a2007cfe7013a392a003c001008a03e40828005076e40ac04d804501f22e3c0028105076e00d40009085002a043c2fb8fe904ce41e474d80cb00ae11f42ea80f321a6071c0d89171201e08c482e81af199241d459c864b0f1206245be87b9063e19ca000c09b008a03e45c78015020a00141db810f0bee00d4000800701a639cc7298ebf01e6434c13582311cc633240d78eaf17a6553459c400781360004022810501f200145c780151d66019c09d80068003011408280f9000a0054008800109da02fc0074017970a2de40088b50800b026c02280f9171e001435486ab007217dc0758f66800b026c017800b002a011407c8159027a01bc64b858f173e001400e8161032e049c0208017034a13f402d81710cb2033c13f401d81360014005804501f22e3c08680bd0032013401f8932800b026c022802f00de00540ac858f0ab603e45c78181000a011c08280f900420072002c09b00de002c02280f9171e041408680bd0032013448b803700090136037802f008f19640d28166805f002c0c2809b005e011407c8015171e04140ac81810b1e014400e855b004300840ee80f3008e01a2017c09b008a03e40058015171e) (ReplayFast.packedGroup 1 0x8039000e01bc0058005003e0024001802b00c612843de80e502e9002e011806e800b00b4000c0010142041400381370016001400080a1020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38025 : (runProg 6 (evenMask 217) (s38025,get4 s38025 0) p38025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h24 h28 h30 h46 h56 h64 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s38025 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R Z7635 u24 24),(R u1 Z4 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4964 u14 14) u78 78),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1835,Z5691,Z1835,Z1835⟩,⟨Z2658,Z6713,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4069 u14 14) u78 78),(R Z7812 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R (R (R Z5050 u14 14) u78 78) u127 127),Z1210,Z1210⟩,⟨(R u7 Z1992 7),(R Z5992 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2884 56),(R Z6843 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z460,Z4508,Z460,Z460⟩,⟨Z1499,(R Z5350 u90 90),Z1499,Z1499⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6306 u24 24),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3208 126),Z7068,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z758,Z4838,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5493 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z6506 u24 24),Z2463,Z2463⟩,⟨Z3519,(R Z7413 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R (R Z7701 u24 24) u108 108),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z4983 u14 14) u78 78),Z1049,Z1049⟩,⟨(R Z1866 u108 108),(R Z5734 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2677 56),Z6774,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4115 u14 14) u78 78),(R Z7851 u108 108),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R Z5218 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6862,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z4696 u117 117),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1574,(R (R Z5393 u90 90) u117 117),Z1574,Z1574⟩,⟨(R Z2263 u43 43),(R Z6358 u24 24),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3326,(R Z7097 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z807 u78 78),(R Z4867 u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1744,Z5519,Z1744,Z1744⟩,⟨(R u57 Z2518 57),(R Z6542 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7514 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7743 u28 28),(R u65 Z62 65)⟩,⟨Z1106,(R (R Z5002 u14 14) u78 78),Z1106,Z1106⟩,⟨Z1919,(R Z5782 u127 127),Z1919,Z1919⟩,⟨(R (R Z2715 u84 84) u120 120),Z6805,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z334,(R Z4260 u90 90),Z334,Z334⟩,⟨(R u75 Z1370 75),Z5286,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2078,Z6114,Z2078,Z2078⟩,⟨(R u57 Z3022 57),Z6881,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z584,(R (R Z4743 u14 14) u78 78),Z584,Z584⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5424,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2336,(R Z6408 u24 24),Z2336,Z2336⟩,⟨Z3382,(R Z7136 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4925 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5562 u117 117),Z1764,Z1764⟩,⟨Z2590,Z6592,Z2590,Z2590⟩,⟨Z3617,(R (R Z7578 u24 24) u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z3973 u14 14) u78 78),(R Z7778 u108 108),(R u20 Z157 20)⟩,⟨(R u7 Z1143 7),(R (R Z5030 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R (R Z5859 u117 117) u127 127),Z1957,Z1957⟩,⟨(R u56 Z2827 56),Z6823,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4380,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2136,(R Z6252 u24 24),Z2136,Z2136⟩,⟨Z3115,Z6900,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z707 7),(R Z4792 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,Z5448,Z1655,Z1655⟩,⟨Z2425,(R Z6452 u24 24),Z2425,Z2425⟩,⟨Z3449,(R Z7297 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,Z5625,Z1819,Z1819⟩,⟨Z2635,(R Z6660 u108 108),Z2635,Z2635⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R Z7650 u28 28),(R u1 Z9 1)⟩,⟨(R u20 Z980 20),(R (R Z4968 u14 14) u78 78),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1844,(R Z5698 u117 117),Z1844,Z1844⟩,⟨Z2663,Z6735,Z2663,Z2663⟩⟩,⟨⟨Z247,(R (R Z4079 u14 14) u78 78),Z7821,Z247⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5193 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),Z6008,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6847 u28 28),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4628,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5355 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6316,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7076,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z779 u14 14),Z4847,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1723,(R Z5502 u127 127),Z1723,Z1723⟩,⟨Z2488,(R Z6514 u24 24),Z2488,Z2488⟩,⟨Z3525,(R Z7451 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3824,(R Z7707 u24 24),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1072 u117 117),(R (R (R Z4987 u14 14) u78 78) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R u20 Z2681 20),(R Z6783 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4204,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5224,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2044 56),(R Z6058 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2959 121),Z6867,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z557,(R Z4716 u117 117),Z557,Z557⟩,⟨Z1580,(R Z5398 u90 90),Z1580,Z1580⟩,⟨Z2268,Z6370,Z2268,Z2268⟩,⟨Z3335,(R Z7103 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z811,Z4884,Z811,Z811⟩,⟨Z1752,Z5527,Z1752,Z1752⟩,⟨(R u121 Z2547 121),(R Z6550 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R (R Z7518 u24 24) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R Z7753 u28 28),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z5007 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1923 u117 117),(R Z5819 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2732,Z6809,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z339 7),(R Z4291 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u75 Z1381 75),Z5301,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R Z2082 u120 120),(R Z6128 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R (R (R Z4747 u14 14) u78 78) u117 117),Z599,Z599⟩,⟨Z1637,Z5429,Z1637,Z1637⟩,⟨(R Z2345 u110 110),Z6420,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,Z7146,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4930 u14 14) u78 78),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1789 u43 43),(R Z5571 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2602,(R Z6616 u108 108),Z2602,Z2602⟩,⟨Z3633,(R Z7583 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z163,Z3996,Z7796,Z163⟩,⟨(R u7 Z1149 7),(R (R (R Z5035 u14 14) u78 78) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u56 Z2833 56),(R (R Z6829 u24 24) u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4404,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5330 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2147 46),Z6264,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z3121 u108 108),(R Z6960 u24 24),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z720 7),Z4801,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨Z2429,Z6468,Z2429,Z2429⟩,⟨Z3472,(R Z7322 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u20 Z921 20),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1823,Z5638,Z1823,Z1823⟩,⟨Z2642,Z6678,Z2642,Z2642⟩,⟨Z3689,(R Z7608 u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z7677,(R u1 Z17 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R (R Z4973 u14 14) u78 78),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z1850,(R Z5707 u127 127),Z1850,Z1850⟩,⟨(R u56 Z2667 56),Z6741,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z285,(R (R Z4092 u14 14) u78 78),Z7826,Z285⟩,⟨Z1235,(R Z5200 u90 90),Z1235,Z1235⟩,⟨(R u71 Z2013 71),Z6020,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z6852 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4648 u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1558,(R Z5366 u90 90),Z1558,Z1558⟩,⟨Z2255,Z6330,Z2255,Z2255⟩,⟨(R u126 Z3303 126),Z7082,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z791,Z4853,Z791,Z791⟩,⟨Z1734,Z5509,Z1734,Z1734⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6524 u24 24),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3534,Z7465,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R Z7725 u24 24),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z4992 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1893,Z5768,Z1893,Z1893⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6795 u24 24),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4229,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,Z5241,Z1352,Z1352⟩,⟨Z2057,Z6068,Z2057,Z2057⟩,⟨(R u121 Z2963 121),Z6872,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R (R Z4734 u14 14) u78 78),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨Z1590,(R Z5406 u90 90),Z1590,Z1590⟩,⟨(R u46 Z2299 46),Z6382,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3352,(R (R Z7118 u24 24) u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R Z4893 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5538 u117 117),Z1756,Z1756⟩,⟨Z2576,(R Z6558 u28 28),Z2576,Z2576⟩,⟨Z3606,(R Z7524 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R Z7761 u28 28),(R u65 Z70 65)⟩,⟨Z1123,(R (R Z5013 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1928,(R Z5831 u127 127),Z1928,Z1928⟩,⟨(R (R Z2743 u54 54) u61 61),Z6813,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4312 u90 90) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1426,(R Z5314 u90 90),Z1426,Z1426⟩,⟨(R u121 Z2115 121),(R Z6154 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4774,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1643,Z5435,Z1643,Z1643⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6434 u108 108),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3415,Z7158,Z3415,Z3415⟩⟩,⟨⟨(R u20 Z879 20),(R (R (R Z4936 u14 14) u78 78) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u107 Z1793 107),(R (R Z5583 u117 117) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2611,Z6632,Z2611,Z2611⟩,⟨Z3642,(R Z7588 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z4057 u14 14) u78 78) u90 90),Z7802,(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5040 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1975 u110 110),Z5970,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2839,(R Z6834 u24 24),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),(R Z4420 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1475,(R (R Z5336 u90 90) u117 117),Z1475,Z1475⟩,⟨(R Z2160 u58 58),(R Z6280 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3195 126),(R (R Z6988 u24 24) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4811,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5469 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),Z6484,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,(R Z7360 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z935,(R (R Z4954 u14 14) u78 78),Z935,Z935⟩,⟨Z1827,(R (R Z5649 u117 117) u127 127),Z1827,Z1827⟩,⟨Z2646,(R Z6690 u108 108),Z2646,Z2646⟩,⟨Z3703,(R Z7614 u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R (R Z7692 u24 24) u28 28),(R u65 Z22 65)⟩,⟨Z1038,(R (R (R Z4978 u14 14) u78 78) u127 127),Z1038,Z1038⟩,⟨Z1857,Z5725,Z1857,Z1857⟩,⟨(R u56 Z2671 56),Z6765,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4100 u14 14) u78 78),Z7842,(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),(R (R Z5207 u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2021 71),Z6030,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),Z6858,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4676,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1563,(R Z5377 u90 90),Z1563,Z1563⟩,⟨Z2259,Z6340,Z2259,Z2259⟩,⟨Z3321,Z7088,Z3321,Z3321⟩⟩,⟨⟨Z803,Z4862,Z803,Z803⟩,⟨Z1739,Z5514,Z1739,Z1739⟩,⟨Z2507,(R Z6532 u24 24),Z2507,Z2507⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R Z7734 u28 28),(R u1 Z42 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z4997 u14 14) u78 78),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1898,Z5774,Z1898,Z1898⟩,⟨Z2700,Z6799,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z330 71),Z4245,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5270,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2069,Z6084,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6877,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u75 Z577 75),(R (R Z4738 u14 14) u78 78),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R Z1603 u127 127),Z5419,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2308,Z6394,Z2308,Z2308⟩,⟨Z3372,(R Z7126 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z5550 u127 127),Z1760,Z1760⟩,⟨(R (R Z2585 u54 54) u58 58),Z6572,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,Z7547,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,Z7769,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1127,Z1127⟩,⟨(R u46 Z1939 46),(R (R Z5849 u117 117) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z2818 126),(R Z6818 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4368 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5319 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6236,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6896,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4782,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1650,(R Z5439 u117 117),Z1650,Z1650⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6444,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3441,Z7166,Z3441,Z3441⟩⟩,⟨⟨Z909,(R (R (R Z4940 u14 14) u78 78) u90 90),Z909,Z909⟩,⟨(R u107 Z1805 107),(R Z5604 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2620,Z6646,Z2620,Z2620⟩,⟨Z3649,(R Z7592 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4064 u14 14) u78 78),(R Z7808 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5045 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z5984,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6839 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4464,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,(R Z5345 u90 90),Z1495,Z1495⟩,⟨(R Z2187 u110 110),Z6294,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3201 126),(R Z7005 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4822 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5487 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u46 Z2456 46),(R (R Z6496 u24 24) u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3510,Z7390,Z3510,Z3510⟩⟩,⟨⟨Z958,(R (R Z4959 u14 14) u78 78),Z958,Z958⟩,⟨Z1831,Z5670,Z1831,Z1831⟩,⟨Z2651,Z6702,Z2651,Z2651⟩,⟨Z3727,Z7625,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R Z7636 u24 24),(R u1 Z5 1)⟩,⟨(R Z969 u67 67),(R (R (R Z4965 u14 14) u78 78) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1836,Z5693,Z1836,Z1836⟩,⟨Z2660,(R Z6720 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4071 u14 14) u78 78),(R Z7813 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1222,Z1222⟩,⟨(R u7 Z1993 7),Z5996,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z6844 u28 28) u108 108),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4536,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 Z1530 126),(R (R Z5351 u90 90) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2232 107),(R Z6308 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7069,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z775,Z4839,Z775,Z775⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u46 Z2467 46),(R Z6508 u24 24),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3521,(R (R Z7440 u24 24) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R Z7702 u24 24),(R u65 Z31 65)⟩,⟨Z1054,(R (R Z4984 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1867,Z5736,Z1867,Z1867⟩,⟨(R u56 Z2678 56),Z6777,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4116 u14 14) u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),(R Z5221 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2036 56),Z6048,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2956 121),Z6863,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4704,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1577,(R Z5395 u90 90),Z1577,Z1577⟩,⟨(R Z2264 u43 43),(R Z6360 u24 24),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3328,Z7099,Z3328,Z3328⟩⟩,⟨⟨(R Z808 u78 78),(R Z4879 u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1746,Z5522,Z1746,Z1746⟩,⟨(R u121 Z2535 121),(R Z6544 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3577,(R Z7515 u24 24),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z7746 u28 28),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z5004 u14 14) u78 78),Z1108,Z1108⟩,⟨(R Z1920 u117 117),(R Z5784 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2716 u84 84),Z6806,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4263 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,Z5287,Z1372,Z1372⟩,⟨(R Z2079 u120 120),Z6116,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z586,(R (R Z4744 u14 14) u78 78),Z586,Z586⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5425,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2339,(R Z6410 u28 28),Z2339,Z2339⟩,⟨Z3384,Z7140,Z3384,Z3384⟩⟩,⟨⟨Z859,(R (R Z4926 u14 14) u78 78),Z859,Z859⟩,⟨Z1765,(R Z5565 u127 127),Z1765,Z1765⟩,⟨Z2596,Z6596,Z2596,Z2596⟩,⟨Z3619,(R Z7579 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z3975 u14 14) u78 78),Z7779,(R u20 Z158 20)⟩,⟨(R u7 Z1145 7),(R (R Z5031 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1962,(R Z5864 u117 117),Z1962,Z1962⟩,⟨(R u56 Z2828 56),(R Z6825 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z386,Z4392,Z386,Z386⟩,⟨Z1447,(R (R Z5326 u90 90) u127 127),Z1447,Z1447⟩,⟨(R u46 Z2141 46),(R Z6254 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z3118 u108 108),(R Z6928 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4793 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,(R Z5453 u127 127),Z1656,Z1656⟩,⟨(R Z2426 u43 43),(R Z6456 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3469,(R Z7303 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,(R Z5631 u127 127),Z1820,Z1820⟩,⟨Z2637,Z6664,Z2637,Z2637⟩,⟨Z3665,Z7602,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,Z7659,(R u1 Z14 1)⟩,⟨(R u20 Z986 20),(R (R Z4969 u14 14) u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1845,Z5700,Z1845,Z1845⟩,⟨Z2664,(R Z6737 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4083 u14 14) u78 78),Z7822,(R Z268 u14 14)⟩,⟨(R Z1232 u120 120),(R Z5195 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2007 71),Z6012,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z6848,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4632,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1553,(R Z5356 u90 90),Z1553,Z1553⟩,⟨(R (R u107 Z2236 107) u108 108),Z6320,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7077,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4848 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1724,(R Z5504 u117 117),Z1724,Z1724⟩,⟨Z2489,(R Z6516 u24 24),Z2489,Z2489⟩,⟨Z3528,(R Z7457 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R (R Z7708 u24 24) u108 108),Z35⟩,⟨(R Z1073 u117 117),(R (R Z4989 u14 14) u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1879,Z5745,Z1879,Z1879⟩,⟨(R u20 Z2682 20),(R Z6789 u108 108),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4208,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5227,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u56 Z2047 56),(R Z6060 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2960 121),Z6868,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z559,(R (R Z4719 u117 117) u127 127),Z559,Z559⟩,⟨Z1581,(R Z5401 u90 90),Z1581,Z1581⟩,⟨Z2295,Z6374,Z2295,Z2295⟩,⟨Z3339,Z7106,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),Z4887,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,(R Z5531 u127 127),Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z6552 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7519 u24 24),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨Z1115,(R (R (R Z5008 u14 14) u78 78) u117 117),Z1115,Z1115⟩,⟨Z1924,(R Z5822 u127 127),Z1924,Z1924⟩,⟨Z2735,Z6810,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),(R Z4292 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u75 Z1384 75),(R Z5302 u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u57 Z2093 57),(R Z6130 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6889,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z615,(R (R Z4749 u14 14) u78 78),Z615,Z615⟩,⟨Z1638,Z5431,Z1638,Z1638⟩,⟨(R Z2346 u110 110),Z6424,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3390,Z7147,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z876 20),(R (R Z4931 u14 14) u78 78),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1790 u43 43),(R Z5576 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2605,Z6620,Z2605,Z2605⟩,⟨Z3635,(R (R Z7584 u24 24) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z185,(R Z4036 u117 117),Z7798,Z185⟩,⟨(R u71 Z1158 71),(R (R Z5036 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u110 110),Z5958,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2834 56),(R Z6830 u24 24),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4405 u117 117),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5333 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2149 46),Z6268,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3123 u108 108),(R Z6961 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z725 7),Z4803,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5466,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,Z6472,Z2431,Z2431⟩,⟨Z3498,(R (R Z7349 u24 24) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1824,(R Z5639 u117 117),Z1824,Z1824⟩,⟨Z2643,Z6680,Z2643,Z2643⟩,⟨Z3690,Z7611,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R (R Z7689 u24 24) u28 28),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z4974 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1851,Z5710,Z1851,Z1851⟩,⟨Z2668,Z6743,Z2668,Z2668⟩⟩,⟨⟨Z289,(R (R Z4095 u14 14) u78 78),(R Z7828 u108 108),Z289⟩,⟨(R u57 Z1239 57),(R Z5201 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),Z6022,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6855,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4652,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1559,(R (R Z5372 u90 90) u127 127),Z1559,Z1559⟩,⟨Z2256,Z6332,Z2256,Z2256⟩,⟨(R u126 Z3306 126),(R Z7084 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z794,Z4854,Z794,Z794⟩,⟨Z1735,Z5510,Z1735,Z1735⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6526 u24 24),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3563,(R Z7470 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R (R Z7728 u24 24) u108 108),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z4994 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1894,Z5769,Z1894,Z1894⟩,⟨(R u20 Z2686 20),(R Z6796 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,(R Z5243 u117 117),Z1359,Z1359⟩,⟨Z2058,Z6072,Z2058,Z2058⟩,⟨(R u121 Z2964 121),(R Z6874 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u75 Z573 75),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1600,(R (R Z5407 u90 90) u127 127),Z1600,Z1600⟩,⟨(R u46 Z2300 46),Z6384,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3353,(R Z7120 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R Z4897 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z5541 u127 127),Z1757,Z1757⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6560 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3608,(R Z7526 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R (R Z7764 u28 28) u108 108),(R u65 Z71 65)⟩,⟨Z1124,(R (R Z5014 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u46 Z1929 46),(R Z5833 u117 117),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6814 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4320,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R Z5315 u90 90),Z1427,Z1427⟩,⟨(R u121 Z2117 121),Z6162,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6893,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4777,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1644,Z5436,Z1644,Z1644⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6436 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3417,(R Z7163 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z880 20),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1794,(R Z5586 u127 127),Z1794,Z1794⟩,⟨Z2612,Z6636,Z2612,Z2612⟩,⟨Z3644,(R Z7589 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R (R Z4059 u14 14) u78 78) u90 90),Z7803,(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z5041 u14 14) u78 78) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1976 u110 110),Z5972,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2851,(R (R Z6835 u24 24) u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4448,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1485,(R Z5338 u90 90),Z1485,Z1485⟩,⟨Z2171,Z6284,Z2171,Z2171⟩,⟨(R u126 Z3197 126),(R Z6990 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4818,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z5471,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u127 127),Z6488,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,(R Z7366 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z943,(R (R Z4955 u14 14) u78 78),Z943,Z943⟩,⟨Z1828,(R Z5652 u127 127),Z1828,Z1828⟩,⟨Z2647,(R Z6692 u108 108),Z2647,Z2647⟩,⟨Z3708,Z7621,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R (R (R Z7693 u24 24) u28 28) u108 108),(R u65 Z23 65)⟩,⟨Z1044,(R (R Z4979 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1860,Z5730,Z1860,Z1860⟩,⟨(R u56 Z2672 56),Z6766,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z296,(R (R Z4103 u14 14) u78 78),(R Z7844 u108 108),Z296⟩,⟨(R u121 Z1274 121),Z5208,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),Z6032,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z6859 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z4680 u117 117),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1566,(R (R Z5378 u90 90) u117 117),Z1566,Z1566⟩,⟨Z2260,Z6342,Z2260,Z2260⟩,⟨Z3322,Z7090,Z3322,Z3322⟩⟩,⟨⟨Z804,Z4863,Z804,Z804⟩,⟨Z1740,Z5515,Z1740,Z1740⟩,⟨(R u57 Z2509 57),(R Z6534 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7500,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R Z7736 u28 28),(R u1 Z43 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z4998 u14 14) u78 78) u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1899,Z5777,Z1899,Z1899⟩,⟨Z2706,Z6800,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z331 71),Z4247,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5271,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2071,Z6092,Z2071,Z2071⟩,⟨Z3018,(R Z6878 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z578 75),(R (R Z4739 u14 14) u78 78),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R Z1604 u127 127),Z5420,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2310,Z6400,Z2310,Z2310⟩,⟨Z3373,(R Z7127 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4922 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,Z5559,Z1761,Z1761⟩,⟨(R (R Z2586 u54 54) u58 58),Z6576,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3614,(R Z7548 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,Z7771,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R (R Z5019 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1951,(R Z5853 u117 117),Z1951,Z1951⟩,⟨(R (R Z2821 u117 117) u120 120),Z6820,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4371,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5320 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6240,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6897 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4783 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1652,Z5441,Z1652,Z1652⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨Z3443,(R Z7167 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4941 u14 14) u78 78) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),(R Z5607 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2623,Z6648,Z2623,Z2623⟩,⟨Z3651,(R (R Z7593 u28 28) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4065 u14 14) u78 78),Z7809,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5046 u14 14) u78 78) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),(R Z5986 u24 24),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6840 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4468 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,(R Z5346 u90 90),Z1496,Z1496⟩,⟨(R (R Z2188 u108 108) u110 110),Z6296,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 Z3203 126),Z7017,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4828,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u65 Z1698 65),Z5488,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2458 46),(R Z6500 u24 24),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3512,(R Z7400 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z4960 u14 14) u78 78),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1832,(R Z5671 u127 127),Z1832,Z1832⟩,⟨Z2652,Z6708,Z2652,Z2652⟩,⟨Z3729,(R Z7629 u108 108),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R Z7638 u24 24),(R u1 Z6 1)⟩,⟨(R u20 Z973 20),(R (R Z4966 u14 14) u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨Z2661,(R Z6727 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4072 u14 14) u78 78),(R Z7814 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5053 u14 14) u78 78) u117 117) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1995 7),Z6000,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z6845 u28 28),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z470,Z4564,Z470,Z470⟩,⟨(R u126 Z1535 126),(R Z5352 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z6310 u28 28),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3231,Z7070,Z3231,Z3231⟩⟩,⟨⟨Z777,Z4842,Z777,Z777⟩,⟨Z1706,(R Z5495 u117 117),Z1706,Z1706⟩,⟨(R u46 Z2469 46),(R Z6510 u24 24),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3522,(R Z7442 u24 24),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R Z7703 u24 24),(R u65 Z32 65)⟩,⟨Z1060,(R (R Z4985 u14 14) u78 78),Z1060,Z1060⟩,⟨(R Z1868 u108 108),Z5738,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6779,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4119 u14 14) u78 78) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1282 u90 90),Z5222,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2041,Z6052,Z2041,Z2041⟩,⟨(R u121 Z2957 121),Z6864,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4707 u127 127),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1578,(R (R Z5396 u90 90) u127 127),Z1578,Z1578⟩,⟨(R Z2266 u43 43),(R Z6362 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3331,Z7100,Z3331,Z3331⟩⟩,⟨⟨Z809,(R Z4882 u127 127),Z809,Z809⟩,⟨Z1749,Z5524,Z1749,Z1749⟩,⟨(R u121 Z2541 121),(R Z6546 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7516 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨Z1112,(R (R Z5005 u14 14) u78 78),Z1112,Z1112⟩,⟨(R Z1921 u117 117),(R (R Z5785 u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6807 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4264 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u75 Z1373 75),Z5292,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2080 u120 120),Z6118,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3031 57),Z6886,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z589,(R (R Z4745 u14 14) u78 78),Z589,Z589⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5426,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2342 u110 110),(R Z6412 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3385,(R Z7141 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z864,(R (R Z4927 u14 14) u78 78),Z864,Z864⟩,⟨(R Z1787 u43 43),Z5566,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2598,Z6600,Z2598,Z2598⟩,⟨Z3620,(R Z7580 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z3976 u14 14) u78 78),(R Z7787 u108 108),(R u20 Z160 20)⟩,⟨(R u7 Z1146 7),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R Z5868 u127 127),Z1963,Z1963⟩,⟨(R u56 Z2829 56),Z6826,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z387,Z4396,Z387,Z387⟩,⟨Z1461,(R Z5327 u90 90),Z1461,Z1461⟩,⟨(R u46 Z2143 46),(R Z6256 u28 28),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3119,(R Z6942 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4795 u90 90) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,Z5458,Z1657,Z1657⟩,⟨(R Z2427 u43 43),Z6460,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3470,(R Z7309 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,(R Z5634 u117 117),Z1821,Z1821⟩,⟨Z2638,Z6668,Z2638,Z2638⟩,⟨Z3668,Z7605,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,Z7662,(R u1 Z15 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R (R Z4971 u14 14) u78 78),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1847,(R Z5701 u127 127),Z1847,Z1847⟩,⟨Z2665,Z6739,Z2665,Z2665⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4084 u14 14) u78 78),(R Z7823 u108 108),(R Z269 u14 14)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5196 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2010 71),(R Z6014 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z6849,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4636 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1554,(R Z5358 u90 90),Z1554,Z1554⟩,⟨Z2253,Z6324,Z2253,Z2253⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7078 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z783,Z4849,Z783,Z783⟩,⟨Z1726,(R (R Z5505 u117 117) u127 127),Z1726,Z1726⟩,⟨Z2500,(R (R Z6518 u24 24) u108 108),Z2500,Z2500⟩,⟨Z3530,Z7463,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7717 u24 24),(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z4990 u14 14) u78 78) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1885,Z5766,Z1885,Z1885⟩,⟨(R u56 Z2683 56),Z6793,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4224,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5234 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2049 56),(R Z6062 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2961 121),Z6869,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z561,(R (R Z4720 u117 117) u127 127),Z561,Z561⟩,⟨Z1582,(R (R Z5402 u90 90) u127 127),Z1582,Z1582⟩,⟨(R u46 Z2296 46),Z6376,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3341,(R Z7107 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z817 1),(R Z4888 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z5535,Z1754,Z1754⟩,⟨(R Z2556 u117 117),(R (R Z6554 u28 28) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,(R Z7520 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7757 u28 28),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z5010 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1925,Z5826,Z1925,Z1925⟩,⟨(R (R Z2740 u54 54) u61 61),Z6811,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4296 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u75 Z1387 75),(R Z5312 u127 127),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R Z2105 u43 43),(R Z6132 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3048 121),(R Z6890 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z618,(R (R (R Z4750 u14 14) u78 78) u127 127),Z618,Z618⟩,⟨Z1640,Z5432,Z1640,Z1640⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨Z3412,(R Z7148 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1791 u43 43),(R Z5577 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2607,Z6622,Z2607,Z2607⟩,⟨Z3637,(R Z7585 u24 24),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4055 u14 14) u78 78),(R Z7799 u108 108),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5037 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u110 110),Z5960,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2836,(R Z6831 u24 24),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z418 65),(R Z4408 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5334 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6982 u24 24) u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4806,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5467,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2432 107),Z6476,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3500,(R Z7357 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z4952 u14 14) u78 78),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1825,(R Z5642 u127 127),Z1825,Z1825⟩,⟨Z2644,Z6682,Z2644,Z2644⟩,⟨Z3691,Z7612,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R (R Z7690 u24 24) u28 28),(R u65 Z20 65)⟩,⟨Z1032,(R (R (R Z4975 u14 14) u78 78) u117 117),Z1032,Z1032⟩,⟨Z1854,Z5715,Z1854,Z1854⟩,⟨Z2669,(R Z6744 u108 108),Z2669,Z2669⟩⟩,⟨⟨Z292,(R (R Z4096 u14 14) u78 78),Z7832,Z292⟩,⟨(R u57 Z1242 57),(R Z5202 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),Z6024,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z6856,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u75 Z522 75),Z4656,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1560,(R Z5375 u90 90),Z1560,Z1560⟩,⟨Z2257,(R Z6334 u108 108),Z2257,Z2257⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7085 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z801,Z4857,Z801,Z801⟩,⟨Z1736,Z5511,Z1736,Z1736⟩,⟨(R Z2504 u110 110),(R Z6528 u24 24),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3564,(R Z7475 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R (R Z7729 u24 24) u108 108),(R u1 Z40 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4995 u14 14) u78 78),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1895,Z5772,Z1895,Z1895⟩,⟨Z2694,Z6797,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),Z4232,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5245,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2061,Z6076,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6875,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u75 Z574 75),(R (R Z4736 u14 14) u78 78),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1601 u127 127),(R (R Z5411 u90 90) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u46 Z2302 46),(R Z6386 u108 108),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3355,(R Z7123 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R Z4899 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5543,Z1758,Z1758⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6562 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,(R (R Z7527 u28 28) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z87,Z3881,(R Z7766 u28 28),Z87⟩,⟨Z1125,(R (R Z5015 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1931,(R (R Z5834 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6815,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4352,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1430,(R Z5316 u90 90),Z1430,Z1430⟩,⟨(R u121 Z2119 121),Z6164,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6894,Z3071,Z3071⟩⟩,⟨⟨Z625,Z4778,Z625,Z625⟩,⟨Z1646,Z5437,Z1646,Z1646⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6440,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3420,Z7164,Z3420,Z3420⟩⟩,⟨⟨Z882,(R (R (R Z4938 u14 14) u78 78) u90 90),Z882,Z882⟩,⟨(R u107 Z1796 107),(R Z5594 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2613,(R Z6640 u108 108),Z2613,Z2613⟩,⟨Z3645,(R Z7590 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7804 u108 108),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5042 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5976,Z1977,Z1977⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6836 u24 24),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4452,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1487,(R (R Z5339 u90 90) u127 127),Z1487,Z1487⟩,⟨(R (R Z2183 u108 108) u110 110),Z6288,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3199 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4819,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u65 Z1692 65),(R Z5472 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6492,Z2454,Z2454⟩,⟨Z3506,Z7372,Z3506,Z3506⟩⟩,⟨⟨Z954,(R (R Z4956 u14 14) u78 78),Z954,Z954⟩,⟨Z1829,Z5665,Z1829,Z1829⟩,⟨Z2648,(R Z6694 u108 108),Z2648,Z2648⟩,⟨Z3725,Z7622,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R (R Z7695 u24 24) u28 28),(R u65 Z28 65)⟩,⟨Z1046,(R (R Z4980 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1863,(R Z5731 u127 127),Z1863,Z1863⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6767,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4104 u14 14) u78 78),Z7846,(R Z297 u78 78)⟩,⟨(R u121 Z1276 121),Z5209,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),Z6040,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z6860,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u75 Z531 75),Z4688,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1568,(R Z5380 u90 90),Z1568,Z1568⟩,⟨Z2261,Z6348,Z2261,Z2261⟩,⟨Z3323,(R Z7091 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z805 u78 78),(R Z4864 u117 117),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1741,Z5516,Z1741,Z1741⟩,⟨(R u57 Z2512 57),(R Z6536 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R (R Z7512 u24 24) u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R (R Z7737 u28 28) u108 108),(R u1 Z44 1)⟩,⟨Z1103,(R (R Z5000 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1902,(R Z5778 u127 127),Z1902,Z1902⟩,⟨(R Z2713 u120 120),Z6801,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5275,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2074,Z6100,Z2074,Z2074⟩,⟨(R u57 Z3019 57),(R Z6879 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u75 Z580 75),(R (R Z4740 u14 14) u78 78),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1605 u127 127),Z5421,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2332,Z6404,Z2332,Z2332⟩,⟨Z3375,(R (R Z7133 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4923 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5560,Z1762,Z1762⟩,⟨Z2587,Z6580,Z2587,Z2587⟩,⟨Z3615,(R Z7557 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7772 u108 108),Z141⟩,⟨Z1129,(R (R (R Z5020 u14 14) u78 78) u127 127),Z1129,Z1129⟩,⟨Z1953,Z5855,Z1953,Z1953⟩,⟨Z2825,Z6821,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4372,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5321 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6244,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6898,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z651,(R Z4787 u90 90),Z651,Z651⟩,⟨Z1653,Z5444,Z1653,Z1653⟩,⟨Z2404,Z6448,Z2404,Z2404⟩,⟨Z3445,(R Z7169 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1814 u67 67),(R Z5613 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2632,Z6652,Z2632,Z2632⟩,⟨Z3656,(R Z7594 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4067 u14 14) u78 78),Z7810,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),(R Z5988 u24 24),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6841 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z440,Z4473,Z440,Z440⟩,⟨Z1497,(R Z5347 u90 90),Z1497,Z1497⟩,⟨(R u107 Z2226 107),Z6300,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3204 126),Z7036,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4833,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u65 Z1700 65),Z5489,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z6502 u24 24),Z2459,Z2459⟩,⟨Z3515,(R Z7407 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z4961 u14 14) u78 78),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1833,(R Z5683 u117 117),Z1833,Z1833⟩,⟨Z2655,Z6710,Z2655,Z2655⟩,⟨Z3732,(R (R Z7633 u24 24) u28 28),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R (R Z7639 u24 24) u108 108),(R u1 Z7 1)⟩,⟨(R u20 Z974 20),(R (R Z4967 u14 14) u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1838,(R Z5697 u127 127),Z1838,Z1838⟩,⟨Z2662,Z6734,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4075 u14 14) u78 78),Z7815,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5056 u14 14) u78 78) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1996 7),Z6004,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6846 u28 28),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z481,Z4624,Z481,Z481⟩,⟨(R u126 Z1541 126),(R Z5353 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z6312 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7073,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z778,Z4843,Z778,Z778⟩,⟨Z1712,(R Z5498 u127 127),Z1712,Z1712⟩,⟨Z2472,(R Z6512 u24 24),Z2472,Z2472⟩,⟨Z3524,(R (R Z7449 u28 28) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R Z7705 u24 24),(R u65 Z33 65)⟩,⟨Z1070,(R (R Z4986 u14 14) u78 78),Z1070,Z1070⟩,⟨(R Z1869 u108 108),(R Z5739 u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2680,(R Z6782 u24 24),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4120 u14 14) u78 78) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5223,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2042 56),Z6056,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2958 121),(R Z6865 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z546,(R Z4708 u127 127),Z546,Z546⟩,⟨Z1579,(R Z5397 u90 90),Z1579,Z1579⟩,⟨(R Z2267 u43 43),Z6368,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3333,Z7102,Z3333,Z3333⟩⟩,⟨⟨(R Z810 u78 78),Z4883,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1750,Z5525,Z1750,Z1750⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z7517 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z7752 u28 28),(R u65 Z65 65)⟩,⟨Z1113,(R (R Z5006 u14 14) u78 78),Z1113,Z1113⟩,⟨(R Z1922 u117 117),(R Z5788 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6808 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4289 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u75 Z1375 75),Z5296,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2081 u120 120),(R Z6126 u24 24),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),Z6887,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4746 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1634,(R Z5427 u117 117),Z1634,Z1634⟩,⟨(R Z2344 u110 110),Z6416,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3386,Z7145,Z3386,Z3386⟩⟩,⟨⟨Z873,(R (R Z4929 u14 14) u78 78),Z873,Z873⟩,⟨Z1788,(R Z5568 u117 117),Z1788,Z1788⟩,⟨Z2599,Z6604,Z2599,Z2599⟩,⟨Z3632,(R Z7581 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3984,Z7795,(R u20 Z161 20)⟩,⟨(R u7 Z1148 7),(R (R Z5034 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1966,(R (R Z5871 u117 117) u127 127),Z1966,Z1966⟩,⟨(R u56 Z2830 56),Z6828,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4400,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,(R Z5328 u90 90),Z1464,Z1464⟩,⟨Z2145,Z6260,Z2145,Z2145⟩,⟨(R Z3120 u108 108),(R Z6948 u24 24),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4797 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1658,(R Z5463 u127 127),Z1658,Z1658⟩,⟨(R u107 Z2428 107),Z6464,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,(R Z7316 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z917,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z917,Z917⟩,⟨Z1822,(R Z5637 u127 127),Z1822,Z1822⟩,⟨Z2640,Z6672,Z2640,Z2640⟩,⟨Z3670,Z7607,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R Z7663 u108 108),(R u1 Z16 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R (R Z4972 u14 14) u78 78),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1848,(R (R Z5704 u117 117) u127 127),Z1848,Z1848⟩,⟨Z2666,Z6740,Z2666,Z2666⟩⟩,⟨⟨Z270,(R (R Z4091 u14 14) u78 78),Z7825,Z270⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5198 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2012 71),(R Z6016 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6851,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4644,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1557,(R (R Z5362 u90 90) u127 127),Z1557,Z1557⟩,⟨Z2254,Z6328,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z7079,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z784 u14 14),Z4852,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1729,(R Z5508 u127 127),Z1729,Z1729⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6520 u24 24) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3531,(R Z7464 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R (R Z7723 u24 24) u108 108),(R u1 Z37 1)⟩,⟨(R Z1075 u117 117),(R (R Z4991 u14 14) u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1888,(R Z5767 u127 127),Z1888,Z1888⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6794,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4228,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z5235,Z1341,Z1341⟩,⟨Z2052,(R Z6064 u28 28),Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z6870 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,(R Z4732 u127 127),Z564,Z564⟩,⟨Z1584,(R Z5403 u90 90),Z1584,Z1584⟩,⟨(R u46 Z2297 46),Z6380,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3351,Z7113,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z823 1),(R Z4890 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨Z2560,(R (R Z6556 u28 28) u108 108),Z2560,Z2560⟩,⟨Z3596,(R Z7521 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z7760 u28 28),(R u65 Z69 65)⟩,⟨Z1118,(R (R (R Z5011 u14 14) u78 78) u127 127),Z1118,Z1118⟩,⟨(R u46 Z1926 46),(R Z5828 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6812,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4308 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,(R Z5313 u90 90),Z1389,Z1389⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6152,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4768 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1641,Z5433,Z1641,Z1641⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6432,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3413,Z7153,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z4935 u14 14) u78 78),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1792,(R Z5580 u127 127),Z1792,Z1792⟩,⟨Z2608,Z6628,Z2608,Z2608⟩,⟨Z3641,(R Z7586 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4056 u14 14) u78 78),Z7801,(R Z189 u67 67)⟩,⟨(R u71 Z1163 71),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1974 u110 110),Z5968,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2838,(R Z6832 u24 24),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),Z4416,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5335 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2154 46),Z6276,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6985 u24 24),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4807,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u1 Z1668 1),Z5468,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2434 107),(R Z6480 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,(R (R Z7358 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4953 u14 14) u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1826,(R Z5646 u127 127),Z1826,Z1826⟩,⟨Z2645,Z6688,Z2645,Z2645⟩,⟨Z3696,Z7613,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R (R Z7691 u24 24) u28 28),(R u65 Z21 65)⟩,⟨Z1034,(R (R Z4977 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1856,(R Z5716 u127 127),Z1856,Z1856⟩,⟨(R u20 Z2670 20),Z6747,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4099 u14 14) u78 78),Z7835,(R Z294 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5206 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2019 71),Z6028,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),Z6857,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z4660 u117 117),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1562,(R Z5376 u90 90),Z1562,Z1562⟩,⟨Z2258,Z6338,Z2258,Z2258⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩,⟨⟨Z802,Z4861,Z802,Z802⟩,⟨Z1738,Z5513,Z1738,Z1738⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6530 u24 24),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3566,(R Z7490 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R Z7731 u24 24),(R u1 Z41 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z4996 u14 14) u78 78),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1897,(R Z5773 u127 127),Z1897,Z1897⟩,⟨Z2695,Z6798,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z326 71),Z4236,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z5246 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2067,Z6080,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6876,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u75 Z575 75),(R (R Z4737 u14 14) u78 78),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1602 u127 127),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u46 Z2304 46),Z6392,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3359,(R (R Z7124 u24 24) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4900 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5549,Z1759,Z1759⟩,⟨(R Z2584 u58 58),(R Z6568 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3611,(R Z7529 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R Z7768 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R (R Z5016 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6817,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4364,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1439,(R Z5317 u90 90),Z1439,Z1439⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6168,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6895,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4779,Z644,Z644⟩,⟨Z1649,Z5438,Z1649,Z1649⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6442,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3434,Z7165,Z3434,Z3434⟩⟩,⟨⟨Z897,(R (R (R Z4939 u14 14) u78 78) u90 90),Z897,Z897⟩,⟨(R u107 Z1799 107),(R Z5597 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2619,Z6644,Z2619,Z2619⟩,⟨Z3647,(R Z7591 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4063 u14 14) u78 78),Z7806,Z194⟩,⟨(R u71 Z1171 71),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z5980,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6837 u24 24),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4456 u117 117),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1490,(R Z5340 u90 90),Z1490,Z1490⟩,⟨(R (R Z2185 u108 108) u110 110),Z6292,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 Z3200 126),(R Z6999 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4821,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2455 46),(R (R Z6494 u24 24) u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3509,Z7375,Z3509,Z3509⟩⟩,⟨⟨Z956,(R (R Z4958 u14 14) u78 78),Z956,Z956⟩,⟨Z1830,Z5666,Z1830,Z1830⟩,⟨Z2649,(R Z6700 u108 108),Z2649,Z2649⟩,⟨Z3726,(R Z7623 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3803,(R (R Z7696 u24 24) u28 28),(R u65 Z29 65)⟩,⟨Z1047,(R (R Z4981 u14 14) u78 78),Z1047,Z1047⟩,⟨(R Z1865 u108 108),Z5732,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u20 Z2675 20),Z6771,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4107 u14 14) u78 78) u117 117),Z7848,(R Z298 u78 78)⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2024,Z6044,Z2024,Z2024⟩,⟨(R u121 Z2954 121),Z6861,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R Z4692 u127 127),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1572,(R (R Z5381 u90 90) u127 127),Z1572,Z1572⟩,⟨Z2262,Z6356,Z2262,Z2262⟩,⟨Z3325,(R Z7096 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R Z806 u78 78),Z4866,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1743,(R Z5517 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2516 57),(R Z6538 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,(R Z7513 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z7739 u28 28),(R u1 Z45 1)⟩,⟨Z1105,(R (R (R Z5001 u14 14) u78 78) u127 127),Z1105,Z1105⟩,⟨(R Z1918 u117 117),Z5781,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6802 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4252 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1369,(R Z5276 u127 127),Z1369,Z1369⟩,⟨(R Z2077 u120 120),Z6108,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6880 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z583,(R (R Z4741 u14 14) u78 78),Z583,Z583⟩,⟨Z1606,Z5423,Z1606,Z1606⟩,⟨Z2334,(R Z6406 u24 24),Z2334,Z2334⟩,⟨Z3380,(R Z7135 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4924 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5561,Z1763,Z1763⟩,⟨Z2589,Z6584,Z2589,Z2589⟩,⟨Z3616,(R Z7568 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z3898 u14 14) u78 78),Z7777,(R u20 Z153 20)⟩,⟨(R u7 Z1141 7),(R (R Z5029 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,(R Z5856 u127 127),Z1954,Z1954⟩,⟨(R u56 Z2826 56),Z6822,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z369 71),Z4376,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1445 u84 84),(R Z5322 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2128 121),Z6248,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3102,Z6899,Z3102,Z3102⟩⟩,⟨⟨Z705,(R Z4789 u90 90),Z705,Z705⟩,⟨Z1654,Z5447,Z1654,Z1654⟩,⟨(R Z2423 u43 43),(R Z6450 u24 24),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3446,Z7172,Z3446,Z3446⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R Z5616 u127 127),Z1818,Z1818⟩,⟨Z2634,Z6656,Z2634,Z2634⟩,⟨Z3661,(R Z7595 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4068 u14 14) u78 78),Z7811,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R (R Z5049 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u7 Z1990 7),(R Z5990 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6842 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z456,Z4487,Z456,Z456⟩,⟨Z1498,(R (R Z5348 u90 90) u117 117),Z1498,Z1498⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6304,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3206 126),Z7053,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4834 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,(R Z6504 u24 24),Z2461,Z2461⟩,⟨Z3517,(R Z7412 u24 24),Z3517,Z3517⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z4962 u14 14) u78 78) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1834,(R Z5686 u127 127),Z1834,Z1834⟩,⟨Z2657,Z6712,Z2657,Z2657⟩,⟨Z3750,(R Z7634 u24 24),Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38025 ok38025)
