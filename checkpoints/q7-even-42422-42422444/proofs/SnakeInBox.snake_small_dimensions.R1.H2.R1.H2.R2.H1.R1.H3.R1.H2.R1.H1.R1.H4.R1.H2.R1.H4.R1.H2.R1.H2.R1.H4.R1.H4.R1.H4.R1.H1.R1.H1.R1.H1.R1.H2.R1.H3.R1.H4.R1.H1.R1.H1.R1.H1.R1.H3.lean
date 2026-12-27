import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s40997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 7231871355800711905300) (lf 57349)) (node (lf 127005875298467) (lf 1117009263874179112) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514207752328) (lf 981894677043822664) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315693613) (lf 138001863180330) (lf 7315693613) (lf 7315693613))) (node (node (lf 110511187435657) (lf 136348770959400) (lf 891797393312661530) (lf 110511187435657)) (node (lf 91880723694654925561987088) (lf 105565330604086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 136347898544234) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 16442392656) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 102263910383674) (lf 7453340380972290916390) (lf 1204243)) (node (lf 105015911276699) (lf 15033253984) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 138001058463756) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 74772159741960) (lf 3547567) (lf 3547567))) (node (node (lf 172045) (lf 123155503644696) (lf 999907975236354118) (lf 172045)) (node (lf 13624729795) (lf 864793391492759610) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 137999044395034) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 7231817308207136849932) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597573) (lf 3424627) (lf 909808493958610964) (lf 1597573)) (node (lf 58827831877675) (lf 119858310889516) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 8412670172889455689804) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503584176538449985582) (lf 1103492971191943216) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5167751181) (lf 13422878792) (lf 891797393983979546) (lf 5167751181)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 1103463281693196296) (lf 1728659) (lf 1728659)) (node (lf 2056315) (lf 7305541231908302716936) (lf 2056315) (lf 2056315))) (node (node (lf 5704425477) (lf 112159515033676) (lf 909831583300042794) (lf 5704425477)) (node (lf 69823216705591) (lf 8043618185729653817398) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241869901) (lf 137998641578004) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 855758701360300040) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 8043735262827291246616) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 981886980462428218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1103473179177041956) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 101164465340428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 891803990382395414) (lf 2483134469)) (node (lf 11068532859376786243596) (lf 7527136367765052981292) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114897932) (lf 1026932873683042380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007715) (lf 134705074077790) (lf 1007715) (lf 1007715))) (node (node (lf 647215) (lf 15435874315) (lf 7453277329477995986980) (lf 647215)) (node (lf 11437512784544503480342) (lf 112163608428616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002017000365523092) (lf 1103486371437723656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105565) (lf 792708304429301768) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 119855223881739) (lf 909823887658270768) (lf 13745439023113)) (node (lf 864796144299327646) (lf 9150485880549023481910) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825498701915) (lf 1103492969312894996) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 999873890375827464) (lf 3195173) (lf 3195173))) (node (node (lf 6644129827) (lf 1116987273641295912) (lf 6644129827) (lf 6644129827)) (node (lf 7822338331541218279556) (lf 8486421113790339317824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 134701180977188) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 909804095912099852) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 819738704393715736) (lf 108857557303318) (lf 188423)) (node (lf 7449485359) (lf 954857687458938924) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 9150612001129799385178) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 138001863278660) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581133446) (lf 981884783653765174) (lf 90165859713060) (lf 7600842271574581133446)) (node (lf 105565532897432) (lf 13691240524) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526963769417) (lf 666609718516678668) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544365527102) (lf 7231862342004387381256) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 136348771008632) (lf 882809985938522174) (lf 1269787)) (node (lf 1153027620231151800) (lf 8412724203990356328502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690018385) (lf 138001460477974) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 666609716033650700) (lf 3326251) (lf 3326251))) (node (node (lf 1026915284114751620) (lf 900819985864507432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 1116998268758081600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930565173291) (lf 1130512369261789222) (lf 59930565173291) (lf 59930565173291)) (node (lf 3162463) (lf 7231817312605183361044) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548869) (lf 3441003) (lf 747678907909849108) (lf 548869)) (node (lf 1035927981531652230) (lf 1026943867054456872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 1008916274808094792) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941677) (lf 138002265882666) (lf 1941677) (lf 1941677))) (node (node (lf 900803497552822404) (lf 981879286095626284) (lf 7305703371390492999706) (lf 900803497552822404)) (node (lf 11879702701) (lf 119858981978166) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 137999716098084) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040055) (lf 138004682096720) (lf 2040055) (lf 2040055))) (node (node (lf 5570224147) (lf 105560230330379) (lf 891803991590617126) (lf 5570224147)) (node (lf 1126003273486450842) (lf 15301689444) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610245066955) (lf 1103490769752735756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 7453277314084833198088) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 8265042167208377647162) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 1103489671180615706) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 693631314334793740) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3408249) (lf 999880487445594132) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 11543593004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 954875279644983372) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 134701986283568) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835717) (lf 14630469643) (lf 8781559990880253329434) (lf 112711552835717)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1103466580228128776) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 5682263782215928414216) (lf 1007675) (lf 1007675))) (node (node (lf 954846693886673028) (lf 1008922873824018516) (lf 108857557303338) (lf 954846693886673028)) (node (lf 96111964126363120197550110) (lf 837769594705231926) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794717) (lf 1130493676355878932) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 7453367386077380771848) (lf 3277079) (lf 3277079))) (node (node (lf 532505) (lf 954846692342661144) (lf 532505) (lf 532505)) (node (lf 125907571876035) (lf 1035930175990972474) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012121219110) (lf 134702523777060) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 7453277316283856453644) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 882802288551657494) (lf 9463472261)) (node (lf 103915460010125) (lf 900814490588217388) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 981901275455766612) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 1130511271360757822) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 1138794) (lf 101166076264484) (lf 1302673)) (node (lf 135802102669479) (lf 125357748158536) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104774) (lf 1103490769484300296) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007229) (lf 909801896485765128) (lf 2007229) (lf 2007229))) (node (node (lf 48929945346057) (lf 123154631311456) (lf 104465953325118) (lf 48929945346057)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 134700107235348) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 8781650052977196253192) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 12885426216) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 8412670166292385923136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711999717) (lf 1130534359360454692) (lf 16711999717) (lf 16711999717)) (node (lf 3473749) (lf 738671705165316116) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 1116976279532273688) (lf 738675004102967322) (lf 1368199)) (node (lf 4228243495) (lf 8412724198492798189612) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 8486529217773582450784) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1130534361507938372) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 100064887291958) (lf 828759099599880230) (lf 3288473613)) (node (lf 136352328261784) (lf 126458065109076) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691792317210304249880) (lf 134699569823756) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105569) (lf 738665111585325064) (lf 2105569) (lf 2105569))) (node (node (lf 50031738740763) (lf 83569997578264) (lf 909831584239665214) (lf 50031738740763)) (node (lf 1597507) (lf 9150611981338590085174) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 138002265882646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 693631310174011404) (lf 3178801) (lf 3178801))) (node (node (lf 1368103) (lf 981886979388424232) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8043699260418551283784) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 137999850012710) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 693635712381304852) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3211631) (lf 7453277320681902964756) (lf 286739)) (node (lf 26940786647049) (lf 8456585256) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 9150611991234194735176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 16845045802) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 94567329153068) (lf 891813891624452122) (lf 221195)) (node (lf 11879686289) (lf 12214681654) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 138001863581764) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 138004682096728) (lf 2023607) (lf 2023607))) (node (node (lf 12013707411) (lf 109960491778120) (lf 8781559997477323096102) (lf 12013707411)) (node (lf 12953559213) (lf 136354877866086) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675210) (lf 134699570298892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 891813890416492552) (lf 3178765) (lf 3178765))) (node (node (lf 778271) (lf 8412580072309605793816) (lf 778271) (lf 778271)) (node (lf 46734412128323) (lf 9150485882748046737466) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134568224772871192612) (lf 909811794976522266) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 7305649320498383061004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3506553) (lf 891797393312530454) (lf 1597587)) (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 981896877409255500) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105521) (lf 134703329247300) (lf 2105521) (lf 2105521))) (node (node (lf 918828891648401546) (lf 15033171979) (lf 7453232293481722200100) (lf 918828891648401546)) (node (lf 34638307680279) (lf 116561118134336) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762974726248130400632900) (lf 1103473177297993736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 893021) (lf 828743704423596040) (lf 893021) (lf 893021))) (node (node (lf 116558434312324) (lf 1117009264881107028) (lf 1071967769371164714) (lf 116558434312324)) (node (lf 106115691405487) (lf 9150449851752004452406) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 137998641741844) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 891787498379329544) (lf 3375389) (lf 3375389))) (node (node (lf 794689) (lf 11543085096) (lf 794689) (lf 794689)) (node (lf 117111747322053) (lf 7822320312737077985344) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007335) (lf 1103489671851704356) (lf 15504007335) (lf 15504007335)) (node (lf 3391821) (lf 891813890684928012) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 96762929217558) (lf 10000375941)) (node (lf 1062946280693858444) (lf 8043699245025388494892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062962225558880396) (lf 1026937271729553492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 134702925807678) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 1032199) (lf 7305793448880598712356) (lf 1433739)) (node (lf 1107989974287311026) (lf 13422805064) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16510599366) (lf 134699301863432) (lf 16510599366) (lf 16510599366)) (node (lf 9445858999802391134396) (lf 693629112224530440) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5972893705) (lf 123154631475296) (lf 107764488208452) (lf 5972893705)) (node (lf 106115691421873) (lf 8265096208204882935862) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321435) (lf 137999044263958) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 6124985642184786214924) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 14630469672) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736542807803314182) (lf 954868682575216704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16711999689) (lf 1130500274633703462) (lf 16711999689) (lf 16711999689)) (node (lf 3227993) (lf 855765297221779476) (lf 3227993) (lf 3227993)))) (node (node (node (lf 40134926016521) (lf 327691) (lf 7453223280784909303834) (lf 40134926016521)) (node (lf 12819243183) (lf 1026915280154820652) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1035951068054077536) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 134703462678598) (lf 958549) (lf 958549))) (node (node (lf 5435957257) (lf 981886982677020730) (lf 855785095410728998) (lf 5435957257)) (node (lf 34638576050203) (lf 123159932829786) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1103472078054785036) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 7453232278088559411208) (lf 3187075) (lf 3187075))) (node (node (lf 837756402512576650) (lf 774702707247513624) (lf 909834882237677636) (lf 837756402512576650)) (node (lf 5570617411) (lf 100064014712886) (lf 5570617411) (lf 5570617411)) (node (lf 140752589668572) (lf 16845045782) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277107) (lf 891789696731103244) (lf 3277107) (lf 3277107))) (node (node (lf 56628003282983) (lf 102263037575208) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852101) (lf 918844283602698312) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261412394) (lf 1103512761730449446) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375461) (lf 828752501322055700) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 855765298966937620) (lf 1106053)) (node (lf 1333091880732491784) (lf 105564659515436) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410416455883) (lf 109959619362888) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324303) (lf 1130507971886301232) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 12483387450) (lf 7453340374375221149722) (lf 1269899)) (node (lf 3959873587) (lf 109963645616186) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 138003608412254) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 6051162634893771505672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 945853788618653843) (lf 981896878281670732) (lf 909823886718533674) (lf 945853788618653843)) (node (lf 69823350956091) (lf 16644030584) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956382669815962) (lf 1130525561656688652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 1071957875511640072) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 8265042148516679974936) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 8412670162993851039802) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789605) (lf 134700509888538) (lf 15369789605) (lf 15369789605)) (node (lf 3195205) (lf 828753600296828940) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3375485) (lf 792723697592205334) (lf 872488965)) (node (lf 59926403964965) (lf 8043618180232095678508) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9150593979034708475980) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007735) (lf 138002266783818) (lf 1007735) (lf 1007735))) (node (node (lf 385041) (lf 15301640203) (lf 90165859401764) (lf 385041)) (node (lf 11437260579116744491030) (lf 126456722931776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510330671253) (lf 1103478674856214536) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 666607517010395144) (lf 2056413) (lf 2056413))) (node (node (lf 10256632915856673923078) (lf 1026940568519524363) (lf 7305793455477668479024) (lf 10256632915856673923078)) (node (lf 105015911309487) (lf 8265042165009354391606) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 1130507970007253012) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 909801897425715208) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 954857684640038952) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 9150485886046581620800) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1103492970386636836) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 7453367388276404027404) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 100064618266635) (lf 104459510726678) (lf 13221666949)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1117009264277127252) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1103490773510832196) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 864791188308672523) (lf 891802892078989348) (lf 1695879)) (node (lf 106115288719513) (lf 125358016593996) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 1103503963624030216) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 8191047997842755108872) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12349284500) (lf 126453166194790) (lf 111063023091786) (lf 12349284500)) (node (lf 106115557171377) (lf 8412697182392592056374) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 16844668950) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565667) (lf 868392) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893181639) (lf 981890280339488832) (lf 13893181639) (lf 13893181639)) (node (lf 2040009) (lf 1130507971215212582) (lf 2040009) (lf 2040009)) (node (lf 3440987) (lf 6125012668180596998164) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605864921497911300) (lf 112159514787880) (lf 7453232287984164061210) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 1035922480751755308) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1035953267077333092) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 138002265931850) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1026922978950807610) (lf 101166210482214) (lf 9731940489)) (node (lf 11585104751532957843482) (lf 136354072559706) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 137998104870924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 792708304429465608) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539877081226) (lf 109961363914776) (lf 8781560015069509140550) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 8265006138411358617658) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1103472078994309146) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 693631311247785996) (lf 3522871) (lf 3522871))) (node (node (lf 88859811084653856798556166) (lf 1117002666804314152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 954873079279550536) (lf 13490512069) (lf 13490512069)) (node (lf 7315742821) (lf 16443179050) (lf 7315742821) (lf 7315742821)) (node (lf 3506533) (lf 738671708118220820) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 7305658332095684329492) (lf 90117)) (node (lf 819750800901554310) (lf 116556688949288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 134703462531114) (lf 7315497005) (lf 7315497005))) (node (node (lf 684626317392527492) (lf 11543085067) (lf 909811792090578970) (lf 684626317392527492)) (node (lf 11215841098488869093392) (lf 109963377180726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750363153) (lf 137998105485324) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 16845045840) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 1116994971498381370) (lf 882796791798988838) (lf 1543675923)) (node (lf 1126004373065261234) (lf 136354475212896) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610379350171) (lf 1130507969470382092) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 999873890375516168) (lf 3383707) (lf 3383707))) (node (node (lf 761877) (lf 125354526933016) (lf 111056580640842) (lf 761877)) (node (lf 14161600707) (lf 7527172404258653405242) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1130500273828397082) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 7305604284502109274124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204359) (lf 3473779) (lf 8191264177221939052564) (lf 1204359)) (node (lf 58827831894059) (lf 123156845821996) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 8486457149184428113996) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503584176538181550126) (lf 1130514568956166192) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000834017446539126980612) (lf 13691314252) (lf 909811792493494298) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 125356808634426) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1130484879457419272) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 7453115184498247565320) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235091) (lf 1117004865827602439) (lf 909834881834975274) (lf 117108257235091)) (node (lf 69823216705583) (lf 8486340043499488362550) (lf 69823216705583) (lf 69823216705583)) (node (lf 761947) (lf 1103466581033435156) (lf 761947) (lf 761947)) (node (lf 3162391) (lf 855758701897170952) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 8265096191712208519192) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 981886981804605498) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 909804095509184524) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 909818389160312854) (lf 4630618117)) (node (lf 103915728511141) (lf 864785693569187884) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849541) (lf 1117004865827848268) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007699) (lf 138003608961118) (lf 1007699) (lf 1007699))) (node (node (lf 81605370723245044590002182) (lf 868359) (lf 792723700276658212) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 1130507969201946632) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105533) (lf 101164196741128) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 119856096591962) (lf 96762929479728) (lf 48929945346069)) (node (lf 864796144299262110) (lf 900819989488533558) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701903) (lf 1130514567077117972) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 1071931485487497224) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 94566456066088) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1103503965503078436) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375445) (lf 909804096448970764) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 864774695634010119) (lf 111056043720726) (lf 319495)) (node (lf 3154468903) (lf 8265123224305089069100) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1035947768177016922) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 134703328460868) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 1008906381418037302) (lf 101166210170918) (lf 1187857)) (node (lf 136352328261814) (lf 119860995244116) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 1103463281961631756) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105593) (lf 7305649318299359805448) (lf 2105593) (lf 2105593))) (node (node (lf 3959644179) (lf 774702701744554008) (lf 7453376422963449479230) (lf 3959644179)) (node (lf 1153027620231151792) (lf 9150593966940080570422) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338137) (lf 134703328296982) (lf 6510338137) (lf 6510338137)) (node (lf 3391789) (lf 666609716570521612) (lf 3391789) (lf 3391789))) (node (node (lf 125355399856260) (lf 981884780365135912) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 105561572851776) (lf 1646665) (lf 1646665)) (node (lf 59930564976683) (lf 1103492970520854566) (lf 59930564976683) (lf 59930564976683)) (node (lf 3244383) (lf 7305604288900155785236) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 792714901499232276) (lf 155659)) (node (lf 26940786663461) (lf 1117015860944044072) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 9150593976835685220424) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 16442327082) (lf 15906676941) (lf 15906676941))) (node (node (lf 900803498022609030) (lf 1026915279751708683) (lf 7453277323980437848090) (lf 900803498022609030)) (node (lf 12953460911) (lf 123157516910646) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502259728) (lf 16845283370) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 134705073340504) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 105561572507659) (lf 909818389563260966) (lf 3422773267)) (node (lf 1126004372998078618) (lf 136354743648356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 1130512367516958732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 792708307113869320) (lf 3260681) (lf 3260681))) (node (node (lf 253979) (lf 10201579544) (lf 253979) (lf 253979)) (node (lf 8338874188302428700867) (lf 8412616119798322495546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1130511268944838682) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 738667307521572876) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3424633) (lf 999880487445659668) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 136350985551916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51132727140427) (lf 8412697194487219961932) (lf 51132727140427) (lf 51132727140427)) (node (lf 2105583) (lf 1130525564072607792) (lf 2105583) (lf 2105583))) (node (node (lf 774698310208405636) (lf 14630871130) (lf 1071941381092212762) (lf 774698310208405636)) (node (lf 837769598262853778) (lf 12483280954) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 46734814781461) (lf 1130488177992351752) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 6051198663690790535176) (lf 2056411) (lf 2056411))) (node (node (lf 116558434312338) (lf 1026937269984591883) (lf 111056043720746) (lf 116558434312338)) (node (lf 96114251527134608856825886) (lf 7379562420672666271798) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241820749) (lf 1103473178103300116) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 882780299124572168) (lf 3293463) (lf 3293463))) (node (node (lf 794649) (lf 8412724187497681911832) (lf 794649) (lf 794649)) (node (lf 117111747289283) (lf 1035930177333149754) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 138001058660388) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 792710506137124876) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 891809487940616214) (lf 10000343173)) (node (lf 130303739076749) (lf 9150485875051465343020) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9150593983432754987092) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 1130512370872401982) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 16644104312) (lf 101166076330020) (lf 1433745)) (node (lf 135802505322663) (lf 126457259802696) (lf 135802505322663) (lf 135802505322663)) (node (lf 14899888326) (lf 1130512367248523272) (lf 14899888326) (lf 14899888326)) (node (lf 1941725) (lf 74772159578120) (lf 1941725) (lf 1941725))) (node (node (lf 1677893641) (lf 1117015861950873696) (lf 104465953390654) (lf 1677893641)) (node (lf 4362592305) (lf 8412634131997808754742) (lf 4362592305) (lf 4362592305)) (node (lf 105785658228184424664121374) (lf 1130525562193559572) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 666609712141336588) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 13422362664) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 8486457142587358347328) (lf 1630279) (lf 1630279)) (node (lf 15504023753) (lf 134701314818086) (lf 15504023753) (lf 15504023753)) (node (lf 3490133) (lf 747678904554274836) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 83572212875288) (lf 6493992588950267789338) (lf 1630343)) (node (lf 7449468967) (lf 1008900881645305900) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 9150612004428334268512) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 1130514570432561222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 864793387331960843) (lf 7305703377987562766374) (lf 5435957261)) (node (lf 1531963) (lf 14227947604) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 137998104707084) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 828753600028393480) (lf 2105537) (lf 2105537))) (node (node (lf 85232590957989897410068490) (lf 94568200896536) (lf 891820483728162884) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1026920779055136822) (lf 4765294659) (lf 4765294659)) (node (lf 140752589668572) (lf 16442327062) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211569) (lf 738667307118805004) (lf 3211569) (lf 3211569))) (node (node (lf 30239321546787) (lf 1008908577555300392) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852103) (lf 8265060189303468556360) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 134701315194918) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440993) (lf 6125057704176870785044) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 792714904183635988) (lf 548883)) (node (lf 1333091880732508196) (lf 136347898544168) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291233317385855918090) (lf 1026930674659786824) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 138003608223786) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 352267) (lf 12214255627) (lf 909828290133966874) (lf 352267)) (node (lf 12953460881) (lf 136351656640566) (lf 12953460881) (lf 12953460881)) (node (lf 5704933395) (lf 138001997799494) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 1130534363252768862) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 109960491941960) (lf 91265371340838) (lf 14161191059)) (node (lf 105565801365676) (lf 15436071014) (lf 105565801365676) (lf 105565801365676)) (node (lf 9224371956933029675162) (lf 137998105182220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 909828288926007304) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 864774698452910104) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 900822188511789114) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 909811795379175450) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 7453223273088327909388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3539321) (lf 909811792090447894) (lf 1597603)) (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458688525) (lf 8412724216084984234060) (lf 51132458688525) (lf 51132458688525)) (node (lf 140753462198448) (lf 134703463465030) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 918828891447050372) (lf 15033524320) (lf 747687704002871332) (lf 918828891447050372)) (node (lf 34638307581975) (lf 119859653066816) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 1130494775062216712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711434936395595868) (lf 7010429355525432049672) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 84022336846697872777953286) (lf 116556688949259) (lf 909828291610361904) (lf 84022336846697872777953286)) (node (lf 106115691405471) (lf 7527172402059630149686) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 1103478675661520916) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 891787498916200456) (lf 3391773) (lf 3391773))) (node (node (lf 6510092313) (lf 837764092583575592) (lf 6510092313) (lf 6510092313)) (node (lf 125908377215173) (lf 8043681241621995257920) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 1130511269615927332) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 909828289194442764) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 111063023042582) (lf 11074117765)) (node (lf 1062952877965025420) (lf 8265060173910305767468) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062970472097464460) (lf 1035944470984310868) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007251) (lf 138001460691006) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 1032203) (lf 882795692287361060) (lf 1695883)) (node (lf 1107986675685277862) (lf 116561923440716) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135254830104774) (lf 137997836746760) (lf 135254830104774) (lf 135254830104774)) (node (lf 69826975227999) (lf 7305604282303086018568) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101715094446217) (lf 125351439925259) (lf 909835988728627270) (lf 101715094446217)) (node (lf 106115691389105) (lf 8412670160794827784246) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195679) (lf 134701180551190) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 666609713483513868) (lf 3457321) (lf 3457321))) (node (node (lf 55528357404677) (lf 15033172008) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106405347334) (lf 8265123235300205346880) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040037) (lf 134702523793446) (lf 2040037) (lf 2040037)) (node (lf 3277145) (lf 909808493555531796) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40134926082057) (lf 1138728) (lf 747682203357724698) (lf 40134926082057)) (node (lf 16040468655) (lf 9150611975841031946284) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1117015860944126048) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 1130525565549002822) (lf 2040053) (lf 2040053))) (node (node (lf 401425) (lf 1008908577555300359) (lf 882806693175001126) (lf 401425)) (node (lf 32439015923739) (lf 125358956118106) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 747674511809495052) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 747672310303211528) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 100065759117336) (lf 909834882774548548) (lf 981871590588432522)) (node (lf 6644359235) (lf 1116992771602710582) (lf 6644359235) (lf 6644359235)) (node (lf 17181712606) (lf 138003608223766) (lf 17181712606) (lf 17181712606)) (node (lf 3359031) (lf 909804095509020684) (lf 3359031) (lf 3359031))) (node (node (lf 56628540153895) (lf 1116998268757737512) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 8043735289215570313288) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 1130534359494672422) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391845) (lf 7231862348601457147924) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 882786896731209748) (lf 1138821)) (node (lf 58827026571307) (lf 109962706092076) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221763) (lf 1117002667207360584) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 1103489672657010736) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1663115) (lf 12886007872) (lf 7305793443383040573466) (lf 1663115)) (node (lf 3691405331) (lf 112162668904506) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 138004682154094) (lf 14295916691) (lf 14295916691)) (node (lf 206716307144792) (lf 630578717441228808) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1220629) (lf 1008918476045942860) (lf 96762929217578) (lf 1220629)) (node (lf 35738356211759) (lf 7084387493895012302902) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810525) (lf 1103512759985618956) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 7231979435594699227144) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 900803495471939608) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692805) (lf 8265123232001670463546) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676933) (lf 137999044771866) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 7305658327697637818380) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 101166075904022) (lf 1409359877)) (node (lf 59926403964941) (lf 8264979109117012951084) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 1008918475173527628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974947) (lf 16443179088) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 15301959780) (lf 1071946878649974820) (lf 647185)) (node (lf 11437512784544503578662) (lf 12885770304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653364932) (lf 1130500272620437512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056381) (lf 666607517547266056) (lf 2056381) (lf 2056381))) (node (node (lf 10256632915856606773254) (lf 119853881704459) (lf 7453367408067613327408) (lf 10256632915856606773254)) (node (lf 105015911309471) (lf 8412616117599299239990) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 1103489670777962516) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 8191264170624869285896) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 981879282806915112) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 900825487046672448) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 1130514568150859812) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 7453376395475658784780) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 891820483057057814) (lf 13221798021)) (node (lf 3288719403) (lf 918828890439909420) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1008926170412744794) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1130512371275055172) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 900819990360948790) (lf 909817290051633188) (lf 1433759)) (node (lf 136902151184567) (lf 126457528238156) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 1130525561388253192) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 738665108498317320) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101165338624136) (lf 1117019160754192486) (lf 111063023157322) (lf 101165338624136)) (node (lf 141300197695665) (lf 8486484158687564480566) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070879) (lf 134701985955862) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565637) (lf 16643981352) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503794375) (lf 8412724209487914467392) (lf 15503794375) (lf 15503794375)) (node (lf 136354878750920) (lf 1103489671985922086) (lf 136354878750920) (lf 136354878750920)) (node (lf 3473755) (lf 693635709294297108) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605869319544422404) (lf 119856096297000) (lf 792718200034115610) (lf 79791760605869319544422404)) (node (lf 1450033) (lf 1116987273641803820) (lf 1450033) (lf 1450033)) (node (lf 1071978770998051014) (lf 1117018059967381604) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523817079) (lf 138002265997386) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1035930178205564986) (lf 101166210547750) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 14630764634) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 792710508083281932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 101164196904968) (lf 3318163) (lf 3318163))) (node (node (lf 221205) (lf 112160387203096) (lf 108857557385286) (lf 221205)) (node (lf 13624713411) (lf 8486367067296275890234) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130493676758532122) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 6493947545257412608012) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120682653817520134) (lf 109959619084328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 9150539933640156676168) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 16845832234) (lf 7315742797) (lf 7315742797)) (node (lf 3539301) (lf 738671708655091732) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 7453232284685629177876) (lf 155653)) (node (lf 1035923583015338118) (lf 119853881704488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 981894678385999944) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941733) (lf 138001997414442) (lf 1941733) (lf 1941733))) (node (node (lf 7379382255801213173892) (lf 11543863340) (lf 84667764391962) (lf 7379382255801213173892)) (node (lf 11215908654132681342992) (lf 112162400469046) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 16845283350) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 138003608223824) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 900825483422728199) (lf 882796792335859750) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 15033417824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 1103489670241091596) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178761) (lf 1071931485487185928) (lf 3178761) (lf 3178761))) (node (node (lf 761869) (lf 126454038577176) (lf 130849266401360) (lf 761869)) (node (lf 15235342531) (lf 7822320309438543102010) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 138001058578458) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 7453178237092054122508) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3252619) (lf 8781559987581718446100) (lf 1335431)) (node (lf 58827831861283) (lf 125355869110316) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 954875278302806092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 134701986218032) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 14228185172) (lf 909811793030365210) (lf 112709673787525)) (node (lf 12282388627) (lf 126456320278586) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 134699301388296) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 630578719991365640) (lf 1007723) (lf 1007723))) (node (node (lf 117108257235077) (lf 1117004867103031372) (lf 909835981346619434) (lf 117108257235077)) (node (lf 69823216672815) (lf 837769593363054646) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 1130488178797658132) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 8191210127429340741640) (lf 3211543) (lf 3211543))) (node (node (lf 122058542669978) (lf 954846691000483864) (lf 122058542669978) (lf 122058542669978)) (node (lf 112713432342723) (lf 1008908579568877626) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427854647335) (lf 137999715483684) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 76971719868428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 96760244813846) (lf 4630683653)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 112158642618444) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 134706147819630) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 1106026) (lf 855785095276511268) (lf 1187979)) (node (lf 105015777091751) (lf 119860189937736) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005383) (lf 1103489669972656136) (lf 14967005383) (lf 14967005383)) (node (lf 2007277) (lf 855758700152012808) (lf 2007277) (lf 2007277))) (node (node (lf 1677910025) (lf 1026943867054456843) (lf 882809992917844030) (lf 1677910025)) (node (lf 864796144030826654) (lf 7822338321638029361206) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451407) (lf 134700107169812) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 999873890375893000) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 12214255656) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 8043735284817523802176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 1130525563267301412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 8781559983183671934988) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 954846692946640920) (lf 111056580591638) (lf 581639)) (node (lf 4228243499) (lf 981879283881033772) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 119855224012890) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1130525565414785092) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 1035927978913873974) (lf 909818389160345638) (lf 1140957193)) (node (lf 136351858475160) (lf 123159530176596) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769369) (lf 666609718919331852) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018081) (lf 7453223270889304653832) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107127827) (lf 10200875032) (lf 891817185193279550) (lf 6107127827)) (node (lf 1153027620231119024) (lf 1008906380545622070) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338129) (lf 134703462531094) (lf 6510338129) (lf 6510338129)) (node (lf 3457325) (lf 8191020978444014092300) (lf 3457325) (lf 3457325))) (node (node (lf 1026915284114751620) (lf 900822184887795752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 1116998269160849472) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801099) (lf 1130514568285077542) (lf 61030076801099) (lf 61030076801099)) (node (lf 3277151) (lf 7453178241490100633620) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 909808493555695636) (lf 286731)) (node (lf 22542605918217) (lf 1117019159478976552) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607107) (lf 1008916276150272072) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 16844980266) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 94565113888779) (lf 792718202718519322) (lf 1138699)) (node (lf 106114751766673) (lf 125356540198966) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632368042000) (lf 138000521404464) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023655) (lf 138003608223832) (lf 2023655) (lf 2023655))) (node (node (lf 5570256915) (lf 918844280247222279) (lf 909818390100131878) (lf 5570256915)) (node (lf 12953559227) (lf 15301853284) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 1103492968776024076) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 855785093397463048) (lf 3293449) (lf 3293449))) (node (node (lf 253975) (lf 7379535382582227583000) (lf 253975) (lf 253975)) (node (lf 1613893) (lf 8486403096093294919738) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426180) (lf 1103490770692259866) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309887) (lf 828752500785184780) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3449251) (lf 84665214124054) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 11543756844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162635) (lf 981896876067078220) (lf 59928820162635) (lf 59928820162635)) (node (lf 1958065) (lf 1130534360165761072) (lf 1958065) (lf 1958065))) (node (node (lf 918813498284261508) (lf 15033171975) (lf 828753601907441700) (lf 918813498284261508)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 51133264076821) (lf 1103472077786349576) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056379) (lf 6124985639985762959368) (lf 2056379) (lf 2056379))) (node (node (lf 954846693886673028) (lf 116555346771979) (lf 111056580591658) (lf 954846693886673028)) (node (lf 96114251522628260181950494) (lf 8043645207327418089526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761941) (lf 1130494775867523092) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 882780299661443080) (lf 3326231) (lf 3326231))) (node (node (lf 532497) (lf 9150593950447406153752) (lf 532497) (lf 532497)) (node (lf 125907840311491) (lf 102263037968442) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 1103486373316771876) (lf 16040911075) (lf 16040911075)) (node (lf 3293515) (lf 855785093665898508) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 909823886718533654) (lf 11074084997)) (node (lf 846773498580074636) (lf 900814491930394668) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062970472097464516) (lf 1008922873220038740) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023669) (lf 1130514569895690302) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 16643981323) (lf 1071957877390688292) (lf 1695889)) (node (lf 855785096552530086) (lf 13422641224) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16510599378) (lf 1103492968507588616) (lf 16510599378) (lf 16510599378)) (node (lf 1941693) (lf 74772696449032) (lf 1941693) (lf 1941693))) (node (node (lf 5972893717) (lf 1117015862219309152) (lf 891820490707484740) (lf 5972893717)) (node (lf 175926223028272) (lf 9150503894947532996662) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357932668928030) (lf 1103512760522489876) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309863) (lf 5682263784414951669772) (lf 3309863) (lf 3309863))) (node (node (lf 1017911383462019235) (lf 13690830888) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027628456416746422278) (lf 954868681233039424) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 137999849701414) (lf 2040039) (lf 2040039)) (node (lf 3539285) (lf 81366679207956) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 94560953106439) (lf 828752501724708890) (lf 1122313)) (node (lf 7449600047) (lf 9150593961442522431532) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 1026943868799320160) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 134703462613062) (lf 991349) (lf 991349))) (node (node (lf 139273) (lf 918836587893719098) (lf 7453277330577507614758) (lf 139273)) (node (lf 34638576115755) (lf 136353669906516) (lf 34638576115755) (lf 34638576115755)) (node (lf 52233044189211) (lf 1103466580496564236) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248821441) (lf 7231871349203642138632) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073901723) (lf 6862963498122637312024) (lf 891820484265033796) (lf 120409073901723)) (node (lf 5033730115) (lf 1035927976967716918) (lf 5033730115) (lf 5033730115)) (node (lf 15101313244) (lf 16844980246) (lf 15101313244) (lf 15101313244)) (node (lf 3244337) (lf 76968632696844) (lf 3244337) (lf 3244337))) (node (node (lf 56627600613411) (lf 102261695397928) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535120453641) (lf 918844282260521032) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609034) (lf 137999850078246) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490145) (lf 738671705568083988) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 909828289731313684) (lf 548899)) (node (lf 1333088032240467976) (lf 100067101294636) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291233317385788735498) (lf 1035937873914544200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 134706147213354) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 614411) (lf 12214951990) (lf 101165405175834) (lf 614411)) (node (lf 864788446912544912) (lf 12214845494) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 138002266234954) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 5460866824533992112136) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 954875280517398604) (lf 101166881308714) (lf 12013756563)) (node (lf 1564735) (lf 16643981418) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 134699570364428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 101164197216264) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 9150449835259330035736) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 918836587021303866) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382180388) (lf 1130514567479771162) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3547567) (lf 738667310608580620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 84668301131798) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 819749697295401004) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 8486511192379956658252) (lf 59928551710733) (lf 59928551710733)) (node (lf 958563) (lf 138001998348358) (lf 958563) (lf 958563))) (node (node (lf 139275) (lf 15301640199) (lf 101166075953188) (lf 139275)) (node (lf 65425170161703) (lf 123158187999296) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726246480931749908) (lf 134699301552136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105595) (lf 7305577260705321746440) (lf 2105595) (lf 2105595))) (node (node (lf 10256524826167014998022) (lf 116557561708628) (lf 1071957878195994672) (lf 10256524826167014998022)) (node (lf 106115691372719) (lf 7822320307239519846454) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853197) (lf 134702523645972) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 8781541966586139164680) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207314849808) (lf 900814488306286632) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 1103490771363348516) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 101164465651724) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 83571943604235) (lf 12348751894) (lf 13221601413)) (node (lf 1062952877763625100) (lf 8412634126500250615852) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 1117009263874359380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 1130525565012131902) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 837769590141796359) (lf 882795692824231972) (lf 1302663)) (node (lf 1107989974287311014) (lf 119860458373196) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332287332425) (lf 134699301928968) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975227967) (lf 7453178234893030866952) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101165338624136) (lf 125353654567012) (lf 108863999836230) (lf 101165338624136)) (node (lf 141300197744825) (lf 8486457137089800208438) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321423) (lf 137999715434518) (lf 15101321423) (lf 15101321423)) (node (lf 3522857) (lf 6493920523659648335884) (lf 3522857) (lf 3522857))) (node (node (lf 10773096719422698307588) (lf 15301640232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027736546106338197510) (lf 981890278997311552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876169) (lf 138001058676774) (lf 1876169) (lf 1876169)) (node (lf 3359067) (lf 81369766215700) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266664) (lf 828753601236353050) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 1026915281496997932) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 123153758896224) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 1130534361642156102) (lf 2007269) (lf 2007269))) (node (node (lf 663569) (lf 1008908580441292858) (lf 891813892429758502) (lf 663569)) (node (lf 11585104751532957909034) (lf 126458467762266) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 1103473177566429196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 747672310840082440) (lf 3227907) (lf 3227907))) (node (node (lf 981886983952621706) (lf 102264782405656) (lf 107758045757508) (lf 981886983952621706)) (node (lf 5570650179) (lf 7379562422871689527354) (lf 5570650179) (lf 5570650179)) (node (lf 17181712604) (lf 134706147213334) (lf 17181712604) (lf 17181712604)) (node (lf 3408183) (lf 6051225687487578062860) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 1008916274136809512) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 8265096218100487585864) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176132714901618730) (lf 134701985955882) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424613) (lf 7305649324896429572116) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 891794095449096212) (lf 1204357)) (node (lf 32438613270563) (lf 112161729380396) (lf 32438613270563) (lf 32438613270563)) (node (lf 8043708269824413548682) (lf 8043735291414593568844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291503) (lf 1103490772168654896) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 12885426187) (lf 7453367395972985421850) (lf 1155085)) (node (lf 3959840803) (lf 116560715481146) (lf 3959840803) (lf 3959840803)) (node (lf 1794259) (lf 1103458883646619656) (lf 1794259) (lf 1794259)) (node (lf 16712130745) (lf 6493884492663606050824) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704425491) (lf 1026932871938015243) (lf 111063023042602) (lf 5704425491)) (node (lf 69823350956087) (lf 7379535399074901999670) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321755) (lf 1130534357749841932) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 7305766411889671651336) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 9150485864056349065240) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8412697184591615311930) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 1130525562596212762) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 7453232280287582666764) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 909817289648668694) (lf 2483101701)) (node (lf 26941055082509) (lf 837764095804915756) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 1026932872340865100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974931) (lf 16845832272) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 15435874311) (lf 828759099465662500) (lf 385055)) (node (lf 11437512784544503578646) (lf 136352327729216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098999269653364884) (lf 134702523547656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105589) (lf 738665108095549448) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 119856096428122) (lf 891809488611885104) (lf 1253401)) (node (lf 7084410014100092207262) (lf 8486403093894271664182) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008927827197329612) (lf 1130511268542185492) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3277089) (lf 8781559980984648679432) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 1026915279751708712) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 7822338327135587500096) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 134701180911652) (lf 15503777959) (lf 15503777959)) (node (lf 3260753) (lf 891789697402585100) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1105927) (lf 10201653272) (lf 107758045659158) (lf 1105927)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1103492972534120516) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 918834388870463542) (lf 909817290588504100) (lf 1695903)) (node (lf 136901614297241) (lf 13691076684) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 1103512759717183496) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544902529086) (lf 6493992579054663139336) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12349284488) (lf 136348770959466) (lf 12348751952) (lf 12349284488)) (node (lf 869299194305118384) (lf 981884781439172662) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008928926708908190) (lf 138000520839190) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 7305577262904345001996) (lf 3260715) (lf 3260715))) (node (node (lf 94569074278532) (lf 1032232) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 9150593972437638709312) (lf 15503777987) (lf 15503777987)) (node (lf 61030211084363) (lf 1130511269750145062) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490139) (lf 828747003763834900) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605869320014209030) (lf 123154362794024) (lf 101165404864538) (lf 79791760605869320014209030)) (node (lf 35737416622121) (lf 94566456573996) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 125352782151780) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147495) (lf 1130525565817438282) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 102261695397895) (lf 999900283486847014) (lf 11879456905)) (node (lf 105016045559963) (lf 125359358771296) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 1130500272888872972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 882780298319052808) (lf 3350935) (lf 3350935))) (node (node (lf 221197) (lf 116558433779736) (lf 999907975236288582) (lf 221197)) (node (lf 14161584323) (lf 864793390150582330) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 828747003226963980) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120685952419553286) (lf 1026932871938015272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 954873080621727816) (lf 13490512009) (lf 13490512009)) (node (lf 7315742765) (lf 138001460477994) (lf 7315742765) (lf 7315742765)) (node (lf 3359079) (lf 6494001592850987663380) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 747678907372978196) (lf 286725)) (node (lf 1035927981061849222) (lf 119855223881768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 8412724213885960978504) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941709) (lf 134703730999338) (lf 1941709) (lf 1941709))) (node (node (lf 900799099506311300) (lf 837764098019508268) (lf 84668301262874) (lf 900799099506311300)) (node (lf 11215908654132681310224) (lf 116560447045686) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12396576851988690042896) (lf 137999045009434) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 134706147213392) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 981890277923356683) (lf 891803991053746214) (lf 1812127763)) (node (lf 1126004373065261210) (lf 126459138850916) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733373595) (lf 1130511268005314572) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 828759097586614280) (lf 3211529) (lf 3211529))) (node (node (lf 1279072873453092876) (lf 10201415704) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161633475) (lf 8043681238323460374586) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1130507970409906202) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 693631313797922828) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597575) (lf 3375481) (lf 81369766690836) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 126455380754476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 138000521101360) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 14228217940) (lf 8191264180520473935898) (lf 112711552868493)) (node (lf 12550824099) (lf 12483117114) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 137997836271624) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 666607513118081032) (lf 1007707) (lf 1007707))) (node (node (lf 83572884127876) (lf 981901276328181844) (lf 108857020432426) (lf 83572884127876)) (node (lf 69823216672799) (lf 9150422830154240180278) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 1103472078591655956) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 7305793433487435923464) (lf 3227927) (lf 3227927))) (node (node (lf 532511) (lf 9150539907251877609496) (lf 532511) (lf 532511)) (node (lf 117111478853827) (lf 9150611983537613340730) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219142) (lf 1103478676735262756) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 7305703363693911605260) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 111055640805398) (lf 4630814725)) (node (lf 103915728511117) (lf 8265042159511796252716) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 1117004866230616140) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 138004682702958) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 868363) (lf 909828290805055524) (lf 1187975)) (node (lf 135802505339063) (lf 123158724870216) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716423) (lf 1130511267736879112) (lf 16577716423) (lf 16577716423)) (node (lf 2007261) (lf 891787497707847688) (lf 2007261) (lf 2007261))) (node (node (lf 5972893719) (lf 123152416636939) (lf 909831590682116158) (lf 5972893719)) (node (lf 860289795624386718) (lf 8043699250522946633782) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364451359) (lf 137998642053140) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 1071931485487562760) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 12482723880) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8265096213702441074752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1103512761596231716) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 693635708220522516) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 1008889888475185176) (lf 5906235414) (lf 1122439)) (node (lf 7449468971) (lf 981879285223211052) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1117012562812010586) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1103512763743715396) (lf 1859763) (lf 1859763))) (node (node (lf 139277) (lf 100064887128118) (lf 1071947978161602598) (lf 139277)) (node (lf 1116998273120780440) (lf 125358553464916) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526426767385) (lf 1130484879725854732) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018049) (lf 738665111048454152) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107389979) (lf 819738698689347608) (lf 909831583702794302) (lf 6107389979)) (node (lf 1153027620096901296) (lf 1026920777712959542) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510288977) (lf 138001997414422) (lf 6510288977) (lf 6510288977)) (node (lf 3522861) (lf 8781316788803793485836) (lf 3522861) (lf 3522861))) (node (node (lf 125355869642884) (lf 954865381221548072) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964805) (lf 7822338331533634011208) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801067) (lf 134701315129382) (lf 61030076801067) (lf 61030076801067)) (node (lf 3318163) (lf 693635711844433940) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 81369766379540) (lf 548875)) (node (lf 26940786663433) (lf 136347495776296) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 1026930673317609544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 16442392618) (lf 15906480301) (lf 15906480301))) (node (node (lf 106507) (lf 1116987274916986924) (lf 855785094605422618) (lf 106507)) (node (lf 12953460909) (lf 126456051843126) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 138001460928574) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 134706147213400) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 109960223342664) (lf 8191264187117543702566) (lf 10403094675)) (node (lf 12685107373) (lf 15435907174) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1130514566540247052) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 882806691161735176) (lf 3326217) (lf 3326217))) (node (node (lf 516127) (lf 837753100688637976) (lf 516127) (lf 516127)) (node (lf 46734143692867) (lf 900822187169611834) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134604257418382426148) (lf 1130512368456482842) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 7231862344203410636812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3473785) (lf 101165404733462) (lf 1335443)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 9150566957436944203852) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941681) (lf 134702926594110) (lf 1941681) (lf 1941681))) (node (node (lf 7527046280383705464964) (lf 15033491552) (lf 7305658340891777351716) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 112163071557696) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972254741) (lf 1130493675550572552) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007725) (lf 6493920521460625080328) (lf 1007725) (lf 1007725))) (node (node (lf 116558232961156) (lf 116557561544788) (lf 999910174259494954) (lf 116558232961156)) (node (lf 106115691405495) (lf 864791191127326774) (lf 106115691405495) (lf 106115691405495)) (node (lf 761933) (lf 134700106858516) (lf 761933) (lf 761933)) (node (lf 3195163) (lf 7453376393276635529224) (lf 3195163) (lf 3195163))) (node (node (lf 794641) (lf 83571340296216) (lf 794641) (lf 794641)) (node (lf 125908377182403) (lf 1116994970625966138) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007367) (lf 1130507971080994852) (lf 15504007367) (lf 15504007367)) (node (lf 3342667) (lf 882806691430170636) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 96762392346646) (lf 13221568645)) (node (lf 1062952877965025444) (lf 7822338316140471222316) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 990904631520952460) (lf 9150611997831264501844) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056437) (lf 138001460625470) (lf 2056437) (lf 2056437))) (node (node (lf 1302667) (lf 16644137080) (lf 7453340379872779288612) (lf 1302667)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16510501062) (lf 1130514566271811592) (lf 16510501062) (lf 16510501062)) (node (lf 1810621) (lf 999873890375352328) (lf 1810621) (lf 1810621))) (node (node (lf 48929945329673) (lf 123153758814219) (lf 909834889216999492) (lf 48929945329673)) (node (lf 106115691421881) (lf 8043735279319965663286) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913288357382577569822) (lf 1130534358286712852) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 6051198665889813790732) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 14227767336) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 9150539929242110165056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 1103478676869480486) (lf 1892553) (lf 1892553)) (node (lf 3178841) (lf 101165002047508) (lf 3178841) (lf 3178841)))) (node (node (node (lf 22541666230281) (lf 94560953106443) (lf 7305649328194964455450) (lf 22541666230281)) (node (lf 11879702695) (lf 1008900882987483180) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 9150621011627589025888) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 138001997496390) (lf 958565) (lf 958565))) (node (node (lf 3288473609) (lf 981886979388424203) (lf 792724799788285990) (lf 3288473609)) (node (lf 34638576115739) (lf 14228111444) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398212635) (lf 1130488178260787212) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 8043555118842196099096) (lf 8191246189211708604484) (lf 120409073868947)) (node (lf 5033746499) (lf 1035927978309894198) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668572) (lf 16442392598) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309873) (lf 792710503452557324) (lf 3309873) (lf 3309873))) (node (node (lf 30239724216359) (lf 1116994970222805032) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 9150503904843137646664) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609002) (lf 1130525563401519142) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 7453340371076686266388) (lf 77978150488493595035746308)) (node (lf 1333091880732508168) (lf 102266124582956) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 113813212455107) (lf 1117002666804592712) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076833839) (lf 138004682096682) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155211) (lf 12482723851) (lf 101165405241370) (lf 1155211)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 16845283408) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 5682227753418909384712) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 981896874993221643) (lf 891809487940616234) (lf 14161240211)) (node (lf 35738356244535) (lf 1032298) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224362949183415074970) (lf 1103503963892465676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 101164197281800) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 7822320290746845429784) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 8265096210403906191418) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 137999044706330) (lf 15369789637) (lf 15369789637)) (node (lf 3178821) (lf 747674506776330252) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3219847) (lf 90162772344854) (lf 1089541)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1008918473831350348) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 134703731900490) (lf 958547) (lf 958547))) (node (node (lf 253969) (lf 15301927012) (lf 909817289648717860) (lf 253969)) (node (lf 65425170161687) (lf 125357211287616) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400518164) (lf 137997836435464) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056429) (lf 7453151213295266594824) (lf 2056429) (lf 2056429))) (node (node (lf 10256632912558071889926) (lf 1008926172627337306) (lf 7453340386469849055280) (lf 10256632912558071889926)) (node (lf 106115691372703) (lf 8043681236124437119030) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 1103486372243030036) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 909801896888844296) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 918828887084204072) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 8412616123096857378880) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1130512369127571492) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 7453340366678639755276) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 100064886702087) (lf 909831583300042774) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 918828889097732140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 116556689129556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056439) (lf 1130534361105285182) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 837769595577647158) (lf 891802891542118436) (lf 1433735)) (node (lf 1107989974220161190) (lf 123158993305676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 137997836812296) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975096895) (lf 693629115311538184) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10268868744) (lf 125352782102539) (lf 108863999901766) (lf 10268868744)) (node (lf 141300197744817) (lf 9150539923744552026166) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321375) (lf 137999849668630) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 828743704692031500) (lf 3162411) (lf 3162411))) (node (node (lf 10773348923200854310916) (lf 15435874344) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512067) (lf 9150566950839874437184) (lf 13490512067) (lf 13490512067)) (node (lf 16711983305) (lf 1103486373450989606) (lf 16711983305) (lf 16711983305)) (node (lf 3391835) (lf 6051225691885624573972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760533807327459983364) (lf 102263909990440) (lf 7305658335394219212826) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 9150620983040286703660) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1117015861346893920) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 134703731048522) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 1026922976333217803) (lf 909828290939273254) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 14630600794) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 50033349713947) (lf 1130494775330652172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 8191102041038283653128) (lf 3252619) (lf 3252619))) (node (node (lf 981886983751221386) (lf 105563317338136) (lf 999906875724660804) (lf 981886983751221386)) (node (lf 6644392003) (lf 8043645209526441345082) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 138004682096662) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 6125012663782550487052) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 109958276907048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 8412670170690432434248) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 138000520839210) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 7453223277486374420500) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 891794095985967124) (lf 1335429)) (node (lf 58826892337187) (lf 116559775957036) (lf 58826892337187) (lf 58826892337187)) (node (lf 927853687049044106) (lf 8265096220299510841420) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 1130512369932877872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 24740152582149) (lf 12886040640) (lf 7453376403172240179226) (lf 24740152582149)) (node (lf 11289668611578869858322) (lf 119859250413626) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728707) (lf 1130480481410842632) (lf 1728707) (lf 1728707)) (node (lf 1153058410315284664) (lf 7231754255613330292744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704458261) (lf 112157300195339) (lf 12348751914) (lf 5704458261)) (node (lf 34638576148511) (lf 7527109351664846848054) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241869909) (lf 134700106694676) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 7453340364479616499720) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 900803496814116888) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 8486484160886587736122) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1130534358689366042) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 747674509863337996) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 101166210138134) (lf 4630585349)) (node (lf 11068532859376786292748) (lf 837764097147093036) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939107644646129676) (lf 9150611993433217990732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974899) (lf 16443179096) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 15436144742) (lf 7305703376888051138596) (lf 647199)) (node (lf 11437512780695877238806) (lf 12885934144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098995421161226388) (lf 138001058430984) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105581) (lf 747672307484508168) (lf 2105581) (lf 2105581))) (node (node (lf 1677910037) (lf 1117012563684425818) (lf 909823887121399856) (lf 1677910037)) (node (lf 864796144299327662) (lf 900819988146356278) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 74772696924168) (lf 3326241) (lf 3326241))) (node (node (lf 3422904355) (lf 94565113888808) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172896167502018) (lf 8265060184905422045248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 137999715794980) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293521) (lf 891789697939456012) (lf 3293521) (lf 3293521)))) (node (node (node (lf 73735) (lf 10201686040) (lf 909835981346619414) (lf 73735)) (node (lf 4228259887) (lf 954857686116761644) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1008926171754922074) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 134703328395332) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 954863185889493046) (lf 8781559996377811468324) (lf 1695919)) (node (lf 136902151184537) (lf 136353133035596) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426865689) (lf 1130534357481406472) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902398014) (lf 828752500516749320) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165338624136) (lf 9329164394) (lf 7305793463174249873470) (lf 101165338624136)) (node (lf 9445602264933595545776) (lf 981884782781349942) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 16845832214) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867))) (node (node (lf 125355869642914) (lf 837769590141796392) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 9150611986836148224064) (lf 15503843527) (lf 15503843527)) (node (lf 61030211084331) (lf 1103490771497566246) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539291) (lf 7010456383720266088468) (lf 3539291) (lf 3539291)))) (node (node (node (lf 110511187370117) (lf 9329000488) (lf 855768595756826650) (lf 110511187370117)) (node (lf 35737416605737) (lf 1116987274044571692) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 1117018060370149476) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 1130534361910591562) (lf 8121147447) (lf 8121147447))) (node (node (lf 96766755176584) (lf 102261695397899) (lf 1071957877524906022) (lf 96766755176584)) (node (lf 103916399648923) (lf 126458870415456) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584816600607743361050) (lf 134702523580428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 909801896485928968) (lf 3449251) (lf 3449251))) (node (node (lf 761883) (lf 119856968712216) (lf 1071965570347958342) (lf 761883)) (node (lf 15235326147) (lf 9150449853951027707962) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 84670247419930) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7010456379322219577356) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120685952352403462) (lf 1117004865827602472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 8412697192288196706376) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 134703328297002) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 828753600833699860) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p40997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93a90ac25d00c61ab4061922d0e360d2437b833f0e920ab40fb4341a4ce489c0ba822f0d5a09140298e171c5a024c12d921501aa06240d1819f1d2635dc6cf921f00c203cc061871b0dee1d241a08df3246e48b49178349055a0cfa91bc20f19be020c09e9252a42b499c0ba82451c5a385c12d8093045e1ab491a8d9f24e6485413a8343069235dc0308193246d48569338175048a38b490a8cdf1c2e37cc031927304b6024c11786ad2462492c19f8349246d1bfe37f8744a42b499c91a8d9f00a6489c90a5273a46a367c9338175048a38b40299227068237cc1078cdf242b391c033808302a648521a0c06904ea070c1a08202a4e3064c099526f8386021c10285cb03c549b637887230269492e9338175048a38b41078e17037a096c156924b1aed49ae41a8744a4d3019c04152679a3a49a40cf9266a4d305d493282710d5a490c1a1526782fa367a932c6bb0d6e094a913c1750d761adc35680c901960d0c146825302ea1ab406480cb06860a34716834924260334062822f0d761ad435580a701f21084744836719be39fc91882c500be02546f9825d041e489a931c8350f39498622e8065032e497e061871b24bb1bdc3d083cca4af20dc38c417582ea391a929c10700c2495a64dc6bb0d6a1ab464d524fa4521ce2911d22302fa025c68e521b8cc6195c03482d3243505d6356924f02ea38b41a98343044b032414a41759c2e08941188dc904663474029809704b61ab4355923124a6337c05580c9242605d415682c51b3e35dc6f98107248f06f4923525b820e496606192578e36495637b87270269494e029809701f202aa928c19f147d493e1128e17019603441388e2d046208cc6e48d1d249b014c055524b80c607dc3a286f10e0a03bc9189247028a001403a524982a6020a923c063028a083c09981f7244b1ca440a874a936704cc03a88898e461bfe41a8704844b26cc72383531c5a222411286ff0d5a077c6e4820b1be648941628346936722243569225068522264d98888a44b089437f827504e237cc716820b03be3722444c6ab111203240cf9224a48b212440e524386a6391a91fc0f51d1146f604d91bca4731bec3a649b38d56198432b89b2844b1aac3308657137608944d9c1a3033e3a4c6cf84f51cfe21b68ed84d2844b26fc35689b31c2e088c11286ff144a17e42bd886d10de1aac4dd89c324620c5491c833f06860ab413a82711be638b40fb87490dee1c6c91f80f3018549060248082a47f1a8490f840b0dc217b491ec84b247720f440352399c8e0d244df86ad1366385c111886d10de48c41a98e2d246f489c74441e78e9a030c37d871e83bf077c00f81e6a46b1ab43559233813205d2918c18d1aed48be0de81f6a45b0a04915c0c30ed248a641a8716a44f1aac07b82810ed21bc438b80c308b6117490e52259b3e488e0bd817d1a9e3474910c0510155487e355846908ca487673a91db1cfd486e35680d501ae0d1a90cc3470346485e3308657099948560bd8d4ea4271ab4908c0c9241f032c1a3520d80d209d4905c1c30405482603380889937032c07e83670685224633d91ff0db91bfe44885d30dfe29ea53bc0210066077237fc8910baa3a445258a7f0b8e29dc340857d1936213437f88010b4e0fac7444c9b94fe1a8418a86dc94cf1a04530c6dd0e07211c381883990721aca51fc6ad0d5625c604c817891230c5464d86a10cc2195c8c88a7d112229342e58a790afa19f434b88270e061ff42d383cb099d22463558a670d5a28fc4488e910d72198432784e709b625c453084bd024605dc0b38d9ea32319ec8c852078cc2195c1f0847509990d061628e46867f0d0406d833ea40b1a4416c82a305a11de633b83b10a7612ea380c7010ef1480e33b869ea40307240e5866aa3ff211c38188270d2947f633e8694a3f719ec8fa42db8d1619cc37382db0d3d47e60e38034a3ef1a0c36f477390921dca8fac6a30dbd47ce336867f0d2d2086410864a8f8f20b43e351f180ae07823c1c7dd0fde1e0a8f7c7c30fab21243ea51ed8faa212441343078d5a0c1a8f5c293051603828f4c02f006216228f3c53b0c160edc22647eb8ad220ac41687eaa3cb1a0c18e82baa3c7007401883c0a3c307148e951df80ce03f404151dd8222049a8d3c381234d476e04d846f070210928ecc127005e078a8ebc28323ab1d1441a876886131ab41878308a3a71ab418451d1819203342ae51cf86221b428e6c06b0d1a0f82000c009000a000422e83eb079a04d48e5c7a32393205439451c787c216e62d785b90cd5471606980d90069470e337859523831acc3fa882d107d071e0e281c70cd5132e34684cb00d611bc1f051bf8136336c8dec471084946ee23c80e0a37314e422951b78cb2199426651b588b612223f0c8350fc146ce29c8456a3631ab45d651af80ce03f404351ad80ce0ffc04351ab8f3a46a641a87b6a34f026c237841c89a3134432d84caa34b333c27a8cdaa3471acc1a6883b107a1e428d0c5210d4e10242fd919f89f21acc3ea919d909220e28cdc66d0d2e163c8ccc8290fe720f43f947658d661d9440d8840a32f14e436851958d4e148420484fea327147427d51918d2e1b748c7c827231b2124423518b822e05ca34cc66d0cfe1a628c4c499093600d28c3c6a905320c5c17a421383e6084a34ac66d0d29) (ReplayFast.packedGroup 6 0x51c0a88ca69ae335c40a28cd6a60f2a44989930706422c5a905c26f24154c4e3568aa6a60f1ab49838aa6a6231ab41a9833ea60f4c1c548530f8cf61a5a986c22924ab49543ad530b8aea1572984c5bd04111f5e41e87d6a60f2c5c350930523ee4c1c42553058cae19849825307907a1df491053058a7e1332981d2910eb520ae416882aa5ff1c7c06147c5907a1f128d8c4251c992cbe1a486ad165e4bfc8d852bf837a4afc9174be39afa361c33186570d5a354416b82b3165e2c925b8c3531b092cbe597831706422f8a597cb7106322cba97fc31d16494bde72684671cad4b9e0cf8346a5bb0264953c6ab0d5a4a9a96ac0990d561ab401d8d39254f043c0bb522185320c8417b48479092211c8fd4d299b0217a46ca486f90de4bda64dc0c9193521be43786630cae1ab413c8d29068e48841695295a34a32aa928c1690a8e3672910c2791a5221bc90d85b70c4e081422c8479005e494493d92810d5a0d0c1a48d5f00c237ec71e825b01ee4a0a694c27910de09ec32b866101ba068c3138d31254d25be12d825d1b9925b623c855c90df09ec437929904f225bc4d88d2912da48841628d571afa02246598145252902260258088a44321bc13d929912de26c4694827925f649ec35586ad067e0d1c1a480dd0346189c2db8d571b9a03cc6f7806104b64a0c90ac46908ca4b524b6c2790cae1ab4330896d00d20b141a38209034634c62e084d29a5309ec94c82790d5a067c9288347005e00741628089196607741088da2937303e4939496f84f621bc94c827912de03740cf81a30c4e26e46518d2902fa16dc6be4d298b6e33da651c0c9019e48824dcc6570cc2134c2e0896da5ba35f24b1c96319ce05ec6774963830205f4692486fa5ee21bc4b1896c92df1ab4982496d8c220c54515866d0d42464451649638d5a0b7c16e833e90df21bc97f92f704f21ae4327866101120074025804d009e494426080f312c625bc93d820b12d925be694813f1aa925b64df89b9023e34c24b1c963041625b2044c0670106022406685cf0c4d25b6356896d0d5625bc02681671af521be97f92f701e621bc00e925124f64c0c90a89bf041e4b9c0298057193e06046515303a5ee09e4356930290df4bdc13c86ad10de4c0e9819305868e0b641a1530384f2195c33080dd0346189c980c5b509a521be437925124f64bdc07992ff242a26fc1078ca719564a540a38cd6a573189c22c9282a52b1aac356896f02ce25b290accb71ab2083c0a28962937f09e412e8063037a485422c86270b42475c955486fa5ee09e407992ff04ba07a403186ab005e00a4018886f0192037431384250b42067c055927b03ba4b9c94a86ab137626fc963840b257121be0188029005e4bdc13c80f325fe09740f480630d561ab41a1834903ba4b9c4dd89bf10de48b422c840b0c4e10942d092b91c114bfe35586ad031248cc97d52fd8d6e18ca97dc18d03163542944c18d1ab1186e944861aa5f304cc08381031a49186e031871d0e96030c30d81fea5ef09ec94c52f584524bce06192570eb11d5e41a87568def1aac70491db1c091bc6031826101861c6c37b87490e2e1bc43b486ad245e0ab419f92f186920a1a977c1bd0b4607fa946d28d245d4bb64128748a5d735646988cb725d3050409952e78416083c65752e582f634c2971c73b25c3209438452df8d56333c8ed8ccaa597018c10792caa5bb05ec69652db80c204d296cc5e91bc94b5e355846708d64b566f291db1bc14a1e03092868ef721243bd52d386f6115a968c0dd068d4b3e35592cda3b639ba94bc759252e0a0a965c03b00e94b266f285a31cd51c4e41b8712a58f48ac14152c5855a48ba8cec6ab1afa36542d191db1b1d1c0e32586b3233a207236fc7030dbd4b0e336870323f549162c7864b248a1fc2960c09300c606f495592bf84521d1c95ec8370eb14a369468748a577018c95552b99bca333c95580ef23ad4ade38b88350e214ad602a80aea4e7025c93952b388ce11ac735527d8f4e1bf606186fd0e411bee3a2874d0de21bec38287a524f94ac638d80c2a4fb49f403c52af904a1e82956c06300ca3782955c1bd03f14aa62d192a4a54f1aec35a86ad0cc6195c1698367067d4a961b783d4a5471aac233846b2543388c8ed8e1ea53f476c739529d8e4e04ca94dc075000a04ca94cc6b70d6a18ca94bc8370ed533f60be8cfca52b33e40be8d80a5274a3c061528ba516030a948c8250e4d4a3e393928d904a1c6a945c71d25134724099528781861c6c942c6f70e4e04ea941c0c30e3e0a143b7c6fb0edd4a0693f8d9d0336354293fc193032e35ca93ec009079d49ee04880931b0149e63098a26a4ef025c9105275906a1c8a939c0490155496e030925aa4cf04f4041525380c200f40768145249701d4914c0c31c8f48a43824db384ea01a41628202868336cc65783e91b6d05d635d86b702ea0d0412792272462391a921c5a107a948c63568353058a0cfa913c3411b92499c91386610cae37cc918820d19be019c0248087246f0ff42675231a4620d046e48df30372018c9338097244e1ab491b8e2d04e2385c0498263247e490c1a38343055a0d4c0fb8749104a486c38d80e108b2030a921ce1704c6024c03186ad03463a4c90f80c30e361bdc3a4922f055a490c19f5237868205d435d86b704f6)) (q (ReplayFast.packedGroup 6 0x3822692c1a1033e062402f92a51bfa03b469292dd0185349606e80db0cae19841368d251c2d4b76990814525b94a96990814501da4c64990819f0312037406d80d5019e017c35586ad02ee00bc0188101084a04cc39488150e3a1e8c061826504ce08147268e570b4217049528e4aa6cf099412d8e18a5bb4c64990818900be1c6c412872702712f8e98c93210342067c0c4805f1caa384c076809304ca4b74061871b104a1c9c5f152dd8342037406786ab0d5a4d9496e8e7ca6cb037406d846308ce39cc74993638b82189a98cd31903420ab446c8def1c26058404480dd01b6035406786ab040600cc96984251d2617a473e531991b24c646eecdcd11b248540cf8dd901da0584044818901ba036c02f809304ca030c38d88250f4237746f285e91be6189c2d092a50b6a37826eec8d9242a0374067805f0d56476c2128de106d20dec1e683e91bb948563559214a6c309b470b535f86960a1a1a0c0dd019e017c03686ab1b76476c2128db706d20dec1a083cca6330ab40d080db01aa195c330931904114d4e2d08204a6a31594245532191b2355c6ac81610112037406786ab0d5a4b4c6bb85e91ad24b76212803102ed4b4e06e80db16cb16dc31348d9819e1aac3568b6511b24b749a98cea91d748bc6ac48d9833e2d946b0826901da23ac331865703d20b5c02f86bb0d6a0d8c6ae820f069623649a84b6581da2d944758161011206840c480dd01b6017c990820f25a637da990c8eb03124c8413481451367017c94d87e70e9a07dc008800713654a6e02f870d0e564a6a9aec46d243d4c86475819f0312017c96a80ed028a4c8403a52d3a6962054969535b8d561ab45af831916414b4e3948189254f017c0a2813896cb03b4475819f0cc6195c0f482d7254e4b4c0d086b90d6a384c3168e171c1a15c436c856516c94d6640a878aa5a723ac0b080890342062406e80db00be4d2c40a872917c70624067805f0d561ab40a28be2a54f23ac0b080890342067c0c480dd01b6033c02f86ab0d5a03b40a28dfd269620543948be397c604ca475c161011206840cf818900be23ac15992a71caa083c10681ef01da051470c8daf1bfa024c96983490c5a395c727846d0aca493e061924f03694b4e6fe80dd01b6033c35c86ab0d6e4c9c3168e570bd23934485c42125a61092475c19f00be1aec35a86ad1ac203b4134935906c64d34107834b26a223ac190890aa6a3067c6b0834b034235cc9a8818901861c5c41a8769050d4d6696e8ceb019e1aac3569353a6a605da9abc34926ab08bc14a5353821e060469052dd834235cc9a8819f1ac209a4076818900be4d4c0618717106a1c1496e8d210076052c03a820d132635529a9c0931ab14d46355846508d235a48ed8d66a54f067c02f82b325aa03b40a280750e0a20d4391819f028a062402f92a71a72040c09a534f88ca030a953c0cf254d4d3670c82b31ab94d2e13181bd01261c743a580c303fe168430a8627243e3a4a973c6ad04e24b9a9a4c36b08ba495e00b80c324ae1bca9a3c7e70ebd35c60368d70a68b1094711479b904a1e6a3d3c78f0f4d4d066e6826726814d0e96b93418c5a37ca95bd2b701854cfe41b933d8e32030a8d4c0c32352121299dc0c3091646a68d48716a67337dc1788e18a66f03ec14a531382fa264c6804db3838636ca6b8d3131ae14cd60be8cf6a66705f4675532fa5c21c52992c10702654c8e1788226a61f1ab4987520b80d2482a987c19f04e20d0a982c093044d4be6336930e8113020c036808925ba055a698c31906993496698862697c704040bb498f90961df641e877c8113020c4c3814b028a4b746904083a60e276435d86b517c6360c98280831956083c6c28d7d058a361c1b18d51028a263a041d30517c64be469286b50d6e019c025808301960224319530593b24c1c97c8d2517c604f46c182ad1aa24bec03081390e4620d43829305195608441078d7b1afa015c0e18d9b03c64c8c2ce803f1b154c160a98d8497c74be469293070d721aac33186570d6a19845f18067009603f4043808302a60b449928337260a367426783d926152f8e6558be316e24cba998c7a1079d4cbe5f193070cc6195c6a882d105b205144c3532b851e0772990c705106a1c8c09c498f8d5a263a5f1cd9b264a4c845f153258cae1ab433082710686068c2664be39b362f8c02f826f26564c94997807702923542997c709104a1eec3168d971b3e1184996c56709154cae01c803d19de4ca66bd932781f6091414a532581e2365a991c0ef00ee4c861fb8d96a5f34bec9918d8302363614983932105b2258c4c98d7b01f604f415693271b0e4ca41378d51052a018497c8d8124f608bc3948265037620549925329a60e4c846c282d917c54c9e9918d8302363614983932105b2258c4c98d7b01f604f415682c504e235f46a8829500c606e497c822f0e52360493d881504c64c963ae8228a64703cc08d93072642361416c813d055a258c04b8abb069606c40d38d87058a35f46a8815700c64be4033804901f21c8c04380ad106a0f8c2138d970f6e12324d7c22f0509264e04b80fb048a493237ec6fd0f81263e4d7898f0632264a990c9871aa2050c6cd531f84de080a98ec69726371acc414883d10751d4e40d8752a63316f426953178cae4c5633084c89c8f030c7238076a627) (q (ReplayFast.packedGroup 6 0x1d438488250eda0a0c9af82311bf94b7638b80c2946f0d2c1788a36a5a74a64952d2d303dd4a8e9b3825f1bf94a7e06192c70e2e20d43b4935f1bfa08c46d7521fa4f636040de832aa3ab16d470f4e2d8c5a360a6d5c2f11735368e6d1826b04da37626d1cdf304d2395a6ced29f1cf935761178282975705f468145e78d561a8435686d905e22e8c1968bad09ea13cc27685e70bbe379464a88eb856a0abc381471f8bd22e820f7c1ef242d0cae0f381f883df07bc43686630cae1ab40d182d71ac235446ab832b041e35746ac82f10c5a35dc38f81f31652184c592471f83de355c195820f1aba18b44368d51034635846ac82f10e8a024413480ed0312017c3568d9d0e3e23ac5d54d9d9aee1aac32f86570d5a08b45d487590b8a20dc8ed87191ad2119c06148eb83de355c195820f1aba18b46bb886d1aa2068c6b08d59012209a4076818901ba033c02f86ab0bd218646b480c323b6109438d8d6d1ace0da441283ed26611c7e355865f0cae35dc2e285e923b635a2195c1ef1aae068c6b086630cae0b5c195834b165e09f46ae8d9d0e8a21b46a8809104d203b40c4805f11d61d343f3871f0186102c230846b259e35a2475c2690d5a07dc18b831d13e10cae0f78d570e8a21b46a880910346358413480ed0312037406d805f0d560cac0fc85a10c4e35dc2d18d6723b635a423380c30e3220dc3ac8d5905e217a41164745837a3562195c05f03de068c6b0886d1aa2355c07688eb04d21d1441a876906560a1c9a6432b83de03b44368d510122355c0d18d6104d2062402f874d0fce1c7c0618749104a1e243ad8d59037a0bc4195822d0c3236763168d7691d709a40c488eb0e9220943c4832917c70bc46ac41fd97c607f2680c2311a0649346d74be3a3aa0a1a5ecc83d165b207c325473b8e9a1f9c395813a8e7306f41788615845e089a13ec6ab0d5a4d6c18b831d174507ee35586ad165a2f641908b7683df09f430a81ef03f61ce415693111ba91ce613e861503de068c6f7886d1afa0514076818900be4c9439188350e7206d42b28de883f718540d180dd01b64a6431386570cc24c020f7c1a3028a03b4436818901ba033c02f86ab03f62f8c680873b0e7a209440a86f50e121c9c38e8d9d00ea083c0f781eb1b0638ac04881070186005c2328369268936760a2818900be001409a4d0197c6068c0a280ed031206d46808723106a1da46d18d9d04ba0a1a6d1c1a3041e367671585651c4d34060c480ed028a06d40d1886d00be34046ce85631b3534060c4810702692f8e0fd82ad028a03b4436818900be4c446c2810717c636ac7168d2c97c721b49898d8483f721b40c48d2517c6360c6c2835303f52f8e0c48d25028a03b402f8091264a1c8c394817d106a20540fd87050e3a1d2c6968be306a63402696c05f041a00f403a4d019a02264c6d54615828a03b4436818900be18546968d251b46361c70c93250e4605f441a8ddd1a061c1403b8993007a36ba6d1c1890c2a34b4692827d028a03b402f86bb0d6a09a44d9820d1b464c94393817d104a07ec3c4836306520bc467c89931b49368e436927b0312017c0448d831b0206f43168d971b3e11842f480c3233a1c6c97681fe9a5b1854436827d028a062402f8d7d1bb24c9439388250f1237341328cf785e20ca230ac86d0cc6195c16b827d028a03b40c4805f0c2a35f46ec8091020e487c67b817b1a5a328c1178dcd04ca0bc495189931b4606ec92a8226a54721b46be8dd91b9a09941178dd50122062402f86bb0d6a37441b182e324da37cc96b9282a4db037406d85cd0c4d48b6970876ca43f21b40be8d7c8c2b21b41598d87012203b40c480c9019e017c6ee8e4f243e00dc01c803d007e340c6d78e49015602b44c9822f088a4d34726820f04ba116c916427d828a03b443681890192033c02f86ad069209f4156833f0c2a0acc6c380911bba393c90f8037007200f401f8d031b5e39240568993088a4d34726820f04ba116c914807ca43f21b46c38107028a03b40c4921580be01dc716d26d0e093776727890b87ee394a30ac3490d5a09f4156833f1bb20c5c18e86b90d6a1ab40d88575174909f61a4814501da21b40c4805f03f635f404893250e461ca441a88150e0a1c7430a80c304fa368c01e807504224d046e8427d81da017c13e8075007233dc4c9896f1ba109f64368d7d04fa37444c993348c2b48546f781a31bb20d2c9a18dd083f721b40c480dd019e1ae435586b703f6349430a8d83011218b46cf890b1a5118560c48d25028a03b402f8091264a1ca440a871d0e9618545f14d25828a03b4107825d136518560fd861511b305f467c461580be05140c493250e5220543ae874b0e3a024407680dd0192036c0de8263018607fc2d082950c4e08bc11482272696185417881a31cad07ee0a280ed0312032406d805f11b2024499287230e5220d440a87050e3a1d2c3ae81fb041e08345f18295264e08bc6d281bd04c618b411480c303fe18546e44be38312037406d8df7037a098c06181ff254616843138e2c83f70514076818901ba036c02f89b300ea098c135800703f616843138e1691b30514076886d031223644d982631b01236643680db041e08349948d8290db068446c886d1bba37ba436c1a117c621b4692846d25a6487a436c6ab0cae1984049809510da) (ReplayFast.packedGroup 6 0x4c025cad29f04ca13d40cb81670122017c9a08e7901e2117c06187170e321c6c41a8837104a1edc3ac87a10e922e5431385a1244639ac9b18de5056606f40ff4b959cf2117c07880d301b22e5294fc4f50d563824436809b08e6009c2124d0f9a1e094c51bc233146d49860cb809100be11a46758dbf1bd2389c106929ea447117c8d8c05f07da0f4a5cac0cd08ee39ac1f691b1172a089a90ec013079946c602f81b7002a06f41e793531bc92e5635c86b7045e2e5405580b100aa11325cace7908be1ae435b86ad08a6343c0508b950a821212436c4f510da1bda6eec02701c1341e6908db71c3e340e118886e90db13d40d286b90d561adc704809b08e61084212836906f6115c4368e0d19d7024407883ed24c121b612c825f01c203ec6fb46158e364b8403c41efa6c639ba0d2c0ed03de21b406e80db0d56340c0d28d8f23b64d8c9b5434185e205aa0d2d2a5034a068c1a08d030d561ab467586151a0e476c97b82f117462e8430c921c9a0f39d49598461259d185667592a501b603740f78d03034a068c651834125a621b493d81890192017c35580c30e2e1c6441a88370e0a1cbc3ac87ab244618548ed8d07020e05ac1788e4d1bba05149ad800900ed341e6b08d6926324d6a30ace4b05e21852675d2a501b603740f78d03034a068c6518ceb1a0d06960f781a5254a036c06e8d03194605d413392d31a7b48c46fd41a5a54a07bc9698d03236221b40d2923102ea21b493d818900be030c38c88370f560d043558dfb26ae476c69e8013020e4d6c6b453579a0638d2911ce5724460bc4117816b0022089a390c72101854c8629182f10d421ab42f484f509ee4c645d6822b045a104464c86d526414d066b984f51ad14c4e6bb84671ad1328e651826504ce392c9b18e56994737f4702936326990d061a092a51a0633ac060816502ce4b4c436927b031205ec0be921d08c2119c9678d691a86343c4c98ca31b7608bc0dd822726131d6c412872726e948766aa845b1d1133ae37b84671c2d0d061a081a3254a33ac6a5d34d26e533ae436927b19d518560bd817d1a7e342c4c98ca30c2a36da683c86d03de49ec0c4805f01861c6c41287271a06036c06a8e051ab2051499282ad26110d0643681ef24f6340c8d8818900be341c0d2921d02ea099c0618719106e1d6435581670682352c739434182ce21b40f7927b25a6340c8d8818900be341c0d2921d02ea099c061871b104a1c9c3d08719106e1d6435584f52626476c0bd817d1a86343c4c9834119454c4e0b2818926ea359a90ed2d303de21b40d292311a06037406d93631c6946c606e80db0d5646c49ae8e7326ca4c4a8d8d3631ce6117c7374d4ba3b605ec0be8e7d1a9634642f48ca3045e08aa6aac6ab243934863558e4b1caa476c27a8e4c9a0f1bdc27a8e129a0721b493d818900be4a949a08d031b3e360469082670185340e68392a50d561ab48d88d0317424d140d18dfd1cae4d5c2f48e4c9a074d0495281651a06068c9b78d54a6e737f41338e56a6df21b40c480dd019e017c35581a502ea099c6ac8e1309ea4dd47048729084a20541b4837b0f460f341f48e00a6af21b40f7927b2682062402f8d07254a395c6fe82670186037406d80d5019e1aac9a1c42526860dec72451b182c6340c0d193449aab340c96981ef24624d0469ec86d24f6062402f80c30e36209439393751abd340e6839341254a4b4c436927b0312017c6fe8e5704ce05ec0be80c31a72340c38c8993194620dc6d7822f0de61d648d8454f8db2153a1a0c22f10da49ec113822b037637242f483409a0f4a94436927b2682062402f934d0186341c690d341254a07bc43680dd01b6035406786ab26d610949a1837b1b15341e43681ef24f64d040c4805f254a4d340618719106e1d6439792d30192036c06a80cf1a42341c4b192e505e24d5c0b58011020a089c69e822f00aa02aa683cd2110da49ec9a0818900be4a949a680c30e3220dc3ac872f0192033c6aa82f102d605f400980111a0e089c11780ab26de0fb46894d5590da49ec9a0818900be4a949a680c30e2e20d43db870525a603240678e0d07da05f467c899300a202b46d28427007a12140d580769a4321b493d92a5269a4d04675c18900be030c38c88370eb2059c969871b104a4dcc0be81650e4e33ac0bd93751a4133ae436927b03124dd46ac8ceb1aaa328c30ac1bb0c294dd602f81450269341e0f792a5269a4d04969886d24f6062406480db01aa01640288cf926ae341a9b9c1ef10da036c06a81c3132608144b1805726e3171c0f1536f90da07bc93d93410312017c952934d01861c7440a878b0e3620943d092d30192036c06a83cf0b424db61048295055a0d24194535780be030c38e88150f161c6c41287a10e3220dc3ac83e906d60f3c2d08205041206dc156822726ae0ca29b5c86d26d302249b0cd291b3d4d6e2f48414a69b09949b0534b8a7e4d161e59316a6871c6c41287a106d200cc02f83e926a60f3a9a0d2a508d61174744533b8aca4cea998d2311c854ca697087baa64307040df86030e054c6613282f1002600540b5840d04590ade93e83d285630adc1588702a627476c73e51b19bfa21b493d80dd019e017c355803d0376005c11483690bd246c294ec82525394c460a29324a5674acc73a84631cfd4c0602f803d0422)))) (q (q (ReplayFast.packedGroup 6 0x1ab427b84ef263217a4208822d120208ac5d684270c0606ec0e081bf045e1b5405087031906322402980b28b4b13b42d288071cfe27c623c8b64900f1bc41328091032a017c061871b104a1e8438c88370eb21cbc98c937704ee4c522d2d3730de20994048819500be030c38d88250e921c6441b875905e213b429f86a10d5a3a0c6f28e23037a083c1168227255617f42be85ed0b4a201c41e884b0db627c2741c6f104ca02440ca805f01861c6c41287a10e3220dc3ac872f26324c841e683ef1d054dde37882650122065402f80c30e3620943d08719106e1d6439784ed26324c849b75373a6e618b473f53738de20994048819500be030c38d88250f421c6441b87590e5e13b498c932126de09cc98ad31507994dbe02f9353079a0f541f785a10c4e3a429a9c4791d114c8602f93528de313b499086f126d7100c37b936588ba3832378c6ab034a11c42ae855f013610941bd83690842109c20186f71c021bc41f4879d106a1edc2428e0ca6434c849b2846108ce39e29b2d32104da0654048805f01861c6c412872726af3564083813502923842378c05f0de14d4e1f683cc9bdb017c6ab8107026a05246f653318d721aac35a8475261533ae1368ceaa553017c954532189da4c0470b531587de3a42980c47926022d9613b8b64a6030654316927f1b9a38446fb8d590292083c97bc2b313654b4e22d8e6ea56b118c22e8e78a4ff097c1348dd099d706540488dcd09e635625d2c05f1c120dbc378c3cd07de3842279c10705664a1a276c6ab09da13cc37891db1ce64c0495a832d1caa49fc508ce931422099c235809100be06f467585a325ee0caa196d2b50122065417892990d56476c9698e931ce611ac133805f01861c5c41a871b104a1e8498a80690e3a20543c58719106e1d643db826f1d0a2e946db85a1040a08240db82ad045a184c1964ba581361aac1b48ba4a62b3a4c739846b00be37bc2d183d2a60313cc70952f7841e38aa969c6ab23b639cc1f68e848de313cc37892b581e23a12952c5c524a3168c5d446f189da13cc7498e7d08ce4a9472a8e130bd21bc4508cdef26624a62378c4ed09e63a4c709809102c21ab46758e2b041e2844378925113d933ae0d286ad04e233ac1a152a589da13cc74984670122017c0ca826d01861c6441b872f0eb21eac9908e12a53f48c471e524781861c5c41a87b70e3620943d0809b0d560fb42438427079a0da421152239c960d0c1a98e34a35706943568e439bb2390c1a14e65855a0d1a72bc37b01f6115a6eecddd0849390e1a98dd4993305d472b44f38cae1aac27991db26292e962118427090d23d601c80a289e713b427a8e7f26ba065c048805f1cf203c447a825901861c7440a878b1c1213cc726827504e23794711820f0de113ce35a86b709e609bc31944f389ea13cc73f48f589ea39e407884ed1cfe4d740cb8091034a017c3568e0904ce030c38d88250e4e23ac7268347055a23d2475ce7f05e2179e36c8e790d721ad435685710aca2e92279c19704ce179a276c6ab09da13cc04d91db08e610842128e73084e0da41bd8e65007e0fa44758e84972b4b843ad48eb8122017c078845d11d60964139827704f238ac6f78e55041e065430a48eb88ba03c431385a1090e46ac6db44f389da39f427784f71932059c048805f0d423a14078845b09e60964139827704f238ac6f78e551c26083c0de819501861c6438d8837104a1d643a492c7045a48bc11a85eb11d513ce2768e8509e6384c93f86270b4213b473e81a50d5a488c72a8347172a390c436c45b00be0dbc43652238c4e168422d80f10122017c13280c30e321c6c41b88250e5e1d643d093191b6e390e2da8e729b6f017c436c3ed079d13ce2768e7d1d0a034c06684771ce621b472a8e1324fe1ab40d2834307da13b473e80f102ce024402f84f304b638ac675c3531c8513ce22d84f2972b0ab402f87a3102a1ca447ad311268121b627684771ce60fb406680d308b603c40b3809100be0654709826509e7030c38b8719106a20dc3db8759090e109c2048429085e08ac7328d19045e4ad2276c8f504f2096406f80d109ea1aac2768d211c9a393c212836919d513b647a827704e6096406f80d109da13cc27a819702ce024402f86ab10da2e548ed8421084a109c1b4837b1b6e37a47138e6f1cc2083c0778469007e0fa430ac615018536de0cb809100be03c422f8ceb0186396c38b83f31a0f20d43db8486972b017c3508c951cf2388c6f280f108be06f410780c306561c5c38c871b106a20dc41287690eb21d24141822d03ee17f42be88ea90db23d406b886c91eb2e540b381a50d721aac35a86b71b6e488c31388f50136476c21084250066009c010837b01c2115c05380fb0ae2171c2e781e11a0e491c930c3ed07d23982923c6ad172615045c448f5a446189c0b38b951b6e13d40cb81a50d721ad43568e4d1cf20d0c9a08107248e486c2b8856511e9491e0d286ad068e0ab471185b704b6491c6f2521ba3d60d4c90d52238cae198423b84d29b6f13d40d286ab0d5a36dc3138e09013610947068dfd0dee009c1b4834323d633ac6fb85b712dd36de2398e08972b0c540d286b90d561adc94f8265172a026c8ed8473084210943138033004e00841b4837b01c2115c07180a701f616dc2e381e124c236dc6b38e1f028a) (q (ReplayFast.packedGroup 6 0x1b642b2854a9c231aac8ed8091032a017c0618719106e1eac1b886ad1c220fdc72d8e8d05e22e8c9b18e909d1b1c7440a87e50e3220dc3d5819506e202449718e169cb702440ca805f01861c7440a87e50e3220dc3978371002605ac1788e8d1c2d384635591db0e3220dc3d5837101221ab472d8e1105e22e8c9679363a6b64d8a708c71d102a1f940ca83711c2e384c36c854b0ac2384272dc717106a1edc3828e5aa6f30a44070537788561c0a9b9d35b1bf936be35591db1c9a017c35c86b706d200241b680791c9208346d783f90b3a016c4c9845307854d8e36c8e7ca5c7384c36c854b0902103c37b4e8d8a9e3a32734c719106e1d6439781950122355470b93190e3220dc3d58459019a034c1b880911aaa103c2138429085e39a468e80550159396e02f800900ee06ac2454d0b8d561ab47398e750db22e8c1788e048e7309a406680d30122109c214842f1cb6342c02a8e050e7202ba952c19501224c6470242b78122017c22e83ed056e18b46d192e31caa065c95252e3856e18b46d183ed08ba024402f8195254b030c38d88250f424a92967c6b50d7215c41b886ab0d5a3a4c70b8dab8aca36aa952c3cb079a0f4c1b4836f1c864b2473f42b787da1174048805f254a39546ec81970c5a32646d185a3056d4a9622e83cb0122017c0ca92a51b4611ec061871b104a1e8438b88350f6e1c1406983ed08ba017c35583cd06d200242118077084e06ac24252a588e606541f6845d0122017c95280c304ca4aa61348dcca54b017c38c871b106e209439787a1079a06541b8809100260dbc0b5928985e238221b8c0ed06e149763559222a3ab358472981070326052492c41fd834a017c356827906860d1c3138349055a16842da91d51bc2083c0fe4e3980120f32276c3ed08ba017c71c82790dde0f341b4836f1c8639321b8c6ab09da06941b892239cca15728d5c16125f5399635c86b50ae938e622e86270b4238e2721c6ab1c7b026c2124e3987a61bbe3ce88350f6e122a1b8c4ed0d6a1adc23c8633034a037c356837109da11d491184ed08f21ad435b8633034a037c35683710dde393c1a183531c791bbe27684790d6a1adc3778632965f0fb402f8e428ddf0dc42768471165e1bbc72692311c711bbe0b38b2f06e213b423c8c990dde099c1f6845901be0364048805f06de17a47328205036e08b492e875a9ccb1ab41f685cf171d390e1b783cc965f0dc427686ef08e2037c0d286ad165e390c726834306a638e2721c4ed08f2195c23a865f0b8a0dc464c80df034a1ab42f48ba90b46390a597c37109da11e464c86ef04ce11c422c80df0122069402f86ad02d2030c38d88250f421d248d581bd0b4621b40ff8e651c991bbe27684790d6a1adc31983710dde34f46fe46ef86e213b423c8c9908e21164048805f1c12373413592a9251249f21b8c4ed034a0dc407180ef01ca03c47138e0d05e2344c04b86ef0de227b49678b2ea4c30acc730c5e916492cbe18a86630cae1ab473c8d6d1bd20b5c159862d164a17a474446f188ea39ba377c37101ca03c4689809701de389c70682f101c6069403686ab0cbe195c35683cb0de227b431686ef1d1217142108de9088a168c9308401171927b6034826f01c11bc627684710de11bbe3168e791d1217a437746f186e203c405d84ed00be4d4c73c836f1c1a0bc42f481c1106e1e7c1e686ad00e227b20e0c72f0eb21eac0e046ef8796197c32b86ad254a37a21b8c4ed06e2100c2388b2f0dde1bc4967870988c22d946aa46f181361aac2768471084a0dec8ed8e5b034a15742af8421084e3784378862d1c3e4b3c107803f00be0fcc03c8709104a1eec24646f18d56476c2018d5508c239ba377cb2f09da0dc423886f108d611747448b6501361aac238842506f60da4316809100be37a47138e61037a083c01f83e900f21c1441a86ef002e041c6b64b2f8d5613b40d2837108e215742af809b084a0dec1b48421084e476c3788265032a024402f80c30e2e1c6c41a88250f6e1e845978e5b259e4ad61f984849cf7026c355842506f6009c21086b704de038407d91b2965f017c93083cc86e31bc417881950122017c1b88459256a2cbc7358d691cf6041c0a481350e5220543ae92e3264239fc2308e78a64309dc9b152e39ad2099418a86630cae1ab46f282d7037a0acc1168b29136618641078e7f0c5a388a597c6f106e24ad422c82f108ce116c2058b2f1d1209dc9714b2f8d5a0c543318657165e18b46bb8df305660b5c5924b2f862a1aec33186570d6a1ab416b8b2f06c62df298ac34b16f94b8e31385b51cdd3a0e03e8c83a5c606d21b8c6f104ca0654048805f01861c6438d8837104a1cbc3ac87ab0e4e0dc40e08d69020e04d40a48e7a86e30dc437882650122065402f80c30e36209439384ed0b4a32545b28ded190613cc6b44c9580be35dc083813502923a42641c6ab09da06942d2855d0abe1bc41328091032a017c061871b104a1c9c38c88370eb21c5c41a87b705e237b40de822d081213cc8da8d6c975b017c2d0832b041e4752279c195012213ca2d2c47508f239d21b8c6f104ca02440ca805f01861c6c41287a10e3220dc3d587590e5e0bc4276853f0d4216940e08c95100e0dc41e6480787de39ea1b8c759012200541b8822d0a46177c8cf41c185e209940ca80910d42) (ReplayFast.packedGroup 6 0x20f4086810b165910ae0f786b50d6e18cc21583ed06e21aac3508611085a0c5413c86270b9e171c2e68c0517fe300c3379190885b10ac5b281a50d5610b40ca8e8d0aba157c276442d87da07bc048805f085a4d9c06187170e321c6c41a8837104a1c1439787a10a9e1bc41788dd9041e38e403c46f186e2024402f816b000a35c403b454f8122017c0f7936701861c6c41287a10e3220dc3978371267233aa216c1ef085a153c93f825d1bb1153e21683ed08d3024402f80c30e3620943a48719106e1cbc38b88350ed21c141b88dcd1bfa083c03c8005000e05ac0fb8317050d10b60f78df6885707bc35a86b70a9e18ca196c2631ba10ade17889e883df069415b826f065a1164215846903de4d743788c9908ce10b2378d35d06e206942a593311cdd11a6215845908c611a4216c6ab1d0a39e473d855c88571164355845d08c2116c6ce8d550aba4c8473d8e6a865b46ac21582b704de02440d2805f0d5a0cb43788347055a10b40f781750e3e3832216c09100be3834216871f84ce030c38d88250e4e017c9888d6c8de30cb421582b704de0dc4048805f068207bc65180c30e3620943938e4f0e3e383439c8e8886831bc41a08e0d085a393c2a587398d561ab417886d9174510b6744834188ee39ba196c42b056e4a7c21582b704de0dc404881a500be1aac216862d1a96030c38c871b106e20943d587a11c9e1ce41a0832d0aba39ec5d2880706de39a49b747398122017c215862d1a961ce4061442d8856024402f842d191e352c0618e4f0e3220dc3d5842b191e0dc404891d5065a11c49a98e691cf1323e23c8e84885b10ac1b8805f085a352c727809100be030c215873986e21aac3568e9105e22e8c36c8e88885b024435586a10d5a11cc73c8e4f192e38341b7826505e2030c5d08ba30e32178c2f586d7106e1cbc3d5873902d510ae8d5842d056e09bc0d286b90d561ad4356842b068e0ab46478b6502ea4c2c048805f1c26357c1339292991f10ac15b81a504de1ab41a1842d06e21ae435586b50a7e15c46d7442b885a0adc1378091034a017c69e8ca301861c6c412872708562d9438f8e552662392a38fc371034a1aac356854b0aba325473d871f05e22e842f493311cd51c7e02f93568a971aac3568e731c263a4c8ed82f10e3e39f2215c09100be10b415b826f1a7a328c0618719106e1eac1b886ab0d421ab4316854b191e37f464c8e4b23b610ac7264d3d885a0adc1b88091034a017c35583ed1a7a18b46a580c30e3220dc3d583411bfa326472a8e690aba39ec72643418e3620943d08719106e1eac39782b706e202440d2805f0d560cb42ae8e7b079a2e940098340865b0dc40488e931c260cb47348e7c9a7b10b415b826f00d20dc4048805f0d5618b46a580c30e3220dc3d5854b1bfa32647348e4d01364d0a2a5c71d102a1f9429f83710a964b3a369c53f04464cea216c2b704de0694356842d068e48c48d582ad0da6284469e81749abf017c72d4d3d8122017c6fd826701861c6c41287272622357a508c4771c691b4e21682b7034a09bc3568347055a46ac048805f07da153c0ba934b0da611c4508826701861c6c41287a10e4e34f2734c36f26b534f61e6801306de04ec6b44a119a7a0ada369ca111c25153e3308657079611e4269442da43610b40ca8e8d08ea392a216d21b0646352c1b8809100be1aac35086ad01861c6441b87ab0a9e323c6fe8e4b1932476c23a8e4d1caa10ae2f4937317423194209837506ee0bcc369842b085a1c0a2a7c2b70646352c048805f01861c7440a87e524360dc435586ad1cd2153c95282f117422e8c2f48613173e16f473984711cd54a9670984751c09486e90d921d832a064c6b0521b8646352c1b8809100be030c9a58719106e1eac90d8e55193211c4726836f26e5486e15b83231a96024402f80c30e3a20543c5871b104a1e8438c88370eb21cbc9a580cd04de01a41b891d505e205ac00980111b6e089c2d0822f26d947567098471174b1c6c41287a117493a4638e88150fca0dc42a78e168e731ce42074e8d832a065c72a42238d721ad42b2857104450c8e23b8479262d088e35586ad1736317c62d8223064637f272dd3111ae50ade0d286630cae1ab415b8e1184e20d0c1a38ded86a60b4a6d7c565126e486a5afc00700e92d76131922e856f0adc72782b706e21aac33186571b5e18b46f68e6f23b60b5c9898e8925ae0acc5af861916b937b62358e889b5f0654048805f0c5a368c061871b104a1c9c6f682b70c5a368c2798d6c8e7314bc086810b0e050ade39c82b70122017c3168da323a9342e3cf8b2f906e1eaa15bc2b70e731174230845b0c5a355215bc2b7034a1ae435586b50e724c2a485c09b08411ce60ca82b70122017c23a847908e2368c061871b104a1e8439c8de1165e379239cc091032a017c0618719106e1eac3ac847108ea0dc448583ed0b4a39ac39c84130bd23812485c091032a017c0618719106e1eac3ac872f08f211d42388371121639ac39c92a5081d242e048819500be030c38d88250f421c6441b872f06e2242c1788ceba43a05aa485cceb1c2d0ade1b8809100be1aac15b8d9d1a1639546ec8e4b032e476c726862d1b46326406187170e3220d441b87050f564dcc4858dae9b3b1aac22f845b1b39342e15b83710c5a368c7088d0a8a97))) (q (ReplayFast.packedGroup 6 0x16446c3432388e62d92044c6ab0112476c13e42b58d56476c08281a500be11cc721803106f628fc6c58d831b1e35f493d803f07d203bc10780790e0a20d438b80c308ba365a0bcc54f1aed02260bc9299020a0694191808906e205e40d2923524fe04146c18d7d01de083c6a88d9b03320acc0a489b28113069491a808884fb195c33084ce81130c8c0828d9516ca0dbc2318179020a360c07780891b361aac0d2855d0abe041402f83ef079a1bbc6cb4089820a35f41078d81037a118c04a825f01de022402f86ab0d5a09f406187170e3620d441287690f6e1d24141828703ee365c110831d07da121c2048ba2855f4d9c9518df682f3041404481a500be1aac356862d055e361c6b08c99013205e496a8031021e34e40a082b50126099c2f48e4d23b61094725845908e20cb47278e5507da066c72342b59bfa0abe31681a50d721aac35b842d055e48d4234809b0842109472b89ec855f10b408281a50d561ab415785a50136476c2128d8f006205e2157c62d1b4610b408281a500be1aac2d2840301361084212842700620da41bd8a3f1b16367c6be919d007e0fa423583d50f3a1e7c3d28835106e1f9c3cb86f30e9a0e841cf8105011217e42bd8c8700be1a8493d8d81037a4aac9778017041a0ad41578493248916960d2862d246a11a22c8c1a5246911a60829368885b18b4216846904fa16449a680d90b4a1aac35680d3034a05e4017810108b24c7c156832d1ada383404992868b4b04146cb4591820a10b4234827d01a618b40d286ab0d5a368c9a28d9702f2040408792cd065a1642234c10501124d4c2388e790bd23832216c45901be0364069862d034a017c35586ad01e210b42d2827d0bd64d342348179005e040408782050c36100c8ed86f71ace34fc049814101864c7c38d82ad2539186e2de847a8bd710b42d2827d0c5a368c2f545a5820a02240d285a5266211c470285e91cd517ae078845901a6069402f86ab0d5a11a40bc8101021e164420191db0dee37846b38d3f01260acc0a0928a8b231164082808900be17ac04980c30e362094393861b0bd237946b485911a85186e02f8d771a9e16446f945eb88b2017c0368e091b9a356404a82b301864a3c9754469820a02243558d8f1b3e476c694442d81be0364069862d020a02240d286ab0d5a11a40bc802f021e4d3421682050b424d1423885eb07da03c422c805f02d638246b48d43012600ec0a08e46885b1ab406986ab034a05e40878101020a0224331865705ae4d14238842d0bd706646bb8d690a9f17a46ac442da69a03c422c81050112017c2a784ed0126030c38d88250e4e10b402f85a31aee353c2c8c2b325d1153e1e586570cbe1714078845900be05ac73f8de51c1235a46a181bd01260acc0a0861b16dd13b670b85a31b9911a60788459020a022402f8d9f04da49ec694847104fa491a215c0c30e3620943d091b086e34c8491a8d8e865b04140d280f1246a365a15bd2630e0909f60cc819d1ae507be0618d070e2d05ae02f809524fa21b2082c0ed0209042e6ec8c990d56197c32b85c51c96168c6314105885607bc085810502d6383422c80bf06e2024435586ad1c4e2d946f4820f137e27a41108a0482d705ac21541fd86962dda0b5c16b020a116408583710d56198c32b86ad1c9e2d941788de91ada0acc16b8b2082d705ac21541fb869607ea0b5c1051bfa4d9437b84652602384a082c1ef253204140fe810b034a1ab413c8347056e096c15680911ada041c0c99286820b10ac085832d0122017c0fe81ef04fa4a8c0618719106e1d643978e0d1c9e042c1b880910d561ab417888f102d600440828227045e08cc1188d471a2636fc5b28057019a02aa216d2d91be510ae0f79298865b0654727427d856e07f408583710d561ab46f4827d1c9d0ade0858e0c83fb042c0f78e26821b1c1403e410b83de0dc435586630cae1ab4085845901821174230845b1b3a355438481fd021a0adc8ed8e4d1bca0cb498042b788ba116c1b886ab0d5a37847258e6b041e0adc9b5432d85ae35a417882b3164109f610782b6821b1aac950410b83de1ad435b863308560694356810b04f20d1c0868b65058a2842086c1ef021a09f44b781fc84fb06943568279068e0ab4048805f08f211dc6f08e73041e09740cb80c3251a3812086ce1f08ee4c840fe832d1bed042e21581ef06e2024402f86ab0d421ab4216827d16ca4a8c23c847308ee3a346498e6b1ce6392c70280c305e21c645d08ba3106e178c2f586d70e5e1d643d5931902d6103c086810b26ed09f690e842b085a09f40f7809100be11a46ec820f04ba37f40de8bad0c4e034406592c7045e08cc6804469885610b430881ef06e2024402f86ab0d421ab412f80c30e2e1c6441a88370e0a1cbc3ac846905e22e845d186f102d60fcc008810d0216089c11a823109da2e7c2be86810b4e1ff43ff8849107a1fc440f85910c962e74644859d192113b62da8bad1bc111a6215842d04be09f4702846900d616d41f183f307c20de4700427d86e2024402f847908ee3a346f08e4b04d2083c06187170e3620d441287690e920a1c13e82ad245e3812216c61103de0dc4048805f0d561a843568e191c3e32340ca91db08ee388c9908df72672374493f81bd17422e8c5d680c30bd62e7c38c8681106e169c39787ff02d6) (q (ReplayFast.packedGroup 6 0x7ec72783711c96088c2b28065085b030c38e88150fca1522082c09f020a39f470482f1085a179c73f442d8cae19840fd84c8820b3a3404f826f24f618b436a80fd00d20414026926e820b10b407a845b020910b674284691c19041635a86b90ae24d343568105085a3a4c70982f10bd206ec47e92f3045910b635a86b90ae21aac27a84690c36385a113c6b50d7215c435680651c0a39cc73782f10aca23ca0fdc4772641041635586ad1b4a371417884f50859027e0828d95013e361c93f8d830d761ad41b18d871afa020c3318657044e102c16b81fa844f0254079818f00c6030c38e88150f161c5c41a876906964d7c9418d81011232ac03380830d5a0884119832919de07cc07c870916f50416113809f1c9a4a646ec871f02091ce6033804d010d1c7e23c80891986019c92e80db0192189c3848baa820b062c0488e1901e6018c12e8e5508ca030c38e88150fca13d40828e4e8bd70f8c24542278d6a027c11392fc892702243568cdf196e17a41789314881b1ae435586b50d5a38ac27a85711c4e15945e98b9b0632317a113c195044e036c06e86270b42124c6f28e09081a35a2249c22701ba036c31380c901aa027c35d86630cae1ad41b182d7092617ac178870901121ab46598cbb194e0d2c1598b1a8bd749fc2f544938cc6195c16b84928e1301242a7c5cf010d089e04f82271c120bc471186bb0d721aac35a83630696153c37bc6ab0d5a2ddc5c086b90d6a39f42a0856f16f11bce7048e230d761adc3568d0e8de3093c05745918e3a030a0fec6bb0d6e1ab412988d905e233f40fe84f5146e34620fec6ab0d5a07f2276c0890d561ab465b8cbb252a0bc40fe4227844e3734178809f1ba21aec35c86ab0d6a1ab41b1834b16ee13d42a78dee844f027c276927f0d761ae435586b506c616442a780f900c60654048861905e206f436b8719106e1d6411386ef845e49ca36bc6d71c4e3a14079934e8daf116c07a80c28c331ad435c85710d5637dc7098e0d069613d42b28bd28b231ad435d809f06c61ae435586b708a6153c35c86ab0d6a1ab42b8861905e2164427a8b9b03622dda30cc6b50d7215c46fb8cf91c263834217834b0aca2efa276c089196e0bc435c86ab0d6a13b42a7c4792615027e04f810b88f609ec716409f813e153c08580891986032406a86d71755153e04f86630cae18b46d1854f1bca0b5c6b482b31c1237940318e7f0122062435682f1037a2ca459286190c2607fc3a687e708424bfa2a7c09f0cc6195c16b862d0216153c06480d509261b5e02484ee8dab022466f929519b61ce465b446989ea1ce4234461b8db2159462f440d8566041c1348063037a10322f5ce0d1b9a356422d80f509e5124e35c86b708a62364178849326660acc99a459182fa3462276c6b50d7215c404486ab0d5a4a5466d842d19a5124e35586ad164a2c842048b1e821718b42498e4d1932042c2f48dfc8217195c6ec862d1932392c2d1865f0b8a1ab408544938cae18b432f85c50cc61ab42498de51cfe4b2416b8d6905664a245914493813e18b46d186570cbe171495992ad0122062435586630d5a0b5c2f584ed0b2237346f482f10bd203d42498ba08b230acc5f1859089db1ab427682f11cc1153e0448cb705e2153a2f5d2b3012237cc6bb8e890566041c2f2c0f5250d169607e854b804a007c277c3fd010d0d0695b80a2813f027c316921d08f5027e93d86b90d561ad4316847b09de09f404f8e4d193217a41a0930b034b0f2c690854a813f198c32b82d7034a1ab4178809f1bca35a473f8063037a041c1598b29164a184c206c73b03fd027e17886630cae0b5c0d286ab0d5a153c07e809f068210345d081790bd20acc6f9440d85e2153c07e809f0d56488c206434188ea0d02206c4f526820acc6f7409f85e21aac35688d511ae2c84592840b02f217a420681071be606f4279813b0e52205437c875d002e089c01b809f045e02ac68e45918d5a0acc6b38d7702f249422a7c0890d5a32cc653926119bd13be316847b0cc6195c16b81a51bfa38246e68d591c2e0acc23384ed09e6022465b80fd00ce1ae435b8e0d01d633e402484ef089a0fec04344ef8092025c07e80ac89db385c64586ab0cbe195c35086ad1c0a17142768b2316b62dbc5b682ef09ee13bc36a85e50bba1c0a2a5ce550d721aac35a85711c9e159462d44699d261ae435a857108d23a2223dd3610105042e085816717510d0623d83cb068239344758e7c86831ad435c857108b206941a08e551bde3a4c742854b00c603d4249d33f03810d0635584f5068211a464c85650bd2316a234c6ab0d5a36aa216c5651735108607a8e7886e303d4727432d811203d466942b581ea38320d2c1a504ca098c6ec41a5a55237f20bac4f5020b15942a440898112164497d4089834a48d40d28089065a10b42c8842106e21aac8ed8089020a017c6be8d8f1b06083c12e82b502ea11ac2d1921e8843069491a808908420694216c6ad04ea0d1c16281051b0910861968420884b4c3c6f692e68843069421092350d5a02240d28259068604146be825d16e2360a210c59106e204146c18d951afa108422d8d968843083c0828d95012a02240d2805f0d5a030c38d84691b02209413c8749258a0d1a1b8c089034a198c32b86ad1c210da622c84632642392a044c1050112) (ReplayFast.packedGroup 6 0x12407c825f0926209423490928927024c07c875b0dde08a2234c06300ce1c9c15a92491fc910960de809304be0bc4116875b104a1c9c02480f900ce499c02480f900ce1084829817b24923f4a210c19500c60acc99242af855e41e220ac10706d3018492a42af809203e403392672086041c030819521ca0bc407c825f24aa1052086c2af220244dc84c8f1f20ae041c0c9810c826b041c0c98705106a1c8c9ba410d828a03bc107806322ce04d48b4872307ee20d408642af86d20abc87690e51de241e482182f1032a041c0bd900526120144049825f045a08ac0db81bb045e077485844158126025c116822b037608bc92690b0881b10840ca80ef00be0bc4049825f264a1c8c3948727106a20544128705081a1d743c4822b04fe33da206c05f01264a6c3f3875f16be08b2157c269055e0acc819904d1d92411c048820f01de0bc40de822d0eb220dc3b5935e86ef014409342af855e3b54845903303323492157c26900c602440ca837705e206f4116875b0eb2209441b87270e921e1c9178cf7055e0d24206904d264a04f4170440d832a018c2124377832a09a41bb911886d31054206836921da4394778907920863e7412f809305e20654083823304561d6c412872700be04d4210c14922190da615983692065103620a840d082a02440ca842121da439477890431f3a097c178805f020e08cc234822a88430654048806304d2108488c904d05e206f4083847b845a11a6942875a884309a403181950122108417881bd045a1d6c41287270e9248bc212c20f1d92041c09d442184d206541bbd0471dfe083c1bb4415a20244dc84c91211e3e3edc12e8091037a083c0778233252e08a2206d0791daa422c7c2908300c609a4107808f04664afa1bbc0ef13660dd60a4912c86e3157424e851686d3024413482b3209a3b248238f73041e03bc17881bd04664a5c11643658fce1e321aec6c10d9e0d7a157d133041e3c4a111c3650d860d72061c09f0cc6195c212809f04e21ab490c86630cae030c16941e78f1e1eba0bcc04d23bd030e356809f04e20d4c1a180c901aa033c35c86630cbe1adc33080c302f201249209327010e054c0e68119006a02b41d2844c82f31ab404f827106a60d0c06483690529030e1568179013e1ab413883530686068c06492fb018602540448cb319b632dc2328263037a0a54117822904461d620bcc09f02f20dd404f8dcd04d60dc20bcc6ad013e09c41a9834301924bec0f3829502f2068c06a82af06eb17a41b8c62d244d0da635d86b704aa01348ef815312c50abe04a8d811c261194157924102a64b92157c6bb0d6e095467c804d23be039c09e925a83cf02241574179813e1ab413883530686068c06e80c925f6030c13d8095062a1aac3508d571aa232143a28d732682119414a822f1ab205e41318bd5045231945d0875b0ebe0bcc1a688250fce1e443a487ad107a07fc20a881f0d020dd41bb864a82f302546ac817904c6189c6b685a101ea079c0ff410b8cae1984085409f813e0da40d0921686d348d404f42b5820604fc09942af996e18b42f48cde844f00c41e341fd811232fa085d23503421332082c5d905c5030e03080631aad027e04f81051b2a11ec0fd8d8f08c60dbc085927b1b0e063c0fd8d8f00ca36041328d8301e6030c38d88250f420d2c13b806903fa070c921820483fb360c0fd8d8f00ca09dc6c0927b1af608c42db92b88217041408541a5838609dc0bac0690b6e0812082c1a51c9a027c93d810525320da40c58e1901e60abc0fd8e4b00ca030c38e88150fca393c5b2847902ea39520d2c6b50d7604141b1809f00d2022435681a5199e388c70486f306960bc402480f917022df437b89f11cfe184c2a78b7a8383116c2338e88834b041494c809f03f609dc08286b50d760d8c0e08195055e49ec03486b90d6e2d9406980cd08f207f430c8227081a012436b87190e3620dc412872f0eb21e8498c81a5010e08141ff81c3089a1bc20d2c1fb044e065403485a1034a0f8c04341a5834a0f3c7398e6f09ea03dc36941c1811232ec27689f1092504160828e4d013e37f43168c990bd2022466180fd00d21ae435a86b71c9e2eac024808707fe394c2ba844d1c92159c2148c36820b04141b88089199e03f404f862d1cfe38240ca8d4b04de49ec73c842108c2030c0e082b486e301846b442b581fa09bc38c871d106e20543ac878b2646186c9aa41c19c1202246678069036e06ec1028dbb009a153a082c62d013e49ec1b88105056a0bc405d8d4b04de01a435586570d5a198491f85e91742070441b88110c3e168410285a5099d041604f927b020a18b41b880fd032a352c034846905e21b54384847509de0ff42de802107c11c2635692b30186019447e85e91ce91b5617880fd04de01a438c871d106e20543ac878b0c360a54117822b264606dc0dd82050a9e01342f48dc88c370bc407e819504de01a41a4828f19ee4db4156854f003e4c7a2f3c3db099d11a66a5826f00d2385c706846708d238142d285bd040911a607e806506de030c38d88250f420f3403483e307ca021c0278e0086e306546a580890d561ab466f8cb708ce17a41788ba111fa0704111c8370e320cb406141a588c64b4a082c09f24f6195c3308e8d020a39346fe8e5509ea088c64c85e9034a1322111ce5508ca))))) (q (q (q (ReplayFast.packedGroup 6 0x62c12d809320860184083871f24b12c7e1b482288e3f1c7c0d1910f08be442a58dd297045128de1fb910a86fb0dfc1be866a9423222446c49f188c2121a3b5c0750c371c14166d27525b50436166810d06ef422c0be8fa88457012c934410d859a186c115825d059a06f41bb92bd0ed6043484c8f850696039c1198284821b08ac08682ad037a097416683770eba4d640be8fb7069623c21bbc22906ee08cc7c2474b8e96472409d4425a5da23aa1bbc22d04520bc41198fb6859b08ac08682cd06ed10360a288d886ef0ab489b908b032a44641788265037a08b43ad9291081a4132166c2cd0456043421290831dfe03bc107825d224206541569047136604f40a0900d06ee0a943c3c69105ad109611582cd021a0ab42128f1f107e415a212c1bd04ba0ab4212820f1daa0d2c17888f1045a4af43c34425837a097415688eb0e8e4af411682f11daa20fc81942d5a52204ea166c2cd211605ec80888d502a644ca166c22b04ba012407c8063021a0ab42129057224242640c98107012603cc46a8087027a0ff4099916722c6472422e8590855f0b3432e82d48457043415690792202439487682f104ca06541578f9d046608ac3ad929120861036083813a855f41e488090e521da043415682af1de2103482143298eba4d6419442afa2020abc8764197832e496a38cc05f0e310d0604783408657018c19546df8d461b7a4dfc06b238d05ae231816a8df7019437d49af831a494a265c4cb099925be049932292c703c495a48fd88be4d4247ac0951cd113ce13484f291e71a8c961489180d6481a424c6a32321211602b91d8856b063415a44ef80d613ba421c0fd248121060c69374907f0634692483d88ba36da41bc08f11e920d613192c0905b1aa4910482580ae0772411c6a31121208635191f690371aac8df48198112469203cc05f00f101d602f807480f7017c03d407780be01da03ec05f00f917d635285f48be31a942f845f38d4a17ca2f7c6a50bdd17b635285ec89fb1a9c27e44f98d4e13e22c9c66f0b2507de03181f68147023c0514229812608a21e8c06507a10f3e03283ce8823025420843cd80ca0f321eac06507a90f4e03283d283ff018c0ff41f980c607e209dc061027504de03081368273018409c413380c204ca207c095081d104e04a8412896f19c425b44b58ce212d2259c671096508b6049822c8d2f19b434b46db8d461b6a17ac6a905e913fe35384fe89f71a9c27d48178d4e464a17dc6a905f50be635482f885ef1aa417b469b8cda1a6a258c67109611b7635186dc8dc31a8c370422b812608aa2cac66f0b291636337858c8b1f19bc2c74815905a2082400c82d10011dde41687768feb20b43fa47ef907a208a3d8c83d0f611d8e41e87628e6720f439946f5904a1bd23e8c8250fa11d0e41287428f5320d496e4795906a1ea23c9c7950f251e163ca87848ecf1e543b347558f2a1d5239bc7950e6d1fb63f787ec8fbb1fbc3ee47cb8fde1f2a3dac7ef0f691cd63f787349017206c40548039036200a3d9c81b0f651fde40d87f68df3212437c4805909220123fec8490ff91e3e3c788188fd31e3c3f447c18f1e1f023f3c7e7102d0a7e40a829e8fcb20543f247d3902a1f4a39ec8150e791e6641b87988e8320dc3a046b3908a1aca41dc8430d65208e41d86b2903b21043594771907e1aca325c8230c951be640e864a853f1dc414f40178df2005a37ac6f5002d23c6178819504ca0ca2475c06316b92366083806124e1235607c804924d1207e034931e90231a24901480780ae477220ec09b083902ce04b80b2815f025c057420380d2080a20fc09b083d108e04d8422840f01a4103420580d20812104c06904110c163568304897b19dc25e45138d56144a28ac6ab0a29145e35585168a231aac28843e180d60f82042c0670109022e033808a815b025c05640ab812e02aa058c0970161167e33a859e898719dc26144bf8cee12fa25dc6770975130633b84c0810f019c043469f8ce61a7a185c6ad06150c0e35683028f5f02648c54173813205ca0b8c09902e105de04c81768a331aac28c40c38806030a3d5c08925bd1e8602691ae8f3b022466f478d8112336a3c5c08919ad1e260448cd28ed30224667475f8112332a3acc089198d1d360448cba8e93022465b4745811232ca39dc089195d1cbe0448ca68e53022464f4727811232aa391c08919851c7e033845901c209e4888846122151c7630586d08e3705f475147198ace0fdc741471782a24432384c0ef25951bde374856a8de70c4412746f18c1e093a377c3fd2146117484f46d782fa05ec7af447b84be11ea2a7c17b202911ee079834b05010436086847b220244dc84c912120ae153c36ac17d1f6d153e84c810703260244369804901f2019c933854e8da703e4377454f837a0974031930c89db082c141447b89da422c8769119209a02440ca82f1020e018c13481bd056611ea276c42509da153c30dd0830c3305f47d1454f8a9e40cc2d2c17d1ee5153e0de809304be153c7c280e904660d2c1148759106e1dac142454f856606640de809304be0bc41168759106e1e1c1a58cf689db41e4234c17d1f39109603380f900920abc2129083208e499c07c825f08421c8c41a876901e60d2c4d79272884b109423490328927012407c806724cd11a61598199037a) (q (ReplayFast.packedGroup 6 0x5ec80b914716bf019c5af4b65837a098c4dc822f04521d6c94884210092418c22e84ef20bd2d7e0a9884296472c8c7db4b2d832a064c82b4b259e3e0bc4116875b252210847644b2385e208b47b9875b163f4a442104469937202ac0288bd4821b41e4234800101f60434778805f20f202448728993216206ec0c580ed02f6401402880ab045e18b4888910b04ce118497a496988c21ea238fc53b0da1043683c810d08d11bbe1a286d38542474a086c00120f2043487b43338666038234ec1a30269169624a8778882b159c242437786d60f32086c0671086054c0bd9004800300040869132859b16841f0410d8002043488e42c786fa0f1209ac27923750436000909302fa000484980011f660b1c000810d1e2604d40a8915a826b414c8ad820f01e604d45d1807c821b124c0009053058e1b4c0c5825d037a10541144001821a0ddc08682c700c60974079800121063e1404981bd046608a43ad92bd25c240cc0c6933d059a3b541078039028a01d2166cf8503023f9402581530dde4822000c0010c3205f410780f31ee6041c0a28b231f260b3401f8fb90b3a077c117871e859b0514596807480031864000817d1ee605f40a38fc280030b342d2806304ba06f4105869d000a062c38d800104662c7a000c03703163f0436b815324120ff47e180011f75201e29d84bc8d3b03cc0be8ea31f263dcc7e0804d03160244083869d2412054c36b469d87fe0ff47dc93491f750b360be8ea30dae054c4b442c7a0f21a74872410d97c60434876908b22323c2416682c7227d1c6601981e2859b051482642c781da062c8268263037a041c166820d21820b1c90a803f227616740ef822f163d186e0e381e2859b041c1668705058e01f21b4d1c9002d0b1e1fb9140821b2f8c08682c721ca3bfc031825d041e03bc823883f055a0da489544258c3634b21b4d047028a420c0c98091012e10941b480cb01920d141a48719225910960a287a90e0a01f41fb912c86d3318c22e806b2249092e12582490da10d563bd8838858f322c0de8be30ed204341aa820b041e3b946668ed500a6062c0bd8eb71d92041c1b4813d058d0da6764805304b60da4592822886ab10940718c8b037a2f8c08683551b22364c76a88071fca0144819814516462db48388b25845e2d92403c1bd04b60c540a587090e0a49ac3ab81f7045208b411a829905ee1dec0c1883886ab109407180c90196322c12d810d06aa2c9409e8b230e3e08bc5b8880700ea01f401f83f722e62d7c86e4b718e3e08bc59190db20c6077c2ce9171007e04d403a4b2d965a1c12592c0e3037a2e7c642814516fa40f45b8822f164932165cf8b230e3e08bc02880c901962c9481e883f055a32120f2c1e518b700cc1e14b9f992225a258dc7a90e421c143d38c8e900f1c1462d870c884b322c0de806304b62f8c08688070416083c7728ed51e6e014c0c580f70849201e64581bd17c603cc58d8ed5173e3f940288806991b0fdc03e4b9f837a096c0a5870916461c14838875700a62e7a58dcc8b06aa2c6c0288053191a32460a581451fa5323e03c800907993236591817b1fed322e34e907897c72f8c84588d502a605ec8084be397c6420c46a8153190f05ec8064c6388be318c0d1912e98c7116423080e104f244c25f1c04901f2024c12d8be320f2428c03181bd01ee021c819818d0da608a495e933d08ba0ff484f4be384b6024c02480f900ce025c086869d00c606f407988d502a62e7c5c0c18b257a318c99e471f81e62dc21aac18b0d3a04345f1805106aa032c06480f91d92041c643813d0e3e04f47648b81045e08c47728347068a0c34644d1e103b9321e0288ec9190a1c7c0a38f38990b0d1c1a2830d23a63196154812686ab1a745f1818b18ca0d5409e8ec9020e01445ce8b81837a096c58f4425812e32121aac10d0d3a2f8c63280f3199a1da412d8b811dca01440de80ab06aa08bc156842504513216049871725fe4d1c5cf471788b2117c22e84611e763cbc79e81a300d61c5a632c05118bf054c9344be398be2f8c5ea813d037a096c0248b9f03161d6c948817b04a23f4a631c17b08b2408422f8461204640940d1871698bf03e45ea471f855a1c7c7644c5b8ede4bc45d64be391aa2f560bd8eb6975b06f49358757067b07dc11682ad05d60cf258dc0ef037a201e12d80ab045e2c6a1aac053164a02b44038131049609248e9853b06aa1b425d5c1c703c92ea69708078974b0de41f04ba387ee45625cfcb9d04512c8e077825b04622c8a212c4250eb52e7611780aa9737064c128c10725b5093612886cd04992e060de8b7d84b608c458d4b7b86f20fe41e24b798f6e12125bbc27906892dc60de8b6d84b62c6a590d1c10b251c7e475922511b11c5e13c80e08d3b0434590871f1de21c5c234871f1de2084485880f304b6014c34e822f02f640145b2c82503be00bc09791e701652d762ce83c496b70d24171469da086041c8868b5b0e0a1a7400382290eb64a444204a3787f226fa34eca3700ed0b1e4228807024e1664089866b058e1a741724b2196423bc4079904316ba44325afc59d03bd2d760a28b5b0e0a28dc03e4b5b820e2cb693a884096530de41e24b2580a204c409380b3005e479c0f2435586aa0cfa591c1bb007a08a45ca80749643043438fc469012e03e446a813d01e6) (ReplayFast.packedGroup 6 0x34662bc858e9a271ff43f84d0f8af24912428c7ed10a1341e37386d09a0314dc3684cfd8a6e12ea098c10f02e104ae098801d025533e616f869e99ef0e041f04cef8e6e061a675c7f510110f2630286d0877f0efc01083c899bf1b8c3684cdb8f9620ea66bc533092e12f25d6c5f91759334e3e287f30b1a19142584ccf8a560e7421f4ccb892e1302663c31905f1330e1db84c08be320e440285f0997f1a442694cbb892a12fa65bc6e90ae932ce40e880b0be532be24a84bc99570edc2cf4ca78d220b42651c53f0a25327e18a8304992f1a442664c958a8213f2649c67b0d2932464148694991f1bac3684c8b8b06160401a4c87893a144a642c28926f1318e18786d09647147c5914c5f90561a625eac80b10392eb604a809316492e7e98d869496e31f644158694964b15ec2f94b23892213fa58fc01d03b925a636686cf089923ae29a85168c9716a4401864a9087015405647af921638f41bd91b28ebb015c0f142b7879e0adc03c475b8cea078a38dc03f07d20f3c38bc2b700ed1b5e02480ac8c33008c0b945738ab215b624e85108927183c22a44258a161eba1bac5730d8215b218fc0fd04a3013c8d6410d83320acc09940b9893a14c42a88510814703ac02184370145000600080b9021a411c12883751dfd0946841813d00ce210c30c410d8172043412880f120c605248c14251821a02e409e800101ea094479b80671085043605c810d02a2051483241958b1219aa086c10d017200040ca831f1da9108612386d0863f3c4c79b831f1e3e2dc40c5871b06a609c413181bd00c6024c04b871716450c7e76481bd04c60bc4116875d26b20acc0d488f0832b000405c831f027a065218fc31f1fca04fc819431f89261b5a115c385070619aa0cac0fd045505e629c844c817305e405c81951dfe03c4895419581720c7c00040b982f203b40bc80b901ea428a05cc179021a000405c81948747125425d425181ce03d47e040b9817203d48ac40b984e206f405b80b901c60d4c14a822f04521d6c94880f504a2418a0cac001021a05e40ca83a3017205f421243a3974603d479b4195821a05e405c81bd032a0bc4116875b252210841d14425837a10940de8b24884b3ecc4dc822f04521d6c8a38b1f20a50e8e0bd8fd2832b05ec80b4179821a00040bc83a3032a44748418619208e041c0c9835304e24c9c21290b6832b05e4841810d074600040ca820d216e264c30c4195a10644840ca826925ee411a2a7c1b91a5a1bfc0fb43a382f2000477f831fa23a420c5d18c8682f3043403180010126098c0bc831f0746153c7c28039214623ac03b87050c5a40cc854818d12d1153e1d182710a9e0834838909306a64c9a2a7c3a3212609c41318353264e41c4696854f0e0a06245d6454f84e2098c04980631a5a1c143d48bad18be068c85343a38316098c0de80630746153c0be8fb297030fe41f0454f970203242a7835304e2024c97f9347045a0bac1a14b8186a609c40498295045e08a495e933d0a9f05f43168fc108c23f12234c45f0f510e8e13183a30e0a06f43ab8229045e11a42a78b7d81f649da234c3a30e0a098c0de8757045208bc07d827106a60a521d1c2711a5a0e8c1a98993218d0e8e07d8263037a024c0319327052a08bc316822921b62e0486f431f88d2426418f819920650c7e0bc84690002043418f83a3213123ae85183f721490e8e631820d20e23e1401c8263037a23ac03b87050e0e1d5c3cc8229045e06040508fe500ae20940ef802f0b161674097909d094e0e8a475cc63041a41c413181bd20660acc5be8229045e077c2ce909d07ea429218fd099190a2f5418f87051a5a2e7a18fc263037a49ac3ab88eb063e08b2642d09917aa318e13192f720652f8e1ac86d097ab08345cfc99320e126ce1fb80770dab1c3c3e0848a88d305e40868469041a00044d986d5021a098c0de82f1045a1d6c948842125c200040bc8469041a26cc7b9803900ee41941fb906293672e7c13181bd05e208b43ad9291084226ca596c6310da126ce4c9903c88d30004086817904c606f44d9905705e208b43ad92e11a5a01d481e803908d126ce596826313660acc36a8263165a26cc1598107084a2e7e4c990ce88d3264c7b94179821a00040bc84691daa40cc0c680fd00ce09c413181bd0126018c5cf8295045e08a495e933d08b2317c85381a317aa2f8a62fc45f21452f8e7f280e1012e06047c24bd5a1262e8e07e8b5e973f0d4c849446988d203f45b8c0fb0e3511a62348b711d912e0695e846126792dc6789871b06a6064c1388263037a024c0318b7116472c8c99e4b71812e1c5c79b446982fa11a47d986d716bf012c62f446996be062c13181bd08d208bc114875b252209448294b5f84e2098c0de806306a62d7c14a822f0452025c033809317010cf613181bd0126018c95892ff25da4d1c19e4b23852a4af4117822882f300040bc80fd01f61c6c76a4179821a000459190991daa40cc5b88f8502f206047f2417985662dc47c2818f173e41c40bc815321252e7e13181bd046e08a45bec75b252204e25b8c263037a26e411782290eb64a44819806305660ad47f28b5f21252c8e0be8b2296db14743b84b6584e60a520f7c46103dd2c8e000810d04c606f45928263037a2c8c0c58263037a024c03189b9045e08a495e933d16ca))) (q (ReplayFast.packedGroup 6 0x1aa46ce86b306aa0c543b3835d1231226644288610556239c29c8531124224f444c48e78a36239c29a893702ce252414c85fd1ca9239e155891b0142025c04c8fa11c723df243cc7cb09612186442866d0d520aac04c852911d221e46f688df0d6621ac39b88e102ce1254430908711b7088447348618a521394270886111b61de446e80a1030e250e08d815890f323a444282ab10f1249e29f88f290f319b429486a912aa18043598785053219fc2af892710d6250c49e82f71b92138443c49438c020a641108d9d06aa059c4a149278d52180435987671072026c04c892f044215ec6ce83550df20c540b3848f124e23ac28b891506bb0d74050827b047d255633f85290abe19b43548097013225543f788290d2a138443c822120fa28de0be8fa090f3025c04c8dcd122221ac24a893d0ef221e47be49558136025c2fb86030bfa28dc4aa892f0a760edc22a48e991d222126fec7ef10521a6a474c4d70a5219b43548dfd1bda1fbc41486950cf623a26fec66d0d521a644148dfd0fdd37be7ee817d1ead226604d809701323df4849842f21290aae15588989bd3181c7294daf8cfe35fe336931c913322644424b5f812e38224acc09704a609343068e0491330c4404b828f1c450aae15588988bcf1a342f348bb8a6e32ba43dc7e725fd21e6050892090e705f47a742ab812e026445d82ab10e6256470b8def10d614ec43d887902ce02847bc4959805608bc00d81dd12b203440158203012e35fc5af8daf02fa3e5a6d7c097041a05f474d4b5f818a2d7c70b4d7f818a006c04c9073041a3b442ea808699df09ec3194873855608bc015801b03c221cc4acc0991c9e41a243fc66d06422122155c8bb0556233c068802b0406088443f83530a361aa433688e71bd2256408d8def0a76248430180a119de1aca4acc097013238d46d7487f844222ec15588cf01a200ac101822f003638e472b8e4903c22094473887f1afe07cc2e389589c7308846f4c51b0d5219b4473893d0cfe14cc29885351b9a24843018b9e917708bc726801b0056077445d8e391c8e1bac6f4860510e6393a723c221119124660b389189c7322ec117801b005638e41108e471cae07747244e47845e025c00d802b01320d6c6f486070c0a248443f81e11c8e255271cc8bb01a200ac101822f0136025c04c8f79205a41cc8418e3920d208f483d835b06a637a483f8607210a0acc21788dc9177025c04c83591cb622ec7258e57812e026411b82311ef522ee1a781671176395c70b4e5b869e0d64117801b0056077472481671c9e22ec72bc2f11b5d22ee6f788ab90d622aa439c87303a222ea72ac22106a9394e04d809708a5385e70b817d1c2e025c0bd8f529c9f025c0be8f8a9bd3026c04c86d10ca637a428b88ab012e02640b38ced0302348a726c0d1019e026c1a3809e9c8f02840e88f74946f17f44904951881217b242fc49109650aae015802905560b7c42f80290036049c069802d112b19cc24a8caf0d1232ec26786b9146d21ae04d80990a66391a42fc2df10be21ac44a48a78172238242fc85f023e229a435c89900520b7c00d812710d60344015820305be217c062801b24d203440678099068e39344a88fd09c9b026472782b31c9a250a727ceb302924062726c1671fb125467e682f11f8d21ae16f8de10052006c093853110d6034406783471c9a2542435c0d1019e06ac1a3886b1c9b0c846d74e4b9ef208f483d4e49812e02647ba9069046641aa723c4970a2d38e600d802b03b938d66bf82b31f8e06047b44e2d807201d2715c53f09f5389e3718dc49aff025c04c8fd903023dda1aac6a901320bec6bf83548eb71d6c12a4e238c12094a70fc80b0f01386640e87f70b19385e04b80991ef206047ed4e13901617ba708c8e70642257a4a1c94306422382706c57f0cd5382612a8e05803600ac0f14bd597aa17ba49ec1671279380635487ee9bfb22142fe88c89b3b1aa46ce4daf812e02646d5cdab1b5d37ce33f8df29bf71df43ba4dc9862a37226fbc701057937ce15e86950e031c044194def8052006c0974ded8bfa239a6f4c029003619dc0974de58a8213ea6f0c09b0132376624e85169ba300e403b932f106d373649784d71291372604c9097223e0bc48a54dc58d121a7a6dfc18102f63e1a6ddc311051e0d9a6dbccdb09611b9e34486e70d3d36be7ef81811efd36ae0bd817d1eb136962ff931c9b4709bc6cb4d9f892a12ec26684cf08ea2e02533c6a30bfa184c5334d9d8bfa088441c877b05e9366e049825b25fd365e0e1820497030de45c04d9588ce0dbc2d183d49b27168c1e94d918a6a321a0eac20d037207526c7c1490271362e34086dc908f211c4134d87a3321a5a6c2c57b0b25360e0708d818132474a6bec42f08523d6a38bc717079935ee7b181491e9535de170869e858301ac26842b9857218fc1604d7387ee0fcc82e4d7180ae04b26b6c5e9082135a613882949acf0c0419f4d618206041c7a64d5f80c249625cacb95260935660de93049aaf016c6aac59d03c5354602d80349a9f1614347866a851b0a34188860f014e094a6a5c59f0c1618340594d4781be0334102801f010d33de2378cf69a87063494981389a7f0c541814d3d81f602ba69cc32f05420c0a694c3210d32463c8fa4d2584e20d1a690c7c3231a1b6a68ec5370ae9) (q (ReplayFast.packedGroup 6 0x19c7888f1707d63c5278fc30f02e13c2624a8cfc9e0715440b94ef7804e006433b86750789340e68187488187030c3b44ea59e6e10c4752485f8a3e217a772cee521c13ae629d83a29d533aa44574e8380d601a48848e83220d3ad675c806b00ce3ad480e83f7203d3bc67f1817d1eb93bbe107887c9dcb083443e4eb99d720fbc76cc3ed204d3ae60338eb900ce3aea75cc3eb1d713b3e3d192af23924ac400592da9d53157c7348ecf1d52019c1a78f3e9daf15ec2fc858e9dab199432c84ce991f0c446474ea9869e3aa41f78e4d1cd2232a754ce691d523b3e27088ca9d530d3c035917a9d271bac46f4e918a7632ba726c69b1c9a20c273ec3e922a12d76013801916b913ce0c0817b1f050d3e27983f71d220d3a1e4c6750791393e0a28fd49987112421048e5892a14ec66144838cf61b6a1a7c4f307e60fdc1a7847f09060f8c73488e49b2b091c14a4d0b856609a46a148e580d6009c00c916d1a160f1447283c29a1701ac83080692212167486c820d1a5a1c1493a8841001626bc131912891cb39bc1db88758d1a176a279c567069e019c0358f32869f120c240847f07d60fb41a786eb0c5621d427988e500d2019c77a48e5893a13ac03388e50a1a3d1c6858f3891cb035c06a806b00ce3d2426985a30d221a341a28e4f11c9342e1b78d951a16103a708c31923f513ce241847f07d60fb41a786c10dd618ac43a8c8701aa035c03480671d9a3bd47308ed70d2213cc1a28f2290eb036406a806900ce0174013855d1dee3b3c7a4826b10ea3b6404881930e421e9c71e8d951e7521d606c80d50aba019c0348ef71e92168c03588751c9e384426986910d1a2392708c06b00d2196c33286690b8a0b5c47248758046035403380691dee3d242d1826b01b2035c01383451e060ab40de89210e8e384471e8f3a869f0f941f683eb00ce0d3c796485986de103a30cc19324b5166e06a8618869f009c00c83e310b20f142ce85c70cea0f042cd83ed07d63aa406c80d500d2019c7498ecd1dea3c5c7748e610aba1a4429a86d1069e3c8c15988e510ea39f4105862d1e150d3e06b80d5069d21661f1859b07da0fac23f848300ce3a4c78b806900ce3bd476686771d52036406b80d500460064730855d0d22335c29986d1024e04f442c8f23069f0d3c1a2485980ba0acc13488591a853aa606c80d500ce1aac2ae878c9d2f3a5c74a817d1d513a5e0c0817b1d2d166e01380190c0e166c1e142b79d863c4200ac015000e0ada768c427078d0e8601f807707421e6438343698c020da2764c51d0dbd3b0e1f683f322993b06382926307993ade30686d09d2701ac0338f4507da4602748c06b07da05148304e8d8ba60f1238dc36b0e353a262ec88a09d0b01ac03480671dde42bc10890ea9d0701ac034806707d60fdc7774e7f841608347854e7d80d6019c7a385a31e6539ee91682829cc3036406a806b1cc2157273cc20f029e3fba73acec102863aba739c6891cdf01ac735c495099d39a616080d901aa01ac2ae86891cc312742674e5b9e2e051c7614e57827e3b0a72ac14502963f3a3a5c74b03fd393e0338ecf05663c92726c7ed0a5215a2725c31d104239261a6879310a5391e0818d5e9c73083c10690bc9c6b00940f14e178ba6078a3adc6c90eb5384659792bd0bd223d411684eb05d625c2704c70b0f460fb41e6800900ed37b6348822a8df71bec0fc4de98cca19a40e64dcd861e0c126e4c36b07ce0f326cec1b904d607e25d4cba90f7534e602480f9010928de0108027005a00cc8c484be92bf47141f0495588ee0f824a4c5bd1b2d24f61bd841c8a17142c4b84937a402080a3d6c4110c3e1f9c3d6493580c2066c97f492f803e049a493c50d234d248613181fe923714d420c8572923303e4043491584521d8447dc78f0c3d21ee43d861e91f319ac2398389083d23b640e880b0bd91f6e40587da91d30c3469c48e79306047c57348e380d2081401580e091c320a43f9858c91bf1ab418686d091bb125446dc6910cd522162ff888491af1bb48e748ab80964822453c399113315ec2c64887893a144467b84d2910b0e5c2c644ab8c8a12ac2c9443b8af217fc2c6843b0f6a1fe243bc6030142218640e87b3088113e628e854109f1089e00e822690af18040e8827f0481192e02a80b2880f438c87b85e921fd087633684e10a522e7a046c2ab011a221c46b80d1003600ac1018877043a07cc47d85c711f207840e8903b11ae034406782b3068e431210ec8870136025c00d802b21c63e6487b8233046e43a4856862f03c2167422890f921e610a4476408d811a0874467436983a216521aac1f30c9508ee0158202843b0aac373408d8556026c44288610476238c1aa88a711be14b46f688570cda1aa404b808d0132059c35988390e6e1f54591835d11ba02842038f791ed2061c10e8121023a0da415a435d8a7237a21aac86b11c2059c04c88db20f908ee155888506aa22ac33680d1012e00ac04c852302ce0a64354907d1efa40bc11d86b30f0a0bdc159820320e90d5644282ab06ba19b444c835511ce14bc6f4891491cf0a646ce832112690d5611085fd0532025c2968a3706a92266497888505560d7404d8097013214b46f489210c0602847be893d0a2a257c708892686bb0aac442886111ce14c429c8899053219b411085fd0a36) (ReplayFast.packedGroup 6 0x142e0d0850a8ca316c43284919809224627c2c2df0dcd10960d08424802b168c00a4f838c8a13fa7bfc5131ee319a48e94f3b8d961afc2b549418d461a9c4a04f2590561a5a78fc1c304053c5e2a8856a9e23125c67e4f0b83a2180468c4f0384de082277bc1d10c02085468c87518fe61d42777c02f003a078a772c3c51d220f0a769c2c3040d3b2e3658607195e0efa763c1c3040d3ad600783cc9d5320c48fe4e8d81de005237dc88900ed11ee118847a802b005437d4e8588f23a0e0d1855c924306f44904e6980ae04ba6c2c39d1b09268629189a09c9b1a44169450b822e142a09ac06701f204d26cac3f726591b5e07c86d69b1b125c2894d65834204c26acc0eb08c20d025cac66b06fa2d762c38034907f19ec41f4b2d8dd618ca207c36d0852103a4a5c5b512a924c601081268ca31964328865f0cca4804494c26f0409238602a80aa90fb0fc421b804301d611741b58dc90f3e4abc3cc87bb073e1364242486986d611740518715255e0f32433c5ff0b19219633e857911c21a5a063c5790d2e20a43f98bd90d5e1632013c0c7004e21941f783ed20cd21960338ecd07d63b2a42dc53b0981215628f8491096120fe8ff86da8e13046c45d459b8a1a05ca269c64d09a5112e0c6844a869f07742cf405da60a4d1c6cd402787c60174063802707da0fbc1f491751e2e32da06bc18102f63e2202ec05d004e3aa40a0811b00ce39a40ab886880bb3aa401380c707da0fa41f7811b07c601ac8ba84d10a7e035c726805c81af01ac26880d901aa166a02ec06922262d747724027818e3aa408d806700ba0fac1f38f2b069e0f8c06c80d500d6009c00c84d101ae0f042cdccd70ab90d3e063805d07ce0fac0338f2b1d52046c1f1834f1196009c00c88bb1d190d3e02e80671d52050c08d84db1176055c43240d79d2239a449484d509b6252a02ec0c700ce017422e8f3e80bb0d3c0338ea90236055c0348ef500ba0ab41598f2300ce3aa408d8157018e0f8c79f83e501ae3cb44338f171e4a15d2225c0f31abd017642a818d00ce040c02e844b251603d479f444b80d2019c77a825d04d63c2c3168f46869f04fc7544281831a07ae08192da81af157c1a740c792623aa40a580ed01aa031c0358069004600640c0817b01ae441c7de90a1015605c411782eb03d6264c86b91271a5a06e41318b9483d7008c06a817105d601ac0349107227a166c38487050eae356489340d79d52060406b8931029603b403580670ebe031c034805d00320fcc0f58d6520823dc482d80ad01561124222822f107e417c825859b012a116c384820f0e0a1c343d4876f034e0a020f5ce831d5224c41f9844b07ee060403581eb1f7d20fe3178b2c884314d422941eb81aa008c0b980d712623aa40638019015a02ac30781eb1e2214d403580670ebe0f8c41f8ef7084120fe03580670ebe3ad421041eb90fa166c0638019015a02ac30780d5004605cc29a818d02e20bac1f9814b01da01ac033875f088a143475a913922de1b44107883f0aca117c97b82ad03d6457c792885a90fb166c0638019015a02ac30780d5004605cc29a817105d601ac033875f07c6113477b86d110fa07ac230845b0c5645e243ec093012a44922cdc06b04ba098c88b41eb818e0064055822f031a040c0a580ed007601ac02e87a9267a4a2c38292bd00ea1c240f59305222d112e0bd814b01da01ac033875f018e01a402e80191b1a13cc83b90912062426c056818d08921114225909f0842025422d90890e12097491440d792623aa403580670ebe031c03480190d9a1b0c36486cf01ae15c4769817b10fa0fcc2cd84f320ee426c05680ab088a092484f909108424204837809508b640c47428263135d21f60358fbd1d8e42822cdc5510b35035e78180d71d5201ac27980d70d9e1b2436186cd126201ac033875f1d523dfc777834f10fa3a145f18d949ddf01ac0bd90a081af24c403580691d8e3b4c7de8f9b069e035c7778fa681af01a40358f9b0d9e1b2436680670ebe035c0638be310fa0a5410682431f213c0e4988ea90296046c035806722aa05541a788669da706047544ec781aa031c01180191e3e02aa6cac0d7018e3652742cf3b00d63a1410690be926324c4754434f8aca0d3a498c06b00ce3ccc49884d500ce01ac763814302360354011815702f6219c7698f0309a124c6033806b02360354011893102f605cc769493180d6335c26885511cd224a649484e112610bf606a802305fa05c278bc027003214dc78b4f7f8032009412581dc9ef719942604f738a76130a7b4c25d04c63be27a4c68d09a5108606b80c717c60a54318842097c70d6c5f144898e421f042444f45837207da79cc221230d3cbe32e84d29d533aa429f82c09e4b035c06a86ed06893c460358f111e4a0fbc1f6915c9e4b455c1fb91549d6b39b41f98e589d530f8c75a8ea91e723cbc1f683e907de3d1479291749e8b32dc754432b837a0caa797ceb51d523ce437483e300d63d141fa83f71e5e45aa7a2c06b07c645ec1f98f2f22d93cf613192ba8a9f08342a74d9f8d22367a79dc27b041e3a1279ccea91d6a0f8c03580671e763ccc79883f11e723c9a79dc06707c63cec79f83e51e723cb279dc06707c60fac1f38f2b1e731ba47974f37908e4be2797c5751e4b009c00c84b91e2f14e41e04f1180d6)))) (q (q (ReplayFast.packedGroup 6 0x24c88586a50ce22c3456c8a25116a19ec10d821f01421b7c359883b0fde1cdc3da884b030e10fc21e86dd032203d4090811d0722118492b4cefa21633bc88f9127873a15ec3528671224b1dc4890c7f510cd447e352910b19de100c88ec67115c242fc3b891198fea173c4538ac09e5f135c7df4cef956e06c42f8c6f715f908fe88586a50ce23cbc7e085f10d662b645128afd0c221d9c05086e919de08fa88bc52f15a530f62e68b0a94e30c34150832f0609295e53886010bfe295a538ca710c0630f252ac5fd0bf62952888c6e301be443e14a90a2a21b19c48864f2f9f3619c4797910d94522c2456e8603073a028441d87b5087d0d3e1c4837b069d3cbe26b86711e5d441e2cf85d507814406127857b039e466a269c4d30a524404269851b0dee2b92880c52d09a5307e29685290a5e307a876c61119dd439602980ac977b14bc5de4e178a5e3092269c30f0d5a323c2698cdf0a0e0c1c8e982a70542385c88090ed0689385e06480dd083e00840568e1704a9134e2698aeb191e134c18790ed08064392875c5f91fb543963528ab11fca2b4c57785fb103a1fdc0d88ae5214e19d4573857b11da22143098ac30b9e2ba2269cc8f21ca441c87590171602134c8535107861e323c876910121d6441c29890a71efe19540b68303068a405c65f510b8bf644262fc8ad8a20f439464786a50ce22c0c5828ad70bf63f6a872cc8f21ca0c3c8768e34a1cb0c3c64790ed21c9440606580df0512107c1298021015943b6375828f2146093c129841f00a600cc05680cb1fc64dc431350eb8cd2143c18450e5991e06c455e8abf155e17ec33d84d70d4a19c45cf50df8c262ae286ec6130fb5436e2ea8a82a19f17ec2fc8c3ea18f219c8cc8c92a183073c04e8254a17f2b6456d90b78c2623b2858c67d0d2d42be58086eb1c6942a633d905ea14f1ba42988c62a14711cc31950a1894a05bc2894da58d4619ec6d2443b890210ea830c39d19b717fc43244b799b612da81ed061162d3cbe7978fc11f7e2c3280bc38108de107a797c5fb1f8e2b62647cc8f23b60c3c81e830f191e476c80b91d30cd23cba377c1730ddd42662fc87eea07b037471e8387213240f284fc16109f942765718ae715622a1c5728aed15d62bbc2a085f9063a23ca84dc2a106760c0a84cc19f212f3cbc8e9503d9e5e0c0a80bc30f191e092c8ed817300620aa471e830301be40f2125c30f0d5a1bac147824f04a6405c223824b1c7a19540188309060642160cf8172991f323c29a809b061e106c20c8f7f02de05b41608c85210a07641274c8f8a6a1bdc6475095990a093c0e790938d4a15ec2fc8f97a382163a647cc8f1f2e424657281b115613e5e04d8419061e14d47bf8c8f20861ab466f8fe51f3605b47cb8afd115e15ec2fc8c85103a422e12787f7039e163a7cbc2c1061e026c20c86ad0a6a337c7bf816f02da323c7f28c85049e094c73484451f2e06c484350898bf23efa843cabf1f723efc55e5085990a00d405482529c6b06c455d4c8f8a6a106418786ad0136323c147828d0ca6195412782530a260c0c054816d066238d407048ed8d4a15ec2fc88eca10715fc840c68d0cd5318e3568c62935706c40d489aaa0df14ec837507f81ba0d1283ec37b099541e604d9079097541ee1bd84baa0f30dec01a810f097941de0b980dd1c79341e1888d06a0e719b43378b0aa0e313847df506f876e12ea487c027121d41ae8fe8b12a0d3127c01a4b258bf22c927c1c161164532ce1748da88fb71a0c18e86dc8c6f32143194635996618d431b85f30fb613fa659c83919661f547c150658d1e0b5a802d0051099418e4158c92a0c30c74548505f89ae2e7a82ec6a31fb5416e18a86dc9e4b19ec7928808a0af1a2426444f9892213e2811c49109f219ec8115053a3b61342826c4a10cd540f681e8344a0872aec820c1b1160140f62508cbea067184c41150318cca0462817c4a1023140b602d81e286ab19c44ea8af3161a2c1c54684910afa1a043098354a057150479b4b718cf62dc2814d1ed23f9337e3398cdea04b00840f15023a3da1a5a80ec64d0da1405e2398b2c9a0f19cc6834847908e1a522fac57d0c2617d280ac3bb2023076c2cf500590564be27f2c66d0ce22bb27f1c28f16593f7e3098fdd8b8e2bfa7edc7ef1fab20a497c4d4380c2350a659c6a519653f4e26a84d718213f3e33d919a932306ac4c84fcd804e22827e3c66f1f813f16087812e931f0c84416898f0db93f0635285f91f813f0e813856520553f062bd8cb29f7f1a8c33d8b9e9f4f3e9c7404f978ace3e5c2b191769f7b19ec33f8a949f772c2c2fc8b149f732aec7dbc5f9156d3ea635486a5154d3e9e2b28e8a86bf1bac1af45f18d4a17c27d0c2e31c7d3e7626a84d7159d3e6e35186a5162d3e5e257856320513e4e26b84d913111eb623387ac90ef14bc43b4d298d0634a2765c6051d9536560788d948eb71b143ad4e0981e238227c8c49d192d10ee1cb843a9f1703dc143416b81e205aa6c2c5f91b0904d604b8134914f17e445348dd8cee23720eac03d03a9364e2358d92992b147464a496f84ca25ba47ec0f511f923d623188f4909319b44244ed383923b4a207c45b081d3e260d0859a9b771bac6dd4f87863a20825bbc1a316ed0ad603082b489df03f4277483781ca20da40dc0891035) (q (ReplayFast.packedGroup 6 0x3e6c8864f2f803e207a10dd0df1e5e1a9408e84032242426c3038605080614b410d51218c0e181456c80a10c0e181456c852b0bee100c89787b3087e0e542e78ac8a1bf437c797cf2f0239437e352811d0c0e181420190df0806047489086a50c0e18142fb857d0bda202440587f5225e3c2c84d89cca25f19c456c852b103944863038605218f1a94863861321bf2b6c84d8b06a18f1a945708b0d213714ac8974f2f8c0e18143048403144a2874516857b073a3cbc1ce85cd0b9e28ac50d84db218d3cbe3048605144a15ec3038a1d0bee45bc2f691211011143e3fe882689a717e42fe8a24823b047429a86f71e5e174c797850f09a6175450f8f9b15d62bbc5728aed158617f433d821c9e5f047429a86f71e5d40ce0e889ce9e5f143c2018aef1e5e2bac5738ae50cde14a489d4f2f8806134c2878aef143e2bac5738ae515da3f94300852911da184c5748fbf09c22b0c24e918298bf2c1458c85252065143e08e85350dee134c62f850f1e5e426c82f4fdda23a3f7284dd09b215f174c58a509b9f3614b433884030bfa2074405911d0ba6171c588505f8ba628aa797c5d31631317e269811d0a6a143c2ea852d0cea3a4c3388f2f2066455c0d88b01158e17f462f50339f3619c45168b05162e17f426b8771105640ca797c52d0ce22afc50c8abb156a17f4797505b893a32fa6c1c6711b0540ce8fe85c7162538363488e0c9b6f19c46db4f7f8206112a6c1c52520bd143e08e84d30a1d30f60958d268a1f106404d850f14522c243008f91162e2a44341852d0ce23e6c3f7884b118a14d461e8d8315760c3474986530caa144c0b691eb0c66184482d83029b070d242b59042987b1ba485748a1a07a2aea287cf9b0806360c2878c3d213617e429686710a6a1ab420188a111da1dc43fa8f7f0b9e40cc1868cdf228140ce2e68abc9eff40cc33985d911be437c8b148a18a5a17e433885350832026c20188ed0ee2184441587f522ba173c4538aad11420c347bf816d23d618ca8aed16709ae45728b3d1fd0d322a3a84dc403187a14b433885350d5a2c345128ab70bfa0c3466f8b0b103a202c88e8b070ce2173c5648c5f89b63efa61ecc3d0bf214b4338853511da1dc44158c5f0ae2426c2e785cd0ce214b42fc87710fea45064538acea0672c643098b1098bf41ac2e791670ad62b1c62f8a8a987b14b43388b0d144a2a3418e85fd14ce1dc4583882b0b9e2b2461e8c5f89b61a62287cf9b0a5a19c437486eb0dc6143c5408fb9156a2af43b884d718bd143e2968671080645042fc88ed0ee220ac819850f223e426c0d88a8b0d32136c56391838d1a0f6c264509b836245326c1cf9b1b06426a8b9d0df157d45a62fc867111da1dc43fa88e9157e184c55c85cf114e2ab284dc5350806426c8b485f90a5a19c48b8c8ed0ee21fd48b99170a30306c40d48980a2e7173c3389093114e45cc0e889caa2e728ac2ec8a1aa2e345bc8b88613162217644538acaa2e32c4c78589dca2df49e451651698bf214b4338853511da1dc43fa906b0d1e459c2b588a7158e0f6c24e84c8a2cf19c429685f90ee21fd485485cf22c7229c568506b8bf241ac8aec56b229b2c143098afea0d719c429687711056135c83590a98a5a19c4797509b8a5a19c42018b0d144a17f440e880b223a2c1c61e86930ad645326c1cf9b0a5a19c437486eb0dc6360c55f8fb9157a42a455a4d838dc61ba429686710a6a428420c841b0136100c8a685f911da1dc43fa90330a1e1b0c15083030672426c2fc86e90d7a1ab40d88b05115e184c6c18aff0d1e19ac2c38035014a115c8adc38d1131455e0d88a22a29b14b48a0c671161a2c2c5128afd0cf617f482f51378d0a19bc98e411d823a445e2969116823b0474575811d09a6100c89b85c70ba62bbc89fc6a519de2ba47f29110a26f04742699136a27b18443195137880644dc5778ae715da19bc89dc8ed0c26173457451398d4a35fa7edc66d1fb544de33685070d4a2b4c5778ae70af623b43b886130fea2ba4898c8850b9e2b0a897c39d0bf619c441d87711f821ed43fa843f046e361208ec4d3023a19c42018f9b15ba28a430180a1221a20ec3da843f072a44b62ea8acca2232074405911ca0671b043618f7e94ab033488845078bf2295208ec67109a604741a7841f206644b43678507060e174c2e3831514562c645338b10a25b033433a8e93221e44443749129957a447e0d88b02a06733bc3528671080640cc41d881d0f6a202c2e385d5223e44747df90bf89b62b2a819ca2d217e1b3c298850714460c1c2e384d7062a40cc513434f806600841a7510f81be0334887511f88062b84050843f072a175456850bf945a33bc33a86a50ce2405c35684030fde2074414880b217e321c28782ff223a420c513511d8afa184c2f650bf8d5a3dfc368850f0dd2288c26b8699197e2852677c5fd0bf6287211fc315221619c4677821b073a08fa677cb0d1616289453385cd160d08fe2bd86a52249047608e84d322161a94201823f087b15ec88586a50ce21dc43fa843d116b0e74433443d95c22b7c2e690be847f19c42018b0b15b22894050883b0f6a10fc1ca85d915910476201811d0a62442c1c88671161a3cbc57e411d89a6100c11f8cef0dd60c3446f8f7f0caa05841818315023a442c1c8d1270437442c352911c823b) (ReplayFast.packedGroup 6 0x1fc440285ed229a1a345ca510b83a2274a843c6f7217d1cd641d80a10e6a1ed486f506ba0d6134c00b84970a66144c885910d0ef22ab484386f71569421e33684e1210d443633685330d4a1dc43fa81b10be214cc24b915b0975442e269866d02c21a9420186f710761cd43da910d03622abc8858a18a21b288c56b910b8142437e21f8187071a046c26050a795b2028451250958a522c0a835d06b0c12005c33b90a7225141ae83580170a66125c28990950d62106404d85290c1219dc853830f02da22bc58290df15f9425683580170a66125c289816d2129440615083390605425620c8609061e026c84a889b1f722afc55b90df990a19ec88050958c1219dc3368419214e0c3c04d81b1115e425457e50c78a5e14a461c4c338a5230ca5dfc5290a5e2efa619c52f186530ee294852f187541ae30480170cee429c89480170cee1824853909d20e619ec33b8609214e42fc885906aa17f14a42978ad6a16f14bc56c50a98a66125c84fc05b00ae130284ecabf03622c1282fc5410fb2213464a8c9fa3f6058464f411d8c0a0d3a00bc017023a2baa125c31d2345047612585d30496173400b811d15c6148c5738ae90cde100c85b8aee989331242908c28984317ec2fc8c20872719cc35682a10d1619aa125c017023a100c1c9905f0cea18147498fe3049614e42e38ae315de287c5728ae90bfa427a7f1c6051216108c2398fe3069d42262fe87ee8497181c125505fa13a0e4c00b811d08062b8c7f28aed15de2b9c2fc829f15ca14742a0905f15d2173c56184e1211142761c98017023a100c48584732139427e2a0905ea13b426c3528aed15de2b9c88590dea13718247f14f259e4a447284bc5fb20bd1fae3f58c92a0d71a9498e506385420c2a6c3c5f91b0e2262647c68d0b890e4e64786e9002e04748318ae70c0a0e4c1aa5063991e1ba4468801715de04747f28ae323b6100c2118ad3070e148485b8f4915d1323e08e801715c62b9428e840315de15048318605212e323c50f85fd20d5425e2018ad30bf641ae2e3905f15d1418e00b8ae5023a2b8c577854115da19ec28e8fe50d4a100c57385f90dbe427441d831505421f7484f830aa0bf447491e843ca05318043f74fc195ee2c245148b15161e2a443538601226d3e0e1cc889910f321e43fc43558c0a0d5262fd1c11131005e08e91db002e1b34303890b08460e1c01880dd02e6425a21dc5d90875171610185c488772c245808add161e10ec5664c3189aa0e6425843938cea1ba41878c630a720e4a381c51f0a5630c2377c05b078910f630986810db50e460e8919a802f04742018017087a1bbc1a784230b8e174c1c8829f0baa2c5c57b8b1516022c3c7ce902909f10e461a78e3d0722443a377c017023a10f4296867108062bdc7cd8b17161228a484d860110721f5427c9131160110f6296811d061e323c1c9c90b0846037c06e847300623f8c10d43918dd2410a1aac34f221e38f214fc6eb11a108fe26b8b6083a7047c4c540178a5a047400b81d3191e0a7c11f86a50ce2100c8b8423f823a005c0e9852d191e0a7c3528671080620e43ea88052276174c11f429f8bfa417c269423f8b8e2c6488e8b1083a714b4201890b08460374239803102e6074c1868fe3060e0d3c11f41d38a5a100c0e9858b0879074e4858423225e0d3c52a8b0a802f14b408e8403002e0d24375830d053e323c0e983550af61a9433888ed22d21dc441c87f50faa229c1c8867b0dde173c1c98ac51f06474a377c6710d4a1dc4415915d22ce14e426b914c872319c441c87d515f62a542488b230cfe1c0c0b0829723a50d5608e8017053e14b464781d30d4a19c42018771107220ac3ea88052276171c2ea83551926447485f435596262b4426d91fc83a7100c2fe84d3145a19d4749853903a6288c3ec84d720c50a7e18686a50a5a476c201890b0846037c06e8473006600c41c48fe302e633bc1a788e923a6080c14b865d0b8a0e441aa40178d4a14b4338811d05d6100c37785f90af6317c64787710fea229c00b81650cf60e4c14f85cf15590a7e296867110721f5414f90a90b9e2b1c468c5390ad50a7e36186e9053d0e4e3388297102a12442e78ac4853f474c0b08b23043f06c457841d3944213e451141658b9e2b4200bc52d0bf21a943388839100a1f54476916f002e447457a84f915fe14e4374906a802f14b43388fc1043e17e435288390faa1dc43fa80930af62bec4688b1309222c8c33e91370e0605948498899053e074c1c9801698bf17e42c586a50a5a19c4201890b0846037c06e803104360c3c89388ed0ee2287488c90c6843705cc10d46ef8d4a14b4338811d08061bbc647910d10721f54402913b069e38f488785c70dd2317c88e8af509f22bfa62fc34f1c7a443c374869318bd44ee5798b0d09f22bf4898c5390ded44362fe84d314320d3c71e910f0dd2455a377c6a50a5a19c48ed84031216108c06f80dd00620e1c377912f069e4432897c90b01ba108c0188173061e242c06e80df22420d14183512185420c22886c839100a2c3488e8f49160d1bbe0b98cef061e086e3778306823b04743048607043618142fb84031f362b4c5758aef15ce14bc86f8aed0c0a2b9c3378aeb080644ea86fc57b0cde2b4c2978693227e1dc43fa913084370474201821b0c0e1814304909b8a5a))) (q (ReplayFast.packedGroup 6 0x2d5a5a8cb5117722f3c26a8bdc96a32d4426d84d71769306e60d8c5909aa31da82cc4db09ae3032791cf2320b1487618c82f49e4705047914f07a1d238e47834b27863a0c64593521b8222044c3355219893e0e2a90bc29918df07cc8f24c49941607cc63749a58d2e4be47ce47afa00a120a199c33106651c0e3818c48882f46e43d784172379266e4d284db09be266a4d2cbf909ce269290ac39918bd44fe248851f227d481e570852115f5480e06580c9068917b62bd85eca3ff11cc6ee51f784e20d128f6c6a30d4a315a8f3c31d069947661ce91d8a06740cc50f513fa27e20e28c5d18b048133e63728cf8a3bb3c2c8c58856a3b30e645f751d5872e0da28e7c57d0bdd471e375836296bb1a3433585858b0a2d720f2c05b03c9471632484faa37f1f0439f4c9f9052209c3eb918d193e13ea1c8c57b0bf20e42423c67b108d46ee02d8baaa35b181c22b51ab8c0217e453d405d837a096c02e51a5a476100c5924ddd813637728cec2a923a5466699e8b2f081d464e3038cdea32315ec2f7469f85ba1a7a62fc6a518bd462e3b387faa2fb07444b247d987321f62709c81d0af6384a7c1c1f30b511f663ec907a94af13547c145078a0e295a8bbc2e11b89424e33790929b0b1a9433891c11b0945c626684cf08ea15728b4c0510259459e2718bfaa2c71374563515d8cda3efa8adc4711215453624f866aa283100c1c6844ca27f1f5427d47d98fb21f1c42a513b858a0c0a89bc27f1c9544be3f7884b0db5449e35186a5190144663f7884b0dc14286238841e9c931a943f74c2585b2329a52fc6111659293e52786030bf6297a527cc250bfa293a677ccef1c9228a283dc491102d41c600f80330781383631e8db69bcb19d47064c3789223792529cc370bf617f45294c37986e180c5354ea98f963aa2821d043133941ae26b84db09be26625aac67f0cfa2d52821c4d909ba302a626cc4d09c22ff27e0cb6309aa2d025a8cb51178d3e7633e8b1297632ec45678b0309aa2bb25d8cbb11f3a13845614bb1958e136c5724b5189c22ec24d3cb5109b62ce24cec9ad133a13544d34f41991e0c0a79dca770b3d2dbe33d867f0cfa2dba739c6a70d4a2bda724c60315b934fe04c8306991f0a9c1548034988b160c0e64a7d94fa17ec2fe8a5a94fb29f43018c448e6b184c69f8d8a8937126c2fd85fd14b1126e53d8603188510ee72486dc8713182c2cf435586f6108a1a7c01720d61cd42f88403069e2bdc580851d093610ec2f8834f15ba126c58485ff0e6a242c2398c8f21362c0457b84230712005c58b866d157619ec2a0851d0d5a1b7c1aa903c8937323c30485f1069e2b74580873515ee108c1bd8389121603348ed85d50b3e2b3439c849b162d323e2f88b010e6a2bdc28e834f0846100c08e8c8f08772c542e6843a991f17c439a834f08460474019890b01be2c041c4847323b6005c3498af70a3a1a1c6478fc094ab1a8c33d890f8bfe35fa24dc4810a8245dc8be83e91e810d3e39a85f1002e14ec52a834f15ee2c545808b0920e6243c514849b1e75243e28e86010b4a2b342708fbf162d0d3e39a80170a760edc1a7849b09750d3e842834e8e6b005c29986f7002e1cd424b8e730e6a005c24b87790b9a449a39ac0170a66125c28981610be219dc201890f20863a4c2fb86090c0a2b7485f8a2920e63e6c39a50438be2410a82bc60918c5243e2f88017092e14cc2898779121e106404d91191602415c222907b14522c5c5848b1520e62b34300852920e141ee303816d061e32141295057a21a005a343c6ad06a917c62f880170d0e476c52a8423070e415a52ac6770c0e14ec52a8e3d070e41ea343c017092e17c43438e73a02e415a52ac6e31d26318c52a4687802e17c424b85330a2619dc37186ad0c0e1b4417f8779214244341dc84970cee026c739912f0d0e2e52897c497224f33dc82b4f3b9e7612ea829c68f0b0e19aa79dd085076e3cea62ec5290a4631722f8c5f120a537f63368dfca1d714a42918af0a10b19dc303853b1d2541de2408568893719a424d9077210a0c225cfc66d173d429e33686a521d541de3348499093641dc185506b8a6e1bda79dc30f0c0e0dec2228e3d04aa037c06e8eef04350d5615088dc869f14ec3038355076e0d3c36184571c7a037c06680dd0156007410d45f18d4a005c33b8403092e14cc28981610be23a4c2fb86090c0a181c79d907315be28ac29787349e7717c479d8017092e14cc28986771d26181c30286090bee0584352840320d6429c00b86770a663a4c30486050c0e100c35284970a2605842fb8f3b20d619ec25d838d1b0d429e3048a2d0cda424c0e889dca0d719b4853906b15b1437e8cc8694a0d7207435987b30e6e437a79dc0170a6619dc74986071e7642fa7eec37b187701641e145f1802e14cc2f8906a986b14a45ee45f18be2005c7ee9119002e14cc37b84030b8e30ec358852f0a523c9461a4fdd9fba17c400b9119876e443624b853309753f7600b85330dee19b42f8910d1fba1a942018839100a2afc88e910f8b8e2ae27eec6a51072201420181b11fba2c12886c5fb210f2abc83cc1b115ad17c600b85f10a6641ae37b91288be341ac00b8533210e1ac429485f1002e125c29984bb07721bdc24b853309760e342bd8513214219dc356809b080622bc83c82a71132) (q (ReplayFast.packedGroup 6 0x744511471980b61c641e24fd38c9a194c91b86c70d7a15d47e9531d8cea077c36486c51f2724643d08252993f193432984ce895b133c254c6c90d8a0ff4277891904a50bbe36386bd0ae9031e36386bd018e0bbc26f84e50aea19dc57242ef823e4c72063c0c70ce62622063c6750caa1b24339867712fa3e4c4c18981095e12a425684db12f2262c99c867b0a7e15444bf85cf130a4be479b80c71052327c3eb897505de13ea99cc6c70d7a15aa99ac3f507ee397a999c25d03f14cc654c816715891e5e9318796a65b11141e353258af23862991c0f125114c862138226a63f0d3c2884c5f8bf2317a7e9c6730cee2ec2603cc071fa62fda594c6750cee2ca298ec6730cee2bb2452c04511493e2e07b8f8aa6331a0c351832114c13e0e3428f82a62f043c7c453158d52468a989c1d11dad0e1e1c385091c794c464758cd39aca1442648ccd319214ba677383ef21ad316e00f8c5a81670144059504da5d232ba380d04d00690356190867f01aa1c0497c430583420c12918c49d246103560f980d4a61f1aec35b824f1a054c3602f80ef04b61642985c49526131a4426753058cee1aac29986d0a603150424152fd8a6205ca97dc6cb0d9e094a057c049015d4bc6721837b013d4bbe24a8c96a1bf229c26d90dea5d722ec29b92e980b212ea973c32105320bd28ebc23d01d2475a7bec1811ef93dde0c0817b1eed00562358014a5cb063c07a8720a51f1a140f9928ea5c719c429687ee9f0305ec0c08f809fb33f647a84fe99ec605f47f44fe182fa3f827ecc17d1fb13df60bd8f7ca5bf2a340e88a14922317a4488423b8476038282ac03d00ed396e72d8151028a415296ec209040a0b2490052d9805e049a96bc02d07851d760e3875ca5ab016409352d388e2143449e52cf88e224f2966c54902024b2e2758172a59316c433552c782161c9a962c03900ed4b0e2018510a57f007495f52c185320bda915c1a102e13e2e130922b1f154afe01883c2a577012c09652b9892a133295bc6511b46167a20ac3eb08290afe0308063057d4ad630486f2a56709dc10452ab81de39ec03c52a988b6121a36dc67d0c261b6a952c47108394a8e19b8222909f200c42752a18c22426a94fc4a1099d0ca629187ee85db19b4297905c837f0bb40df83292609422e2bd908aa38f0c4414791c6a53b016c7d547838f0613ea709c66f1c254a6e3048e929d1b097474650cfa19e31ec2ff8c42973b2e744b7461580be185294cd201040d4a5e2de8b8083d7066c0f5529588ba37226c6c46306de0f3266dc19b027522961b583e7114712bc1cf485d8a66363237dc0ef00f112ce07682b500761bea160c70b00ed0426171815c81b3042408184b281ab0a6415d40198d12232c00c868d01b2035445f82c10aba44341c68fcd0b4a0ecc4518cdb116d006634488af00ce008c00c88cb114a135c94a885d025a393a94ac06700460064949c12f02ad4a3e14c831705754a362fc87f31a32073c1274e0988ba38227c5c2611f150a0609f82808bdb17e42f651918bf2464280ac60f202922662fc88989957182c6554135834604d272ac5311ca91a7e34586e50d3d031e33780c69a17018c685528b80c24a2a767c6ed1a39065e04881969cf301847674451841a39e2227c4510d96113a944c3f3007e01da38bc1451c120fb48e488410026001438b528581221862814c66f205121462b4885123e912de33884b6a4ff14843b8527d8a82208293cc04f2411115604b809b08a949ce04c809b0a2d49c6267926f99021332826d0432099499e64b8669194d02be07c80aea4c30c6454c4b5786f2410a4d3c9a716ad488e9118be4a4b343c41068f0ca29b160c85c4eb18d22453272bcf070c6539562a88c8690df395472b8eb08e531d344378728a4930edc22b511b8d522aaa883c63f23e942e630291069f57026c924430583460c127d2c6ab24b13e567ca911b1f5608dc8614f959f2a08c411e8fa49f2b3e5411990b8a4bb0c6417b4d038e9a027c681873aa4b703140688294a4b3410c46dc49d11b5495e1b88514a4ab047420f524d81be4932929c2e72295494613f8218844b036c1124b659e0e2d92926c0cd052921be43782330e9125c60cf8970963f00bc58f524986f600d28b9d1731712136c5cb517389ae45ca923c53f1e6d4906912827925a1441e00f8033220d393e9208e4f1d75491696d800b0f51490e1478256a48304fc0a58ecca47f3c1c596523d851e093a82cd059145548d62f482289c87390c04f5231870e10724d3c9a709c22d02917ce4d194e489e13a8204a44b09e43134c8188ea0f8253fcc8114fd488e5d7831716e5488620d844c9eff02542338f7e96832cd459c84d7168137de33d8df71925487e4fc8a0109aa282a80cc9f9141612044ff4f239e4640625bfc68f208619aa593cb2716fd38e618c8b1c8f5b17a43d64a678ce2299a626cc4d1dbe38e4856517389c22e128b3c1a309a1280e5018855140d299e18c8a66a0b32aa41108b14990332041108baea09b1a4482650438546410a783c0cb019a189a626cc4d1e0d410e1528034933309dc10249979332265c2728bf49333137c26b89989f830ba40fe4b7f96fe0c84598499da08626748b38c4a98b345cc55d4c4d8422082c7754c1b8d221284152866a979f306c82c8c4c976b055c1744b579f82) (ReplayFast.packedGroup 6 0x1d0409e82e91c751d060ea80b70cee08bc37f812f0042016468880e51ba2109c50846ff9a8a060468841d5804a19d4339822f07c618b42ed85a10dfe3a1c0ea8de70b7a39b41f78e8083ab08346ce87470e82075237fc6730cea0f8c2ed862d004a0a3c07883f707da1bfc41b8cb3027a0ba471f4cb38ce619d42ed8d2d1bd616f4738483787ee0fcc1f186750cee08bc3838713106e109c1df8e628dff16846598d1b1a1204f42de8cf5041a34b437f8d9c99db33640a78e3e996719cc1748cfe9423284473b84311cbd284636386770ca6005e20f90a10846037400b81710a2523663398cb28f5b0db4144475b80aa19d433b8a10851310a46ba85e9044f1ee45978410804b03b433a86730c12089c01283e30c5a176c14482451b6236f4594934c85130a24388cdbd07ee3702144c3e30d8e08bc9bb8e5f08ae37fc73383ed04ce39649ba85bd202e1c446ed8e5d0eae06f491a4025844e02dc33a867705120a3c11780251b7a397c993805b0f5a34443ad8ed11ba1009611380b70cee23646c480251a0a06047348d3a804b19d402d81e3004a19dc3ad83c7084e02dc147822f0f5a39a46e88ce3007601dc38787c11a2e05ec6764d1791fa121c68b8dc388b2068408c4d898cee36c467881811a4e343602c812e91b3089c33a8677048a36c402a88d914230dec99648d9844e09146d88055051e284405b86771b72236403b803b025e349a46cc45b0e1e1f046ca8dc0844f0a3c01f8227048a36f41f98a1100ee4b8438787bb11b235d46dc48d9848a36f405b86770f8223f46e1847111b2242c054812f1f12349c0bd8d7891b3143446c8d78942319cc50848d98cee05ec693841d80a204ba113c28f007e0e3405b86c70cee182422b82271a2233c41f987ad0eb601dc38787c111fa345c46c84791aea343420e850d19da05ec7348ce29aeb10a495448d99a361184850848708523432113c0b70cea19cc147822f11b20f8c1f983e90bb618b47438e6d0b42382c1339017044e39da46cc03f0ce623646de80a30e2a4b8403b8a11827a32ca46cc03f0cee1eb403b870703021c4c73480a31a891eb633b813d029635c466c422786da10c43d641198cea1b243048b5f190902de33a8673051e3bbc08c80b7021e4dfc17482e3027a0ab41138dc11aa635e446c872d23921f043858dbd01da19d433b83f70ace4dcc990848c844f046407686770cea35d4113801d00620f14339828f26fe0ba41f1842705c60ab409e81190202284482a87050e1e49d43e081371ad6159c2464d7582320a3c339937f05c60ab405b82e9027a043c0768a111aea36246b188d923921c2c99a90549aeb0a3c339937f05c60ab4174813d0232040450883f520aa1c1438792750f8204dc3168d6b1aea11846ca4a11851e19cc9bf82e3055a0ba409e80b7021e04646cc93811ade284482a537f816e0464036867702ba04aa05bc28f0ce602dc174937f1c7d02de09e937f023201b433a8eef02020a3c6e0803d1f420ab40ad8d6f016e04cc8e4870b270201dc0788e80a7030464018801d0cea19dc1f183c51cc6153e1f98e80816f0ab405e80b70332153c72882c51bd53e863398fa0a6ff0464036828f018e055c66cc67305d234d24d9c0f11365046600e811909de327a654c0c71a55046608c8cd0850333540638ca082330a3c148801d26fe333465282ad0cea3bbc656813d020200c4339867702320f8c1e285db0c5a06340998cc50b42337439583e5247233242de8cb104d606e40ff4119851e33341568291003a4dfc09e81010232043c6528ca9032604cc39687c10501333633982e319790a0614080f5091a159c66a42818062007433a86771999046607a86751dde32b4148801d006219dc140862d19ba118408c87b9090e333621383c7198a10dc0568c9c8233337401886550ca608bc95e8cb504ce06ec11485e9199a46f428681188503328466c88fd0f764a44140537fa4d24de29becda304a94dee1748ca6a6f319cc1748cbc8eb700cc010875a9653015459453778d8e19d433b83bf00b6114c1bd83c4a6eb115c6828e59202e20dc2178e5ca6e703c482a92891b614dbe6af8e7926db004c1e643098612067c181536b8342140c9194851864221429b4c55d24ae03829b3c11502e138e618e8e38a59f013c043450181fa022a221c4430a024b3a840c49521014d8e30593629ef3088404d8097013202847d18f790812059c4804fe981ae3fa29b2c0290036049a9b1c53b076e11529b0c3b30745495e35580d3019e026c04c9256a6bf09949455121846e08cc7f74ef9861a3602476c66f11d93bc618c8a6088830284220487390e63f5a76ed2af1b193a761508d809d37026489044f389e63bc274cce9b1dba3a641188e9c9dbb08cc11b8edc9db74abc1e74e9b9d363b6c11e8ef8a6bb127428c4cdf8c12337a9adc12302b53dee29d83b71ef632aa9acc6a50bf614bc3f74b978a5214b45cb522b8062128c475922b0a214d5e2948bc697a714a42918bd2a02318341de9010a6a709549a8c0fb01594d3e29487ee9c3b19d433b8e1b16f63872140c0c7050235ba997d32f106d4d269a48aeca69b0fb46da534b8caa1b2436280971b02094c0465349873a2b7a9a2c3d9099d4d0e07880ef1c493f4e13b8632818f031c08d8fd302ad4d0658589db03a228aa99fc9d315fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d223dce950312070c7a7803d1d1611ec7ac819f1e963584076876a88f73d4c74a81c31d163d3c01e80ed00ea1c343b7847b18a93a2e7a7821118a9350e1568f5304ce024c06d820303863d3c00f8209031203246a180870a960f8c7ae846b1cb34dbc720c0f51ec1350e74a89af08d639025d4ce9501da3d640c480db00be350c1568f1f04123d3c7a985bd0b6e3d747b3846b1ab24b845d490549a873a540768f5901b6339c6718e591e9e08447aa862d1ece09b47438f5d0b7a08147a98b4901263d942368d429d0f09b42358d431ccf024c7a94e599d2a03b406d81c31292365c7ae85a10b6e3d9c235871b1aae3d6a206c40d1e99391607886149c8316f47ae4e378b4246c270ac4ad0f821cb26e4c45d0f764abc6e44dff88ba3d8262ac62d1ea91d2e13c894b08ee00b4070401183320184159800d25624a1c976801103fd0036005800d0e95305e60b8c7309aa31524dac21113690a0e12d8231050537e60dd8263041a07e26f7c889254d374622f933a9b3b01347a7820b1eaa03f4031804f1eb600844a58f6704d63d847a5818d011604f47b180f51b3a0fc42b384611ebe11bc67b868d250a3d346e18485084e249c91884cc9b871eec3db92912489367622d809501ea0ff412880871eb635f4010894b1ece351c7a8806304d63d8c7a5856707e206348d44d4787fa16f46a383e09b33006c04d80c51ebe021c7b083fd1a9a3d726c6c06701fa03826c4c18f04be1ea26acc09304ca4ac26a8c37d1aa1353668480f51dba35063dd84ad1ec534de3168f669a6b096c7a94d2f9a12363495792b11a5b066c7a54d239eaa084407b8261050608c47a94d1b88c23d9a2a5c54b019a0ff401985bd07c1345e07880789a2303dc2454d0987d63d8a276c23109d9204e5e48f5101ee204c95787e708d6019468285a11b2e3d4c13a8ca91b3534161f6846b07a533fe7978086922b099c48a438788e20e1a67ac2c51ead0cae049832a9793168c23580f71ec612b41f58bc90f7533c607b826b041e00561f68014906b082c118883499db06347a54ce981fe063c34e8f5899b33d2c6bd92f699533d64652c1991e9532761a58f5897934abc1e94ba987de3d8a4d1c3f9129526764ce8f2d07da45d24cec3e507d23cfa15ac6a50569265e4ce899720d6139c27089a294b718042ff8a5a97473df46f74b9da21628225cccbc906322e625a4c4c5098e4802593cb27244528466de8db1086e33c24f8c49d09990c261878308906f117c4d947578eae08dc1188f6e8eaf3dac11990388e8f135c55a46ffa086329a254c96b023e287a15ac6a70d522e82081c103204210c47b04103886e10a47af40b781e22ea46ba40258066072c85c83c6802f005c05b8677051e00941568ccd03aa040a08cc55b234d040e1478673004a0ab41718d35018e3e82012c0b7051e040c08c82b50cee4aec01242b58206046405b867702b20756025812e8233005c147815d26f1040e0ea80b70c9a1b243398653051e1824174810302ae04649be85bd099d046633b841c82072e8c0ea828f0ce60b8c0818d1f031a0b1469b82e9027a01a405b864d0ca60a4430484cd099e04e423a872502324af40d08d2302fa338c02484a91a5e06dc5ce4103974619cc14782e9027a075417182c500d208bc0638d6f0eae39440c68103056a091448c87250e5a383c6e083e3257a1f040dd896f1b323a0407a88fd0e82370c74541d5802e07546588deb1ba62e8c65440258ce60ba401241d583aa327a256c45d0ace0fac24541d583aa005c339828f095a0ba409e86ff194a327404780e719a218b466e826b0e8d1bfe0ea84ad17461bfa3adc02107c11bfe3ab86ff0eb6031c68f475b80c608bc0c680c719c618b418f84ef1a9a34ec01b826b086e35623abcd1503023522256c0170d8e193432a8291051e18241698ccd19fe060469a804b010e38fc65b83fb1c76115c7188567086e2d22254c06b012e1b1c024891907f600d41c0844d0dad07560ea80170c9a195414782d3095233320eac4ad0c5a075400b8673051e0ba43ab84a98952327a3abc13d194a32d4668809301ea1d1e2308d428953012425444ad8c5a005c326865319ba012425641d584c609ac70a4017851e19cc00b82e903aa01b405b8677083a055a3a0c09326bd1c4e23089b2802f075405b8677051e005c8b4802599b2031c71f401781da00940ea8df90376017c09e8017041a374c31680691c76391423087130e0a415494483e307da1d04718471384ce024c11787570f5208a40c481910bd2046472084711c6d005e09e80ed004a075401e80b7052201d438787c1002e109c3898e310eb638dc71d845b090e0f8c1f68741965238ca389c62d1c7639141f989f0802f1b1c33b8653108602b471880211c760fcc00b8d751c6d0756012803d051e07543a080f10e8e01dc38292750e2633fc33982e3055a32cc67447138e8203c40ea8025007a1d1c03b87070e2602dc1178dd10146109c2178a11051e1d1c0ea822f0e8203c4012803d00ee1c1c38980a30e0a49d405b86730cee0b8c1568181106e04bc02c8d631967063409c48378e8e0754117874101e237442178427004a00f403b87070e26028c05b86c70cee194c69d88371a81284636386770ca638c471b883786f6005a3a3c28f0ce604f41748677025633b23a0c673051e) (q (ReplayFast.packedGroup 6 0x8c7aa8f611af602ee0799289252e3d6a011c02f004609bc2e0407183ee3a5409991c90e161cac91c83e302ea04ec0388f550176008a0fbc1330e5a1f041f183fb1ec23d6c7b1856707a60f547aa802307a2346a038c3f91af601c47b0413b841e13bc00381f682673d2c0c68132826f3d2c0808d7b026d04ce7a581010275008e7a5806102ea040401182711eb23d4c0cc809305aa390495840239e9605d40808031004600a40058ce719c603846c680e31d2a05140c681332516472404880030e163d3403b8115022e170a2e0c5911ece170410248f187fa0f822e1c3e3137d09462df85c30cd505d64448259005e080c44481751ece09b4128417591120964017817491133d441318f52906f0f8c2b0845f0f8234423b5c561106d1c9602f856108be03d43d487b712c60f4c21391a709d610b2389cce719c62d247b28f631ece3d4c133809308c203d4019801f0e260f8494b83fd1eb63a5402f8f4b1af6066c9149288844f11847af810307a617a41b682268e273d9c7a98267012603d4066846f07b23d7c2f486fd010e3a5237ec56108c2017c1fb8c0901723064600848b0a8e1bf230cc1911ba116462308f608a3306640a285191bde152e07a810d821a01da28cc19900c203d40018009000a00f40998f4f0e5a4a446d187a70b4220f47ae85c11ece118413692b089eb018c7a980930e0a32a43d444ef841e1bea23dcf5d07c63d8c6e488fc88d73d6c7ae836b08ba019404d83e301ea002c238862d1ece100407e8d8d13da09c47a88f531eb2168c0c78edb1ab10f563f487a71eb60f5494a8f5c87ab0f8c2b380f507aa3d9422f819108571214213840d8706469a1eacf5b0ace0ff41ea8e951ece00fc0a8871287ab0f8c2b380f508ee01ac13d83fd0b6a2e0474a80ff1eb60544944870b0e1e1cf43e083d3013633a434e8c9d03690f4e07a8f5f0206116c24243d188ee002c1398d8d003613ba1e7c14700c602540c8845f0ace03d4005825d0e4218646af87e9259a3d321c1c4eb0a910dde1a9834486cb03b40a8807680f71d3c93587a70e0a0f3c004807a859334b41f680f508d6019413380930b221c848e487a705920d942d18f511e060ab47a5936d19b50d96049826708d6019407a842a8593019407a87210f4e38da0fac2672469072673c83cc802300440dbc02109de3d5469a80f307023d7c04a83791eb63d84227810308b63d8c2b383f1090a24343db8ced0f51004664080110b7a3d4208cc00b04b209840e4401188ea3d2c2628c810b42019c0058ce719c63d8408c80f50b5e16d44df8f6704d64a1400881b71e9a3d646ce80990602021c5bf920e839336347aa41b7990216847a5818d01ea06261958f5282333d84230894b1ecd002e08c8e9500160f8c7b080c91ec64b3c1f88f5a8233002c7b0810d87ee3d8a038d2891eb5002e7b180711ea23d84005845f1eca068c7ac8f4b034235840e48f5d08b63d7c07a8567028e043439687c1091a109c08c400b9ec206240058f59033e068c7a58d611eca1e8c96d872d0f8223f2005cf6101ea002c7a580711ea23d84042c0f504d20042005c5a103923d740058e9507fa07247ae8f6100e23d4406e80c907c233dc010837907063d7c2278085012a35f409e8f4b1a163d640cf81a31e9a14647b284f517d1002e00580711ea209a40fa81f11eb235ec1b281b6801716840e48f5d01ba002c5c08f5a801735ec7b080711ea2018c0c4803f25120b2438281f324ea1ea400581331e9508e61f2837683933d2c7b18f6101ea38540a380711ea232cc0e4823886e704f40454365911201f2164cd7b00e23d440318189249602447a6819f19b23d6211cc2b31eb107260c4819f03923d2a0dbc19f081a3d2a0bfc45f1ec101c60388f4b036e3d9c0bf8e95047235ec6a1417f9e961e8c0bf425199ea3d620bfc17f055a06dc7b38f4b0192036c1648f5d04a21684102803307a50b2606d854b056316f410242399e9601c40c480db1d2a35ec0768f631b1e4724385807d00ea0fbc01e8f5d12923d3a0dbc76b0192007c11c81b724d108e674a8f4b028a11ea0e4cd6125b506de0bf8ce719c6056416182c9036e08ac6a341b782b204f47a5817f055a32cc395836509a205fc16182c5055a01c40d08f4d1eb23d4c18582f111e206c42ab89ea82ff01c40c480c901b6339c6708ce519c608241018f1f0b42007c0db81cb0392152c7a98f4f24d2021c7ae813d07c63d2c1ea81a303423d647a68d6106160bc496d89df0e4a1cb40bf90810ab64af43d389e713d225bc1e8849104720dcc15843d581b6080c2a584d080e33d2c5d483d51d2a35ec0384ba98192036c101801f175204f49348d7b1d292ea606d82090b7a036c10485b71eba036c101801f019201c40438f53012606247b3846b04ce0f8c72c43d587aa16842db85bd1ece3d7412887a3828e3d8a128c0c904a23d6c1568f6108d60dac07a83e51d0e0f3c7ac87a3033e068c8e48d6119b63d921eac0c901b60814104801f00660ab4934813d07a709446a38f631eb63d747b08cb323964a52038c0db00e208247a58f57058a2ea2038cf4b0b6e3d9c2de8f5d08d63a5403880db0406070c7a78f5707a6173417143d39d2a3d5c1088f5506a62ea2038cf5d1ece16840c482ad02721cb43d383d307aa01c400780132516099c7a9476b81b6) (ReplayFast.packedGroup 6 0x2ec7b241e180220f2c2004189807a084403c870d0ede0a0a0b4c0111d2a08447a781c31aad04ee6528614816f3d8400a80111d2a002c6738ce3016e3d7422e813b0b4216dc2dd85b11ece09840b4818904223d3c7ab88131b663c7c3118f5905863d2c36c866b03323d940b58f5f08e214246ee418981e6004474a82c1006e002401f803d107a3d6c7a787a50b3a070c3b78d5d03c105a60088e950e0a498c682413b816e3d7400a827b00223a540058d971e9e00f410882c10e1a1dbc69181ff11c502de2de81f70b7a002c23b88e2802b004474a8f55002a02dc7a885bd031102de7b08f55002a01ac0058169016e118422d8f671ebe09cc04d80e0816f3d5469b8f5502763d4c1318f6101ea004474a805f0476024c95892ed124205a400a806b001602dc7af809b01c209c47ac82b31e9502de7aa813b1ea6098c7b080f500223a5402f80b7047705a47a981bd1eae3d5400a806b0276002c05f8ca904e20d4c070862d052a026c7b3822f1ebe17a448a41699ea6098c0088e951ec203d47aa80150276017c22c847508de11dc7b28f5f1ece34b405bc5e9012621ea011c03f07e602da00acf531eba04ec7b082c9002a3d441218f4a802b0b247ae813b00223a547b080151ebe21b43cf8b2f05aa002c034826f0476008c4f688e91ece026413385e911ea3d340b5816912010b2600a8f5f1eba004474a8f6107da0b5400582c91ea209bc471802313da173c4888f66859304ec0088e9510da1e7c95e81bd04c605ac3168f67195207d41389354848711740088e9501ea017c7ab83531eb232a41598d5925da248200ac2d50016026c4f68f511eba004474a862d1ece3d841358015041a3d3c317863119ce338c7a982c91eca0dcc368824303be29dc2ce845721410dce0088e951ea60b247b2845d01ea04ec2218f5b1af61c6a16acf5d0276004474a862d1ece3d8416a8f5f08e23d941648f5285ab004474a80f510da4abc6a0401580223a5407a8014858b482c12a42c187da345a09dc13b1ec107261fb85610daa345a09dc0f50c5a3d9c09d8f510b463d742d081c919ee3d7c04a826b00223a547a985e9044e3d6c1bc8c811eca1bf47b1422788ce0fcc3d641c987c604ec7a8862d1ece09ac1fc8f611eb60724005806b1ea6004474a803f1ec203d47b1813b1ea21184113809b01c209c46bd84f500ed089e7b08567044d072623a846f1eca3d7c04a81b787f23d6c7b183e300223a5469687248277168400881891d2904669008204802304647b380111eba0ff40db894a802300447aa8d351ec203d47a58f6308ba06340a383eb0276003c9b7411980223d5469a8f6101ea3d2c0c6806108c204647ae8f63028e370c256413b828e0fac16041199cce0ff47a581191eca04ec7b141199ec203d42308f4b00c200447aa8d35031a1c843f486111eae04647a885650912109c0e4840d1ebd07260088f551ec23d2c1e78f6282333d846738ce30b7a351c7698713070a3ac410340119b3204640088f6682333d8400583d1058a3d746a68f5e80230c7c7ad80fd1b323d841bb808706e600847b1856707e204647ae80111a8e0dd416a41199ec23d8c1f8846101ea3d2c0c683cb1a9a0dac0e4811909a10dde18f8f5b1ec20ff47ae847b1a9a3d942358f5e82333d7c238811885ab27d46ce8f50858b11cc1398d8c858306340e442b19eba3d4412e806501ea11645e48f6708e611e47af8f65012a34ba0ffcf6708e63d7c23c8f651a120dbc04a806501ea11647a9825b1a5a497a0fbc713056102ee0c4847519ce338c7aa8b491e9635ec05d870524ea081c10282ad04ea04e40cc8f5883133c0c7b081759eae0ab41628f4b0a323d6209bc20f01e64b846bd807c82673d6c01f83f7041e02dc7af870f0f821c1493a83f7041e001c2378cf717023d6c41b8f651e9635ec09992db1f123582099c0bf032607fc7a641039e96066466c40719ec60fbc6d98f591e9635ec0cc936e804709dc2db88e2801b0de44d14007800e3d746ff8e671c823d2c0ba8101031a008a003cf4b031a3d2c00381331ea23d5c1598f59001a3a5408180710b420ab40ba800b026e06241bb8f54831305d4079810300e216840068e95041e062209bc2711eaa3d4c079820f065504ce2de8070801b01c41ed800d006200740088087019a473425084cc820701c42da85911ecd01c67b0803100e20f841f18f4b01ea04dc7b281f71d2a35ec09980bf03263d341fc8f5b25121c3c3e08487084e249c08141ff807e03d405b84871ebe109c4934133806207dc74a8d7b01ea3d2c08092db02664724230870b1ece4a244d18f5a83ef00c403888f0826f03d4018807107c20f8c7a5806102ea066c22f87a31b8623f2099c03100e20f841f18f4b02ea04046bd92db1abe472400182c080e33d2c0ba810108b211d42378f651ebe3d840cd809501ea008e6af800d8f463d2a003cf4b02ea0404003845908ea11bc7b28f5f1ec2066c04a85e4800f3d84018807107c216847a5817501ea00347b28f6302763a5409981371af60fdc7aa872b2392008c91c870b1ea201dc00381fe8277051c00841339ec605d409b872b239235ec91c83f70e1602ec09d8f50801b03d4018807107c216842508f4b02ea04046738ce30336117c9438091001a3d347a8811504a101c609991c90e1607dc74a80711ea2))) (q (ReplayFast.packedGroup 6 0x14943f58e350c0e2c3c0c28b01162e13848fe882f0ea620a43e283e30d262cb413d89d90bb619d40d5898702ea2a4406a81f3154e085c74983f30a6a1c4a0bad20505b205d415747c9830a2c042708b0f23fa20c43f6846b15ba0f8c349813b0bb51eb60c285291601110e0c28b011186231c2d085cf0b9a2b3458a852909c2211c41f826d0fd6110c47d92e48f4b3e144c34201840207323d1c38f08211e7e1ed87658d1a125426447638cda41722b5c5370ad51d5e3078c628e4b15e47c1462f8cea3ada0c2cf9b030a2b743928acd0a5e18bc58a85d30b9a2c2458786f78cde15e42ff91c1110906160c291308c5f18bc0c286f68e57405c268462f8e4a2b3429b85390a622bac56e8af709b60e5442a87cb106218ba392c6e9030a15ac29b8aeb11a22b742ec8b150b9e1754587906116111c6e2fb860715ba14bc3b842438cee090a389c85515ed020e35686ab0216020c553816715ed1bf62ea8b0889632b341ca8b150cda3e6c43b418589622c5433686d50dd2231446487130c66061456685d516121bf457585510aaa155c57b8b17190a147c514860120b906160c284b1162a136c37e8aea830b15542ab89d909622c5437486d50e2618bc419879310521d8c3f9863304f6231446491eb190a2aec514834d062a3e6c58b903d1a622a9c38d85c7161240a40c288568e370a8435689d9161e3c2c58486750f0e329c185826f084a4b7238bc83f162d1c4e30884b1162a14fc3d78b168dfb1ba468e46d999de2e7a258c5550d1217342588aeb0a6e12541d18b81099d12c62e98b090b9a2c3c4ec85d9159a2c5c2a88af70d12155c2aa86d50a7e1ba446288c90922147c1cc86d90c221c4c4c384dd09621f243fb83690df91c4e29f8689162e176456689d90b9a2c3c2e98b090aa22bdc248851f0db218442ab85550daa1ba446288c90d3e33e45488abb226e1bf631b8a288db30e642bc86811a4212c426e89870d3e33e45488abb1f06213c7c346d58d9632da317cc93162d05a60b4917a8c5342a45d54623877e0f1402a91b88c43082c8eb46158d1a133a2f7c5f90c02290a2d4c57d0c2616a22f2c191031e211a2e1c0a10a5e1d9412045c18c064d3a2c8c53b0975153604992f487a30f443ab8f6c8a97125c2a8907d0171150e58f8e688a33082413a830285a30b4416982750231051681f81451dd514262bc88b48a07125465784bb00b20f0c1bc84ce89eb0cbc1508ca689df1aa414c8bd8890f20047c1447f8c26473a23dc2dd1b8911ce71181de856742b486282b3207511ae293907688d3117438b4467831216248f4892e88b317e490a444389c211fc2a187ea881b16dc95943d5a3f6212c3be87d7238a0bda0dbc471036d0056233801487a73cac2178f2887a302743ab9037047a41121e7cae9023e26121d4c6ed11bd0e1618b832117750dde3b886410b19044e089906886e717bc70f82f4867b0c4430493048657334c6ec42fd80a202b216ac4d7173d0b3e02692088593462c2c742c18d522e7a158c53b232509de30386e9232d090e3748d00847717e4709422d8772216a113c641233507fe360845683ef127c1ee84ce83c319ec57d41b786f638f20c4c031126105fe367836082eb0a2c1024169933a0fcc799413b892a41ba09bc60d0b3d04ce11092e6821b328c42341038a5a14a462540c18d821afc22640bb8d4e19c489f40b78cce19641674071888a0d52034c10f02e500de07a8468802b0db46b6401182ae0b82003c0071112001c06080111d2a00dc7ac825f1eaa3d840ba8014806f001c0608068800f004401b80ff000d00de01b85911a6d01a667a8f4b000e038c06580111d2a08242de8f610e2e3d7201bcf4b000e038c0088e9500be3d840a2818d1cce1ea43828037000a357a01bc00701c600440868e94802b004474a920b1e9e00f40038f4b028a3d840cc80e300be3d4c6ac92e10a95002e2b2854c800f001c7ae800b002a11d46968f64802b3d840088e95002a00dc7a8820f01e63d4c03485a11e7a49ac3828f631af63232034cf61000e3d740088e95002a00dc7a8820f01e63d8c6bd83f700fa2e04099400b9ea63d8403480071eba005401b8f5104ba004474a820f01e6017c0058093037a0cac6cd92b10b424d1c3f392e100e23d6c1bc80b719ee25541f08f5f1ece037c2f48f8b045a18841a48319067a3d6205bc0111d2a005401b8f5107c604da038c03f07e6345a034cf6102fe3d9400a80371ea2097407980111d2a083c0818f59000e3d74035846108b63d9c7af809b0d39001e7b08f53006e3d440088e95002a33c47b383cb056201a47ac80711e9609e4003800b19ce338c0c9819b1e9a3d9404c80e10c5618a417e86d10a0605ca038c0371ea2024c22e80111d2a0fb400a825d041e03cc02f8b1a80d300dc7a8809308ba004474a83ed002a097410780f300be329458d403780223a5400a80f3016e096413b8f671ea63d8401b8f5d07da06247a78461012601c47ab4037806e3d8405b8f5304ee3d9c06f801501e6004474a92970b7a3d6c67b82271ebd00de05b82771ece00547b08f53012609d47ac825901a203cc0088e9507c606247a780bb07c6118407980111d2a04ec0e1806900223a540038037007e00d47ad83a903c502ee00a80b704b23d4c7b0809301763d740b481e08177004474a85bd036e) (q (ReplayFast.packedGroup 6 0x2d448a5410d91e20c5c44388c30362043456b85511191043646186cf121a221c2e988f1003212743618f170baa214c5818bb10219243658288db15c123c618888f111f706c454048f18d9e1b0c78b8a8a910f221c4908a8c91b71544898488791e2236c44380830bf223ec2a881b115f923ee367830f190e214c55148f186223ee2429c683061e05843678869093a1b0c3668321105a1e1442988210dba14fc30885110996134431983f9048e115a46dc0830bf22c32443c8c312422b6200cc49d0d9e0c3c47d85a5003232bc47a832b0b9a33da00cc8fb1d22236c48686c30d761b24367830f11f61694434888700321a4424e88f106a2044412882d291e323c444348db91f6169446d85da921b1b0c35d86c90d9e0c3c47d85a510d2221c00c831105d1006624e8caf00324c2c195844319ed221e18882e311f61b3c188830f11b6243419f88690b4a127465784bb099611146b28911110e24862fc808292233eb40be908e921b12749888e909203127493985590ab6321247dc6c30d9e0c444618f17210d23d634484ce91e3127498448db893a1b3c1879361221a0ebc1db8caf11b60caa471c26904ca438a00cc49d24e632bc78b8877003239ba46dd0a10997127426548d1a6c2127434483a3195e0ebc19585c90996320426748c9893a1b3c28884d1099a0e0423785d52399231e18c8846918b2a8455a8e111609230e2fd8082916b1a3434485da91430064730488987f21342443ca8d15460c5c55b487b822a05da43bc123024a00d22d4c6810b5121b60c692a6895b03d425645258a4a30c2434c41b2455216e049930c90b3118c42c433d8dd60cf211cc45d047120fe07e8cfe8e53499439441798c0e05e2409c0e525891fae14792b483d7050c0f547ad85b24a8a2d5c6090b551e9624a92ea8c6b1a9c31a47a387ca21a23bbc60904a91c6e3718d768e2f149452b46fd8bfe3612328c5352441170635588da8b570c4492145698a7215d2258c51f186d110e151905287cf4bec0ef435780ae47e21a8c1270256016488642d586a20d5c36842b78a1a46f20b4c169133a0fbc1f583e71e5505a60b482b707ea0fc479842b7a2d60fdc793416982d245b213ac2b722a906be13a8208830b149c1ce84d7192105d62928e0d05a9020e0418abb030a410205bc7770575020e2218b09215e110c58485d5016e28a441e818516022b3427080830c22208c58b40b7959a06bc57b81750d2602dc5668185160214d42998add15d6120425840b7962e02dc5488683010618442218b090c0a19d437588df190e2a9c0b0898e816f061458084431612174c58a8175016e2b742b48acd0902204c51484b125de2baa2b4c4430df902de2218b090ba62c5405b8af7225a06be0c28b01162e15040d740b788862c242e98b1502ea14d42ea80b6835f138404186110e2d02de34885c7110d020e0c28b01162e110c58486050cea020c37581af0b8e2c3c34085d30baa2c5456684e10d2a20a43e28569090218cc56e828b016e081495b865105460e341db8aeb10aa236c57b4569962e110c58481af0ba62c540c28b010baa2b3427087ad02ea1fac2a08f9115ed02de58b8443161206bc2e38b0f0d02174c58a81851602175456684e10d2a20a43e287ad0cda3efc33a88c511920a3c67780b7071a165c1dd83b7075a2bac42a8fa515ed02de0c28b01162e1eb42218b090ba62c5433685d5159a13847df828f19de06bc2e38b0f0d021a5441487d7010623a455380b70a6a14ec57b8aeb02ce30da05bc6050cea1bac1e48be308ae0d444c980b70b3d06be2218b090b8e110c5848b0f215e27645488b170d061eb433680d50d2e41745538829104e20c48c687ed08862c245488185160206bc270912c835f110c58486750c0a3a4c0c28b01162e06bc2a08af70a6a426c67741af8f8a110c58486750c0a3a4c3368b17030a2c047cd87ad1186231c2d5883f0ad2120c1938325145233bc0d784610baa4cf42e08535210a2b345978af715d6408c3d1885488871c6c2218acd0bb22c540c28b0109ae2bac2d28add0bfe19bc3d68f9b0fde20a497c8b168e37061458087a5162a19bc04186eb0f5a3e6c58b81750cf61a54414882b173e40a438d85ff14522b74188883f0a822bdc24e85350da219342664813830a2c040d58dbb05b2261a3d2c8130f4920fe2d5883d862a471a2d5c847162d11ce304828f08e6490a221c1851602138427187a5162905d629f8b170cf605d21a2c125076a12fa0bac18516022c5c2218b0f02ea2c5437185d90ba62c244ec83450b56261c41e82db03662aea41ecacd00e60c54548903d03e62aec77b91c7145116ae7c2847b11410d1658b8443161e05d458a85d3161215e44ec85d9159a1a2437191f5109621343f9877710023c2c4428a2915ba0d1440989871f0a11ec55d8a9103e631bc90b85ab052e2a9c1e58dcd106f10942674813830a06ac5804345830a2c041a281ab130d0d160d186e30ce63e1423d833f068a415c06f85350ab905d60ba8acd0baa2c243e489d90cda2c3c0c28b01162e204c26b8aeb0b4a2b7485f8da4902720fc8fe861110521fcc785909b14511f264ec8b0f162e2aec97c8f3710520c5481e83190fe62a9c78582a114521c4e187830282eb2c3c0c28b01162e13848fe883f108e20c430883150fda11ac56e87c915d6) (ReplayFast.packedGroup 6 0x44a227dc0d70b9a0c4455e85d1223d13be3be87d705ee192440b4493892a12ec985843925dd07560ac81d5005e128408885e7245d10e61bc8c80886b1254657930b10ee0de425d41879c722e4a06bc5d1061e0c4406b8aa1021b06c454b40d78ba2006487580d70cda1b3c36686a909de2bc40b3810d15ca124428984350e621f0c41c8187096a027421c845715ad10d636686cf0032174406b84ef021a144c5788ae50922059c875866d0faa2c8c27d84030a7e151441487331c02061c04e843509262b5a2a2c5470a8a13422a3c6931762324c582454587b6151a289caf115ca12440b386a921d619b41c684b50f861f343e587d50e6e20ec5918187080610d404e845315ad04362e8801909de2bc40b388b306222ad4457810d21d61b3c36486bb092a32bc09184bb024a144c2a288290ab225248f98a8a8ab322cc45785850a8f42c457f45458efa1f5c96082f7151619247158c968a2722cc4578315062e151454544ef80320c44521831101ae059c0d884ef0a262ac426b885f23de41ea289c311021a13bc0d8889f11361b3c36486bb092a32bc25d8513062a15145408321157d151609284950d224c2c4a483790cce249c43b451386220f5455f44ef8362058e2a08abe821b17441888163021a2602128c4950bcd058e2e88311035606a455a411789ae217a06bc87b0ba20c4406b8163035604360d8897681af0c3c00c84ef021a045c2e8869310f62ec408d81571232035a08bc177022e00c4128416395ca047c4c0410d90f6174400c8311021a08bc289816315e2135c571416382c6135c5588aef063227d41ea416395ca2ad445888ad160a059c18c83d50a7e151c2a284d107b62bfc42492f90c3a20a40d692f302c5144e277887b062217440868019061e144c5728ab515e2059c5828319118e324c411853f105220cc3088c970efa1f5c3c984a1198e2c8c698817704ce100c13d85588a2700641888513148706c4559451386220064086887b0a2606c455f816716e212c2289cae31562144c57744ef89de0c442e88a8103622a2a43dc11b0d9e32ba128c69110f648cc06e81a1197e067c12883e093e319b462f49ed80364b5a289c541118d03ae0758512821b0c3c188810c89df0c4418784ef021b2a5c2e8810c8e8f15f47c144ef8ba20c444f6811b0d9e13bc6578747156113be2e88019062227b44f88bd31566059c24884ee8bc315041ea44ef85321aa433f866d173e1a54414877d09de0bec2f0808293e31b3c18889ed023632bc55849ed862e27b44f84a2985c605624facae50a822b8a4f8c82923e527b63be817b258127ae75981491fa1279e0a38ea693bf025c12649d984ba03dc991820f1cf5268e0b38af886870d0c93341d383a62bba4ced0a70105263e0188021025d261e333903083ab05640ea815c92df320476a4949a6162d5c46e429d8aaa0a72498cf09092a1a2447a83f906f213342e68c808f0714b40b384910f064b021eac1670a460f52497c6cf0ae9240602d859d16f522868f18d0c8c6f039471645d18d9e1b0c2ba4513885e144a2acd035214a4234855813f1efd144e22d8340853b16bc5c0416386321a8c3be92e324ba0be414e87c88207262408f8aec80331b0c3678f170622058c00c91291202040c294876282072404188830f02c6040c34891290d1a2bfc5508a8b01aa274a081c311213a040c18881632251040e367849d0206144c29f80190cda0c44351892f0ba2214c3f7884b090618442ad855924e61b0c36688a10c6d1746498892f0d9e12740818dd90622174427084bb06f6127428985591bb22ab42d2841e8ba324c400c85d0926324bc1888ab4925f1b3c24e81030a2614fc188830f0362231680288c4924f48043c34103861e00644f88d65020624043b185290a5a335c572490186224272081c16316320c3c4f88d650a7e05840b183110032040a3c8c77b0c7e4972081ccd70d463f9408187ef1072212c3bd8aa9157a0c64883925c8eeb0c5c96045d18a5245720b1c1630a131a24237c49d0aa213320b1c6cf061e240423780190622058c5cb8a9b15562a7455086a311a2176454c41638d861b3c23790bf0d5214242ec85d10ce24b8c3ba87911096058c5708ad111a22c120b1c6a910721dec18c8d31035206c44c088b108f62a2c14c8f87263220b43419187057a11b41338163089517460d88ae48a132abc55a8ab10ce220743fb88d1155a175c2e88ab70a122ae2468c671072a120426a84b703022182237c689093a0e8c65788d111ea0cac281846f07b62e02480c30f12010b4633382d09203173448044cb893a132a480c6cf0bb2246c4348689093a0f8426748538a5a4d5a00cc9010bb200623e4c5df0451006648085cf1202249c36788530ab615642a8853f00321a4424e9273062224bc2fc87c8925f175429f86c30d9a24bc30886331cc23212497c7af1619249e48085d51f7524064298551061e0064348849d0d9e1b0c36688a1099e249c6ec8cf70b6a240431949278ab61564348849d0d921aec9b3822b137d24462fc8c08921b17e45fc48f19796184c5e648c995fa06c455b42518d921aec12882d6910f2e6462848539f220066187831100322a5c36786c31e2e04360d88aa0803323c4443830f06221b3c19f80190d86043455f83211e2e174c2ea88528997132c288485385c6)))) (q (q (ReplayFast.packedGroup 6 0x2e3a0cbc38d1e1100065688001032e066c60381ad0cda08a426b8ac68337065c564819b062e14bc29688db17cd08a67ea890d1c01066e3368fd5124238020cbcb8b170a2aec29682bf14aa2e0a000cad1150619fc6498829104e1df43b98a9906420a646948823057620b4973816102ce065c0cd8001035b14b42948bf4800306f40f4846d0a7e19fc7cd82c1205217fc2fc8229122a1d842d081e70826000467b84d083371df49738f9b17ee4b8c2ef8c0e832f324c414877d25ce20b40b381610532209c3b9867f06420aec694882308da37cc0cd853f0abe2b240cb8531190d065e33f8f9b062e0b0481485f9045215243f48760830f065c5688187155a06c45634187830e14dc37492470add065e0cb81ad046a098c8b98b51180e06c45fa852d122219b4700869884c70af413182bf069a2f9c2ff82ec869b0afc29687630bfe0d34416877f105647ca1a6c16102ce39545f44263869a098c416434d82c239545e642bf8dd215a215ec6e917162e1429687630bfe15a45c14235835a065c5c98bbb179e08d43ba82638efe20ac1c2423582c2059c72a8c04835b065c0c38b4316762c7459a8b410a5a300459b83d50a7e44c452a8b32832f061c3e1867f046a1a5441488270efa1dcc15e813d069a208c4238299105a4b9c6fb82bf0576064c0de8263035a065c33f869510523e6c42982c120521f249818b9a908f2dd40d88b88869b2eec0d88c0c857b061c19f9252846b1f0c0c382bd027a26346498847105214fc3be8b2b105a065c59c41ad992620cc3c98847104611b44148f9b17ee2edc971834d0bbe08d40d6854c96573e6c5c58b8525c617fc608498d8dd219fc5c98c1317fa14b416085ff0ad22fc215ec67f030e2cac6498847104620a4413883308da1df43b98793131a0a6441692e7057a0aec048810704c62ce469881a908952ce60b081671caa2eca4c6cb7503522632595cbbb0352267a3e1c18716862cec58e8b2b166a19ec423852d0a7e0b040d885ff0f862ce261bc5f921151f0e8988b328d3320a41c2419785321a6469487c31be620a4419846d0efa1e4c973925d1a62096c0cb4c11a2622e0a410c321231a1dec410853f18224b02618c5411d9130460b0885c832f03cc0cb4bf382ce148c5f94c098dda0d9a600c9a70a62154405c84cb070213425f9c8390ef620b21c2c69725f219fc5a143178a5a148c5f94187830e2cac0c3838516e9061e0c383171c722d0a5ffc253038e1f625fdc2a10e252fe63378e1897b30a4c3194bd38a5235fa5e6c16717fd20163f8880523212f2e24a8b5c9793148c2978be8975f14a45634b2584422c925c3c523170d2eae5d58baf085e10a47d74bafa29e10dc7d9406780ce3a9421484371d452eae7da9159086245425d4c1c720592e6607d80b084270744785827f0ff61d5410944a58a6a127498f4027804e1292251c02709451c060138700910b009c4424435804e10d21abc02706ad21de01388768227009c0894585804e16125aec02716b91d2e013874a972b009c6a84b7f804e4a7237fc0270dfd2dee0138b7e96e3009c6454b57804e4da25a4c0271e812c6e0138faa8667009c1994b17804e410a58ac027191d2c3e0138b949613009c642469d804e1a72580c02723d5038601380e0806b009c01a4af7804e4622575c7ff1f052b7608f89788a3f147c2958be8959b073c84948678c1e341a0c2c52b073a061431d863d10f2219a55dd17317212a9e30085f9149105d626b817495370e742958c5e95232fec8ec8c1094b3181c8d943d38d4e467a033c3d31d3d009e03380271d110dae1b5839e9487181c38f49518bf625424fac20b1961232e7fe8eaf041a3fba45fc533199522de75f820b1d7901ae22e83cc80cf232c035867d00cd01ae4fa88be80cf3f34035806708020e3452188b714af361c0414a438baa3f324fac5cf1f9925be353927e9293183c12b41858bfe0612493c5ff0af2449247ac6e90c65231e2918e00915f084477a487b99d617b2439c87b10e5227e0be817b000d226e2f4913290f706040bd8f74809b013443d80870196365c0e19370802b109c00a47019d621c02442c877097d21ee02681c30baa078a252c6ab0cd6128e25284a30069217e22e846108b645e23a0c461091506660cc87408a8b17342a248179cd234342cf47d980a6078a3eac6a30d522eba114c1bd04c608a2180c19f06024d9a3e6c3ed1d191c7e33b871e8f970c3418147c38d32463c3ed473792de46da399c9dd0e63074451646718d461bda30ed121000d17468e58b9a8ab3180413f81d10591142e2858d6526d612f22a3c45311c2113227dc4fb187e180c53944fb8c0217fc52c44d9a35629cc2fe8c7a843f15e44424163a0de199465540d781ae13648b18ae481af25e44c084d512f9006636784fb01ae151418780190ba243ac0b18a9d0bb22a6433885d315461164041416386220c3c00c81630a8e17440b3821e8a8b17642e985448a8f2acc0b38a9682c7035c27d85d100320c3c18886c30a8e156430e81631565187636181b10ab1136627184d91585151e06b84fb0ba2006418783110d9e1b0c2a38559956a2a8457f81a9130211ec54589d30eea37ec94745478bb2174c2a288c903622acc5568ab109aa1f622a2c689092a0e8c47a8503075649ba289c66f18bd035e2e880d70622) (q (ReplayFast.packedGroup 6 0x3072478c67f1d720e346c388c890a7177c3ed45f18b4a13e62a58f088907141c2418a350276175415f869316a2214c3528a190bfa37f2241c5070c0e1a4c00c8a350cea120c46d913104ee105c2ea82e3123207f2241ca350a0e04ec352867f10a6120c55f86971afe20a441387d7231a23c427c85c70be113e62ee8ab509f22aca478cbc5178e23c498045f1905e200c55c87471391120e51a85070cfe04ec42986a50d2e35fc41488270efa463455f84830be221fc54b45f18bbe4b9c54b44838a6a127452085f109052906309910e91e32f442e388f08be314fc2f88510946b141c15f8c5510a61a9433f8fb71afd141e51a8bbf0d4a19fc33686e90e56290434b8829104e46342838bf718de14b42e38c2298df1a946374bf78cfe1a5c413918d0ad614fc7c38cef240e36ba283c67f0d2e20a4352866d0a0e2fdc88b4a41946a29043528c8f1b5d308e9ac8c2921ba308a610c57d0c263e0a51acc210c1a19fc51a869710661e4c413918d177e1ba43958c87191631f41148ae0991719fc34b88290cda4d645694c87990e3c225fbc7f31e120e3444c8bf698431a946459117184231f48848dae98431a946108dae96bf18245af4c8b8c1219fc34b8829177e3c246458c8786aa3232395c5310aa21caa51acc91146a1a9433f8c871afd327680b8f4899232efc7848c550c1a0ecc1d7854b08463232647c52f155d323629b86770032090c63acbed067e027a5dfc6a5217e36bc2fd8ad70d4a2efc85f8daf0bf6138463a85d5158131d6352867f0d2e20a485f8daf0bf219b45fb4bbf977e31d483c4c8b8cfe19b4886838d1b0e2fda63ec6a518f92efe5df86a50cfe2e7c643c5fb155d32169018631167131f62fd852b1b5d31d633f8697105219b49ac4aab8a7219d45f689dd1556171c9478b1298e33c4c78c85e91df531be6778dae98c7246418f825698a70c3c6c08c5310ed317e1878c5298ab19fc34b88290d4a19b455b85f91b0e1fbc1c68523221a2aca4d5c6a51355314e15391d3061201a2625c38d0a2530ae6c3867b1529307633f9138982717544c14c1192fa135c4c04197832e361a328c60b075a1942607c14b043130362fc8a8c980f20a43f98197113130168de834e98033c0c95986328a2f083c28b42918c120a441274b599392074450c4b4b9e120e3444c8b4b16b216942a54a418bfa17ec5204a9995322c125fbd35915b128be2fe85fb145d2f6e67e86c312d20e1c2b549ab8bfa4d3a4c8c9ab13222f6a2a9c5310aa5211e2bf884697b3181c5ec40018d2600020c2c4d703091d0607b8740844f18e4113400b88be002a012c1c30049099607a826488d303b42344bf58aae0dd2434c53510d1188612e862097ab1a945ea43778cde0dda5f9c05f24950a2622d82888a071a2428142c98c020b22357c0611b85072607881c884771a9411d42278d5e089a276c0f31b1100de0c88036801706440054025803e009220ac25b09d9099622e8414837f09940df47178bf21c5a37ec52b0df92d2669f8b4897db1ba482b47c38a462b5220fc609048504c6195841f01ba04c43e143c780b20f1a4d4c4db09ce26a25a0c6ab1bc22d025f5cfa91bf92d3e2968523169d2d662918b58946314a45184be9a5c62d4a5f3c17b09612f3635f86c3049d2f2e0d18d24848b091469e4b838a5e2e0a5dec9d309ae273a5ddc52318392ede2968e1686670ccc1b04b4b8a5e2d2a28bc25d2555145626b8ae682db05b428b85150cd20c1228bc16d0a2d24561888609122a1faa5d9cf771fb12e4e35291ed09ae31d25c7cc5309ae31c25b3c16f23391cae24e872b0a2128d62968bbc94672d9c51985f914692d9e2fe860116cd2e2e2fe8c7c968b14b42978b44971315442b54a498656335a522cb89148a17ec5244b898bfa180c5f64b878c1e1c7a5c2c67717952d1e2978523168d2e0e2918c2a96eb19ec36e4b41893a2d7259cc915049d2cd63758360966703ec17e4b2b8a5a14a45724af78942291a2b8c3af0ae10d3605c901706992aee88e853f25851a66102826f049d15c62bf83bd0d31154e2a98570954f043c1854a9995420c6455a4a6185b2295619b82ae94a7294c26b8a4e948f1a44938498da1420d3a48ad0e504a5244658b88dc921b1a4424a877e908f160439b482384de4b723f4c667245d1f662fd840922211f2629886d08f872174238832b892e14cc1954473862211ca3bfc6770cd61ae425e47758cee1aac24b866a8e53030c39446998cee2bdc5bd462984f615ba19dc33906760382261c01904a9126629d8499097a12ec1d58876893314ec24c8af710ee0ee426145e1a59e055a2e1c5350842144405284a28adf093c3ec82528a3f005c11244d389a6020a283c5070fdd13be26f84db12f1104e26d851e87ab1e941e18f088583125c1604385862a390a1a6c55120b50bb630185c2858319dc3558628857b1a8c53042bb8d461a9463e4263866e038211ac3db261508a63ed90ed23cd04a60878128835b14b42978be683370c8493e854102ce13bc4254187959e00063368f9b030e2a0c568800103362a6456481ad067a20845538baf107106b656283210dd619b47cd81670bc22fcc2ff85f90c022fac9838a470622290a0cdc18715062b44000819b0dd60c84923856a833714dc3758b8b03363c5c5c3419b8cda3f547cd87ef0bf2) (ReplayFast.packedGroup 6 0x22ec24a815b8312291a074c30d065e0d7a020c7eb081203a40ad86050081056e8a68605245e199c152859f102e1bac528815a81d3181420482d900830d2437580b10256162c7ca84a9000e3fec8079013008206ec12d80e9050a1db43a181d6949f0b646044a039766280a46bc67b192620a43e28a4e90ab0a842e044cb85320bea204c8550996171c6658605045219d43498ae915a6235c18885d517622a4457180830bf610247928aee91af332c2658ad3222e171c5aa8a1f0c062e7a42acccb0996445c56980830bf632aa265c4cb10aa136c86d485589962a1404185fb19962d14655450f8a6215d2265c4cb0b8e332c8a68207045233bc041850f051e16ac2fd86d7115e2732265cccb0996215488b8caa90ab1a4c2ea8bb0899719fc30282290cea143c34a88290f8a175466d89cd13960e5442a86ab0a6202e446b811d0995336e1148ccb222e453428785c7040e18143758cdb051e16ac36b88ae99b702c48ae8ae1145a2c4c05081f31f3d143e04185c709b617544e58acb03e62b4497c850f0b5133661ff815c999717546654cd381fa095a665c2290fd62e265c48b21171242fc659ccef19573e6c6fe4b2199de171c590867d217e2e7a654ce4901052e7e7cd8d7e97133b3c11444ef89de2ba2590cacb09c22bfa31bd32f0c6d281e3678256940b14bc21f485590aa27424f4c5310dd23c5a4f1c6e9171126ee4f18a05140e26ec09989e895231ba43e44a51863e395c96740b181623c1c5904a4f973e2a44527885514a217ec5324a7d94fa37f24d4c9a917fa137c4cf49fd948a136c52749b78bfe18044db49bd937a180c4fe4ca7a4b24312535d0e7217608347824a6994d617e453445af8b5e3b52402c8051dad0c26184817297af2f0c5f0840917ad06560e38194848b014c1224c2f8a5e148c6174c2d83a231c2575c57b251a2baa493c39d124d2f7663581b117bd2c865cc86329523293c30185fd10aa30b2164c579059124fe5ee8a90920719bc590488f92ba240c44789251ef224fa53dcf811fc2001a539ca7b0a2629ca089c11309992e7e3368b9f0d2a32965db852d145e20a2651c61d1fd9310605580fb1919296e52d8c40993b026c0628546992318ec6384c8f8bfe1aca646cf0711e931ce5f081b118e53106620860314e9319e35186a718cd322e3379324990f0c0c0cf91d28cb70f440a08e988b1f037c83f44b78af2169c689858e8717196c32c838a847f36bc11f44ab903a12dc6db87f7095502de34186dd016e213263ecc7d07d60fdc79a4c7d9e860fbc8bf4c4f8d4644ba613d353049d2f765ee8c27189d132e2a884ca984f0e541cc8c3e97bb0e5c1cc8c26935b06ac0d48bdc932b26b40d889948f931aac3e44c718cde3e5a5c9c6a3172531be434853524ae00d262ac6050b3d2dee02591ae845708ac267490b8d721aac35b809f25e2242a44dc89b080d0d1e064834687d30fa486b4b4b96f62d2a5fbc18d0e5d0c5e26d831717ed30ae13789369847155c2aa8b0097672ecc74b4c1d86f247325ddcc1d17760fa41f99164983b458478d83ed22bd3036755820b1d592fde3b189a897d300c41e24bdb89761b2c2cf4bd182b234e25e3d0671ae63b325e2c6050b06167a5d9c873041a2eca5dfc52f20512eee78e83e51e412e5e87d8149207d2dee5bd8ef307ea440a5bdc3f707e23bb25b5c3530f9522be4578e7f1dd2083c86148afa1de22bc8594b539dd243841f690d8969f01641e2407584ba01d25a5cef5220a0fcc88940e781ce493a44dc89b041e31c244dd115113644d203ac0ef041e0a1c91680749217115c4854b479dc63b9c1f28ee090f721ec76b4aab81da06d23afc7890eb20f943af427584ea2aac73e8f148e3f182c38f4aab9d860f947874a9781be4b4222cc66f08b1268691382d288df1a442374413869a104a18bc9a109ce0c5a488cb71122128be9ac8bba8f8714bc3e148f18a5a148c57145ed8fe648ec44c91410bd9236e1d88bda8bef0a844348b168b0b353c2c28b7a8a9719f433d8b8e845308a404145078aa202e424e8c9c845323c42a582290a0e2d3c5a2450791e208a42fb82bf145e141a0e4c45f039117de54b860511e219d4349801905c617dc46d8277226207f420b88538baa24622fbc22910a6141a2a5c229152e23c429b813b1e124d842a58b470a0e17dc6438a2e952f2a5c35888f10d4a08a45558b6b25f220a43f98b4b17d12aae11488f1152e2aac5a98b4f91b62d3a5a9c22911e22a5c5a28aab9e120e346154a978452303428348fba6c63dec6558123024a2dc2478c229151608a447d48c9871a3ae2429c5fb150908fe11f8b528a0f1d8c54a42298452020a1bbc697105220ac3f983768907246412b42298cfe120c34b8827231a20a43be85070d4a232409d88f104520afc54b8aab036229bc51d885325c52aae0d88a5c952f19fc34b88290efa1a942fe8f39172e36ba114c507090619fc34b8829119223c454b860710661e4c4138773231a1df435281b125c62efc374822915552efe550885316092a5e09d81b1057e2b92478c8c90a0e120c54b82bf11e217f48ab4a978a0e232435686750cfe120c34b8827231a006413b8a97160a3f7c3ed4a978362120a520c09704a928d648c8eea91e304ec51a485390a6461a464c507057e141c47885f9119123c64788a359656))) (q (ReplayFast.packedGroup 6 0x1e5e150858486d71e5c1b54999812e094a4cbc9991b4618ca497ceef1cd1245606d80dd0c4d23f6849808286af23441ab48d78cae4072272cc1109be139457248d180664092416c1df02c920863008c2c8963059c25847cd8a5a2a720cbc19704510cce3538afa832f065c04185f90d4a0ccc5828fbd17a5065e3e6819701051f361998aef01063ef429685f922711e5630885ec8ae30ad43f74333a5f2020c19983110ae2183c277882e87530c4430784ee86bb1e545bc43338ae20ccc41087cd0b160d741d488c30ec617e45198a6914ca0c848154821866615c441087cda10a1f3497c88290d4619bc59587ee90434be441488270d4619bc1ae83a90f9a4b8c3f78a31104214a452e47cd8b16134a1d4d2f910521df4351866f0c024d3c041813315150d7697c88290d4619bc1ae8a3d147617e49a7435da5f220a4351866f0c024d3c55043338ae2181c29c835d11a218443e68b2d0aa6151c19992f910521df4337858b11ae0ea44638167105a28ca1d4c083144204cc544433387520ccc32a8b6a91af4be4414877d0cf61a8c46b852320521d8c2fc8a3c91af28e45d0839113750cce375834f061a11c419948d18ae214e430392f9105217b404145538aa60d7429c86070f9a2cb42a384191601230e291852914c5045e5f381168ae315c4542867f10ae073c34b88a190521fcc442ced7010521fe0f98b0690af215c02090b705160b420ebc1d704a912d61ce84b490af15c4570885712421d8c33d87c30106361c1c6910c90af15c4570911713391e7e05088568ae314bc2b885ff0ec619b41bb838d072e2b4443f8d7f0c7a19f4589910d0f3e2bec29f91a1010521fe353910d15f515c62ff91170ec615c41bb463989d6469a1bbc66d06ee18ec31c8e1890470a843ba428b91862b62074c0e9051632dc3678c088fd31b5c42184008fb300c457b4665841e1992100c5870401154e37685528f9b1bac5ec47ad8d56476c04f84751cca3a0a3a1c6a50fb11cc629588d08b8703142e1461981ea1862144c36d05111bce14789148db30aa4553466588ba1f3211fc23f1bf9196666a8e29042237022b8c39d15dd05963f58164832f3ef40cb434781960d1c1b1454ba27a4c02277c28f186d104e308887e8813089c6488d7e82cb0104209840913ba1cc41138ae1145a296c336852f238234648ea81651625102620984ef08124be441487f30d46152c4e6836920520e3488687c28a974be441486a3177d102650e85ff081113be277841380822c340208a250cf61a8c20990b71afd14f61ce839717f913be1ac91170ec5104e3018ad888131d8c2978a1c86cf46fc47e43598c0217fc50e40ff810203fa18bc9b713790b463b18b0c8083171c02041d780a2309a020c4090082175418b41378baa075a05cc4951109010605c83590d2601041748409003219d43bb82d106be04da168c69105a10d7e148884286b3175405c80190c1a211c09b8c6306bd02e605c83590d26104c2ea89968173181433a804101720d6420485d50a7a27f44cd86a506ce19f4277453d99de19b434d8ca50a7902e6548855101720d3c189453d9ce637f21acc5d506b10d8633d8f9c86b30d6460f84130a96294c1b04413983e32ca1b3c66d0d2e35fc4148bb7082628ba1acc6e90c0a211c1ac859e86c32e4c6bf435f9142055a1acc8a114a2055a168c6650cbe0b420eac3ff0b3d01062ea804081d30b640ea404181d20a3c02041d7892a0ebc52340418082075c590434d877a0ebc48841319492335c886837b02610c5e24a92ef2616320442383af17b50abe19b8b3483af075c20485c71689075e02084090d2627f40eb8317132d075e20482af01d31fac1a6840901d2075c4748691092a171c375835f02b629243678363066e45c20ebc0e908120d3445d87a51e12075c093802906cd03a6204834d0f5a3b3c074930b15a6405c52440e985b203a21a6c34d0c1a1bca1a6c69300822ec4204804113fa0d6418bc34d13521d8c18b81ac86b31bb44978a4e85ab027c1a981fc855f0b6414540418b8e0102145c15916f60572020c041051e0abc02082930116181414584090cea0d64474853d0a3607f416a83608a7b33bc5f54361855e0104204828b0dd60d645d9836086b31bac302867506a60d649828fe31ce6027c368851b0db219ec53e44f585b213d2157c40900820a2c16c8605055e167c5e287e8855f0b6414992cf092612e40af428b80820a3c157828b081218148a687e90b3d1416302835b908e167a157c28b0812315432c804106a6197c33a86651046199c16b428b8e860104838835b0a7a22842b88605051649e4102878b1732102433a82af0a0a0b52157c2af081114f61ad88a100820a4c967815486b71d0c45085710082102416c92790f160d641ad840917320f24282c53d1fd24dac2828c968e871bb48f19071114215c4020829305164b3c102892f0c0a0e345cc8675152205dc15a88d716263aa4501457191d21022020c5c700810d9e93c83bd075e1a3c2bf8b170eea0d54681857104030a8c10040418fd6102402087430dd62e7c1b38bb38d9e056a5cfc4090f5a01045a28b55892614cc5694b458a6e124a569c4950d2245c23a1c74308122b4c7d48cef217e37f20adc49502b632ba569c6eb061a0cbc1b1474388120b640eb804086bf1814851925483af) (q (ReplayFast.packedGroup 6 0x5f483a832d21e6103c213842f0705103e31b90f901c603240c084851ffe116c2a6432d817a3bac87d80390c6e0d9438787c121f2159c01b80c912c606042cd40bda1f600dc31b90f901c6032407c8f990ace02f48798437030205f47ff9075065a01a41aed0f709d6116c1ae840e817b02f487a8037019a374c6ea837907f6294a05ec0f91f3243ec01b90f9085a43cc05e8427085e43dc1bd8203064502f687c90fb006e09943dc8b2f01f23e640c08fff019202f40be84eb091701a483a442d81f23e6487c84371b9209921c1d2d321ed02f6064818110b2166a01bd0f921fa00dc2b090fa806f43f405e90f5006e3e64047806521f218dc30c8729032243e422f863701c6033421587bb0fc61214213842f086e43dc8798383127910ae01c863725c21d2201bc0bd21ea43f487c845f0c6e038c245806521f2117c31b87bb0f6e4abc2158eb5006d02f621680bd1f3210ae07d842a817b43f421680bd0e533bac07e842b8e5e43a205ec72921ee02f487c845f0c6e038c3af87050e1e1f843e0842a8ebf00e431b87488e5343e422f86370e521eec970872f21d203ec07e8f991dd600e43a4c36521f51cbe12d90e28e5318dc87c80e3090a10bc7cc80fb1a2243a2216d0f921fa117c2168f9901f21c8c77590f90c6e038c5cb805f0f761edc9708037000601da391c63721f2038c24546db801a43ca31bd0f921f60fdc1f883eb1dd643cc87a80fd01f200348748f9921fe159c1308637085b43f40c8842d0d77018481f4637a1f243ec1fb8eeb01fa43a41f590f507e243cc00690ff04c211842b380f91f32023c07180c9207e01840c68489030210bc2cdcfff0a9b0cb487b442da1f2117c04780e3091210b4213842f09d6469c87b44a387ea0fbc8798381801a43d2196c17d20ea043c2cd432382fa41d2178c1811ffd09f63db8d9484f31aac8c941c18a361ac455d86da8187206c06141bb95ba2b0a06ec8eb1bd2128a038c1410c6d017604f87291b6607f2026c65f202a1aec355860d045e013412a8d4b0de201c418f809f0e921da439d832d17ee0c5431681bb0382326439785e904ce01842a6404d8d7218342ce8457009a214c5fb404d9326183406e80a7045e09e435586b90b3a11348ed840304fa013495688530e9a4b1c3a487230f120cb43d5874505e2117402e404d864601343ce42798d7216742268279132618ca13cc6ab04f247fa13ec9932279037630686b90b3a1aac06e827d006238f4226427d8c1a1ae42ce8455150a167435c844d070209f238bc4910e2d1d6631e8c308e671a0c1908c3084971a8c12546a18cea167c35b866a8d0b1a143408b728cb70f8c2cf81690b02252a30ec66d0baa171c5538a45263513de8899143041e3cfa179c03b1365080e28692a483eb196c0f3c61d194506f600f92d8830f1ccc5864015971629d2000c021006200b401986ad0d5602244858001030e1d140318203013e1da4061833f242625c404a874d06921d247b4930f037a234453b822f002a1a743c6928101e611949414015845e1d243ce81f50b3a1d843ac81e7002a1bca101c6ab004200c401991db16361d7a0c3c6b50d6e207c7e9820280030004010890b0d561a843568031006626ec0c385cd040e1d144f289f71676278459f8b43167a17e430986810f3a18b4936874d147e1d24105872705e6266c43d84f7166d27de010890b0066081c3a28acb0d5a27940f989f713f6184c1908c9924821c8a4f2cb1d13ca07cc5c6490b8d5a246404380cd2422242a4ddc6ab0d5a174c60189bb16f1000635586ad004200049988b798cbe1ad49638a65010e171c7834b6b839e05921b9c32106e52d4e3378ac8966b2d4c97483f707d63b8a590ced9203d2a9e34b92f9154d2bde0b48ace95a706c45574aa78cfa305254ed26115592a160ed81d900690c2e58a830a94fb19ac0e3811516fd299e3408c4e94cb17543028a650b3e0c7c3194a658f4218ca35fcf030b7630aa0ffc6bf03fd18860dc862104164cca531cb59156d29761ff927894b7016c02a82548f2f1ab474e87969407280c4e54a53898a26fa3a1c5210e851e5637485390c0e1e543194389908e0e224b1c45b0852258a528ce911085114601f80ed00ed053e0a7845113cf05247e5414d9c9e05340a889e69427051c825904f1ede21f4824440d881a18ca500c609140127ae79189eb029e050c7624a0f9e060932506c01d17d1280646a8cd3011527be74b889f07da13ca4e0ca0113e6284c4f78a0d1382299c50742ed949609fc176489f913e36fc7f34a4f8c1a39a40eb4a498c1a081495b80cb167128ee33a83ad0776165c58b80350e02042c51d45838c1a160c0ec859e946f062451b4a4793fa367a433c6ab0a6a219a51ec2a10e01009630292b7004a081251dc2a5205d28e629b8434945f26e45174a338c2617f46274a318afa2f5247dc8fb0081265e4fe84928387070c4cb4a2f8166057a074cecf01d10d0e34f80d301a2033c04d809908f61ad436086c306e23a741a14a0383a2286a4fec495088610d2255c66f073212aa30ec0070c3a08f48054927a2fa25aa43cc66f0a56249a321c807078612fa320c5791205164e3518c70895712ac320864310f2164a4ded0d121a60fb45a3417f8d8205fa4ddc167172126de29d844c9353144c041499d8a5a25f24cdc66f1a1d) (ReplayFast.packedGroup 6 0x43ec87c856701ea43f400990f700123ffc07280bf21ea01f4879842900da039a03ec3ff00f9039e21488a480fb00dc03e40bf8006025c34e90ff0346004c87b8475017e038412c827121c643a43a087bf05121f9c879861f06f20fec16640e580120f8c5e840bf802604d4203407d92323e62030c1811f31012e01b8f98802700247ff801300960182036c79b0f760992025c0371f3243e402590fb0ac2117c0048fff0dae109c22290f307e201a424287bb252207ac81f406981ea43e2030d0fd0a1a3e2401891bc809743ec0048fff1dd600ec05e876b21f100de00482f0802705ec83a400ba6464ca44b14009a07e004c005800921f203d48798145006e043c83a855f02f900de00490f321f60fc487c40138012002c0099075006e3bac0258f09025d00de036815d006d004e00983750015004e04c8061002643d400490f3000611d40d08f8900d2038487b84eb04b202540c690f908b603d48cc4039807e0d92009d03f07960024879800b017a13442a8855700d241d40b890f8801343e400490f521f602f422e83eb00721edc81f818d002500e600490f5095a43ea004d0fb0016157c05e810100123bac1fd8d0d094e40fc87c8375017e13a43e78bf50aa249d403480e6801343e40048f990072040487d800b0abe02f403e8427085e43dc8d389b308be154487e407d817a43ec1fb88130e1e1f04072800b0abe121422f845b21fa43dc7c48322801343ec05e800305fa111421390f921ee116c0c98eeb01e20fdc10187bb0f724b84597905500ee01f4856800913261044006889a8327016400183fb010d040605e80030202043c81f90750326067c7cc83f925b61cb43e08203259e3baa101d0f900060bf487d800b0abe03c41fb8128833f043c191413987ee43e2094c427088a0e0c24240ff884e10c436b8f98801743e487d85670015010e1fc90f48017002c87990fb21f203fc1f180bd00860fec87a903f08ba063400987b70959004e9319275079a004c96d4043a1f204a487e800b21e6016487d80ff07c63bac09c8f9902ba010a09cc0f5017a000c04b82fd084e111487b809508b612143dd87b925c22cbc1b29055001242b42088993080e43a434e827d21e104a629f800b21e6222407f4043808604a4191400ba1f643e407f83e3040643f481f819101ea117c2b080bd0466002c2a484eb027241d45cd872d0f82088a09cc0bd021e05140b98485033e1eec35790f125220c9409c423381ea1f943de8223828a1212101d03f21f243ec2b380f501fe0f8c0a2820320ea043c0d08f8906ba05ca101d0f9028a03fc87d856701ea0f8c0bec0bd17361cb43e0848c82e3174411c41458006109c21b82fd1f3103fe0218e27176243ea075d2cf02b9010e87c90fb008602fc56390f90ace43ea05fc00307e20fdc8798eeb00b2021a021c0eb21ea16941f190fb21f2129c05e800305fa3e6402190f3074e0ffc7758e09017e47243e990f709d2158487e820320ea2e6c81f40438472010c21b836a81d716941f190f9094e02f400183fd07f23bac879910d007e4c8c8d382fd0e0e43dc5d5879906da0e7a073cb9b20e902fe1f7836f08c63b0440940a39c0a0d5a01bc12700a202fa001c0371f3203e477580fb21d2000c87e90f90c6e438c02f809304b6186201bc1811ffe00dc064817d091500de0519075006e02fe0be8f98806f000c01b80a310ba41d40bd8fff02221072051d0f9000643f422f8037060243c40ce90e301463e6407c80fb1dd643a442d856506961cf40a28aaa814700dc18090f121c6000c87e819d21f2117c07180a321d203f4775805f08563562051c037022a03240b890e301260c0487888e3000643f40ce90f901c609ec11980bf1dd61594051834b030206d47ff813d0096319205fd0f9000643f422f80370cce1974334863701c6374c6ea806d00be00e472280eb0682313487b843714fa43ca051c00321fa43e431b8366800700dc87c800321e602f40518eeb26461c1438792750f8243ec81f8b9b20ea04542b389631f1243da051c0bd000643cc31b90f901fa03e48748f9921f640fc2b381811ffe012c051871525221f445cd84e920ea129c7e240a3a1f2028c11990e2817b03fc87d4003a1f2000c230845d070243fa001d0fb000602fc7758b97017902fe01b865d0cd2031402784cf06f22c5458b9210817b000c775903f21f202f439687c11b2902f60c680370c6e43e4071886d10822e6c156800520ea359c1a480bc800743c405f8eeb01fa088c87d80bf1dd603f4874834b04be063c0018f990c6e43e42b380e701ff051c81f40e7811e039c48280ff10c502fe0c780031f32023c31b90f901c6017c01c90fb017a0d9438292750f520c6c6c7903e800718dc87c80e301f203ec77590e90696063c87d80bd000609f205ec56702a2320c1b24037a1f200dc1968f99017e43cc05e8dd31baa118422e845b21fe43d487b84c5098e111447c40bda1f602f4775815121f2159c4d980bd1dd643e420790ff085a43d4234903e885b02fc36d440f800a000c87d80bd1dd60cb47cc815101f643a4130844b207d09f602f84ed04f902fe87d80bd1dd60cb47cc815121f2159c07d90e90c6e1144385870f0e7a1f0439180bf15560d241a590f11c9a480a1c1c45b21ed0cb605e8eeb007243ec01b863721f2159c1b2870f0f82))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c8d6838700fa0fe4984407d8a6a1aac03d841908360d3c15b838701da004401391ad00fa0a844df85db0d1e133a03ec2a10d56176434583930b9a162400f807c8023009c29a860700f60d3c20d82b701da3a4c053812f235a00445bb830b00b2013c3168b770271004630386330a6a01ec1a7841b056e03b474980a70022480c6b440118c0e14d401391ad00f60d3c20d82b701da3a4c053812f061601643038535235a18cc18f8011056641b486490c5216a433481d8edf1fe2041c078846102820662013c14500f6181c1a7841b056e03b420c80a7025e0a84831833b0202029407d82010d1e009c2d68632828b029c30389b900f614d41a7841b056e03b4749814501f635a45be8011056621bc0aa8972828b029c30389b900f614d41a7841b056e03b4749812f0c662ddc1858051027300441598c4d10de05544b3407b814e01ec097c6070a6a3272071c9271305037699f81b114c501ee303853508a6029c2a380fb0c6604d42db807b0a2237a42e1407b8c0e14d4229844d00aa029c2a380fb0c6604d42db80dd02de17342d985cf0b420034071838d13721aac29f8425028a1b4409c831502e24d0403d8a43025d01ee03d8e771c4a382c6a28cd11bce08c441a8183041e270c2f188f280f705ac70e8e211bea373c6998cb908c608341f6814b00f637e20b5c16b1b96377c658823107da26d20b5c20b037209740fc92ed0eda0a1c1418cb51c06381c0d3816a82e336f46568da71b6a19946d041458d920bfc58741398da2195418141358c0e114c2a3810181f6395a07fcbe117be30d428940ed8d9203b2074c50d069d039e0638dc0814f181c29a830f0d56039c36883c9094a005c32a830f16be181c1298713014e1a7431940e78a6a0c3c074816d0dd2495c07f816f02022c2437880e70ca22a12073c30f0d7a03a429a86e924ae05b4252810116121bc407f84250c0e1aac073868d17fd039e3558535061e464c37486eb01d2039c053816d094a04045ab9101045202a407f860705c6176c22685a507fe33647e2886f131104a61658118821f2f940d88c76820314d4074857281ff0c3c7b888ea81d3129418786070a6a1aac28680ff01d21b4207fc30f01db19548e940e98832129404d80e90ab62c22074c0e908361294286809b0a6a0c3c5e691e1006a2dfc05491ac81d31294286830f2339039e303842081cb047c54340bf85b203a205ec743010501b64c585f900da184c4c285cd13124be433d87631052361c86f838d12fa14a4291898112fe1e5452c8cd7048e2df2036c0bd017e02f403689730d9e17e4337898113161a0c62788ed0a7e1504201856d12fd01b603680bd8a5202f44c0406d80da26242fc8763131501b603688fd0032249a05fc5f90af61a944768bf908060e340bc406d8a4625fc16d806d131502f64ce88db0a4613e44bf406d810614a44c08977017a01b418a831912ea267466b86d906a102f633d8509131101b636786cd0dba17b44254065810601b4355898300d6262c30983e30c0e01943ff882918424be44b989890d2219cc8c9801912d6249c402887b0442100c4ba8453089a0a8402a807d8a8a0b1a036c983010615f44c5861307c61a04303806d00ca1ffc41485a725f20f2c4c486e30c66140463e8f4707da4612036c3e30b423c1c045897f0106260c035857d1316184c340860700ca1ffc41485a725f20f2c4c486e30ce6260c036801920ae464c4ba8167258d01b60ef8927166901ae29d85350a7225f44bf8717130101a6303863280cb1fcc2f688a70a7625f2030c1f30005012e041839112c901265ba8043062a2fec4ba40458ba6260a021c319109100ee29c8856807306c450540378bfa088414c8372801719f4342400988f24892001c003006e3e6400590f30012109c4214009807643e407a801321ee00e42328191012a00247ff80bd1c8e40fa01dc00b21e600ec021800d21fe099c8714043a1f243d402183eb21f5010e00990f706de4abc03590f8807700e487c856501ea004c87b87bb2369002e01d80371f3200e487c8565002643dc05e800b146900ee01c90f90aca03d400990f708ca00247ff83e3007643cc022836d085212143dd879b114643ea01dc04307c600dc7cc803921f2159407a801321ee000c1b7804921e601ac957803a8093004c87b836f007243e42b280f508ca10a424287bb255e01aa01dc7bb00f900e600990f70072116c87c4039807243fc87d803b09463bac05f804a807701b4878818f21f6004c87b809500123ffc0248eeb007603b44718060809301b487880690d76238c87e803921fe11e403690f1031e004c87b809500123ffc00192ff0ede00dc7cc8097009205ec0559075045e0684070827321d20d2c142406180be018201cc04b21f600e409c80e51dd500e603690f104da063c87d801321ee02540048fff00723bac02f803b01da01869148364807300e4879806d21e209b487d800900c243d403290f9002643dc04a800301ea159c97287c100fb04a4421406187f62f4201cc6bb002643dc04a90fb00da43c40c7826d00723bac0048fff00fa018405fc3e3123101f687d806d21e201a400990f7012a063c13680391dd60db40048fff095e0114958879b01fe0e7a01cc05f07ea03b4914803880db43ec0048fff017a43e42b3806d05e63baa036c0371f32) (q (ReplayFast.packedGroup 6 0x1fb44b580d700d625ea06bc1b108d625dc2a0833d12fd01b64c48049130600944be89810d4601ac4bd85fb0e6101ae4c0808300d6260c4c580d7131219ec34a882f104e200c8c6867b0b8e26144b2857d0c2616a421e81f30b4e4c0429f89730796416c4bf406b931605bc4bc80d7009201b44c4806b092a164415892790f1501ae024898912f201b44c0897d0e2e01ac13c897e81af05bc4bc81711312174c4c1817d01ae05b40c0c53b0a8905f60b7897902e226244b285cd130a174c032816f12f205c44c485cd130a174c4bd81450a6e140a0b8c04909c2260c012898082df17644c48049182505b64c0804b92f6149c2c586a3009605ae4c180490b9a26220a2c983009226242ec897912fa14ac33840498d26012209cc5390ead012e37b89848093262c4c48049130a020c2fc86a50cf6295c1c685cf12f20e644be8f0917a62602024c0831312065c09c89772162209c8c6898b0096184c024413993162624041857b0bf219f48cd81cf0fd6012e4c4867b009625aa09ac5e9010503b6906824e818b449c58c812f157a3bc4554402593d20092061c02b003625640ee40a58c26308442787da804b00941ba407d8bfa1d8a03dc2a105ad009605286e90b8e009461185750c0a1ba43678363001218ca012c53f004a155c2aa80a501861ba42e385d300fa2d9407680c51a3a17547f2857500f6167453b83e115ed01ee367807b0ba6126c6178b1116ca051409a80ff04e247dc3ec821a826b27045358a6714fd03162ea86e9108e299203ec6050b8e1754646807d0e724b3c1ad40bd964e36aa03ec6e91a3a174c03d85c700fa010405e407d8aaa01ec05280c30b8e1ba430285d3016217547398557039e16747848b1f14ee39a403e817307c227ba061c5550aae181458480c30b8e3232061c5550aae2c2400c807b0c0a2ce2052c02500f6456c29f86050056006c014802d012e03142e985d5010e029400c84c300ba090c1e085c7119e257c3d781691225029603d85d3003600ac0ee8041119d009601286110c0a1ba431985c70ba618442ea80c50036021c068802d005614fc03d8605040a030c0528041265608a492d8019026a090c09c82e8826b006404b802901322d145278ba2814b256c4b0861312b9009605280ed026a174c2ea85550aae2c240b586050b8e2c4403d915b0abe00940b68c811702211c79d416d8c22000c2d1915522a6217c0b68bd6804b171c03d86050dd230041378b45004905b604a80f517323ec42178c431246185c0d3848882d7184437481350ba60b8c1748d1d0271051613780248273171c2ea86050dd21f64423881714ca055a09acc23014903b62ea807b22b6010407682450f420172076c0ed0aae155458440ed80f601043d08245026a171c2ce8a77190201ec020869322b63c240768543176904d62e3807b008229dc64087a122b6167409a851b0a6e150c0b48a45029a055c3b1899e826b01ec020859d0cea18143d0824517c603b2052c611014904be0418613163101ee89885390c0a19d4374807b0b8e04bc54886d111ae198432f8663009a1a840db8134825f44c42e386e90a72006409a8605025e040423880ab0042143c71e412f8dd244c4302850f082d01ee03d859d14b101ee0978539049201ea097c5390c0a19d437486d1009a01ea07fc6cf06060c1c15492fc81db2eac13a8a4517921d8c5f8407d8baa01f40d6861c817b3f9405e8b1081d3310c6238bc30c261a0421d40c18b02167a05ecadf163202f457c40a781a2034c31340a58c0a23d203ec9f91f362fbc5258bb9014209fc67d82ec8027073c42b401180221b0c00982a123a603a429a807d0c0e1132009c0a700fa14d430380c1014a151c00886e900fa030401086e30dd608a489380a70d8604bc7f28b2b069e14fc15b91d30cce004c26c87ef109603b40878f871579029605291ac8027181c2e380130b3d030603e801101fe0302097c53500fa22fc0978051235904be03e860701fe26da03ec53500221ba492b807d07720eac36183b707622d9c58a86e30d7a2d042ed41298d0228ca07fc0110dd21b0c097407d80221ba4595838d014e1bac37186c30c0e14d4318812900420eec02d805508a60d3c15b91d3054208a403e82e3268229cc07f827f217904a6094834f0a6a15b4094c011014e1ba437586070272004437485350d86029c35e812902da1aac3038547019a0dc40b7849d019618ac37180330ca20de41d2837f0bb622d43cb85c4827314d436186bd025205b43558547019a0dc40b7849d24ae2c545ae8b490a6a151c0668b81093a4c24901412f869e04a629a925708360adc58a91d2802314d43558011014e077c1e481290b3a25a2094c5350022029c30381df0cea3a4c2cc85c70ba62154009c2291d8e01f41718b1101da07cc00941078cea420a03dc6070b3a171c8d680531881004629a8607002219d4749807b0b8e08a42e98b1105c6181c03e80ed03e6300400140ed84522a4a03ec22913b501ee008807b054219d42cb85c080f7004432886070a6a394c35583c90b8e25a48d68419069e0adc080833b20c50046355807b08360d3c15b838701da004403e82a120c60b2c19c92c9025101f6076834f070e181c35f840c8023029c00885350c0e01ec1a7841b056e03b47498e5501b9009e96f89c4802314d4013801100f6) (ReplayFast.packedGroup 6 0x4fe37389cb05be011465d89cf03da137480d83990157174c4ea409d8dce0b7c02288d514ba02744e58501011622ac90482cf043e033401081ed0b9a16ac003823907c226c411e813e813b1b9c16f868914ba235402283fd013a099c65d81ed0156001a029c5cd00a5050e09387ad243503961df83c500aa2522055c4f31fd229ec43e889e813b20dc26840538bb21b9c16f82db028e046c055809d059e014c072859d08e6077a029c09d0236014c0a1859d11a23b920a1c6e7013a0b7c16780ab02360b6c072ccbb079e06ec07281f31695027604e828f02850396072897282871b9c16f814311aa02ac08d814e813b1b9c16f814311aa02ac08d809d029f053c022409d8dce0b7c46a809d023609ec07d8b9911c23a441e7811b1d2212a40a6838901c60b24473414382361b9c16f81430a02097a0a1c5ab02361a2437382df01be12a47ca83d10286011206fc4951976133c21c84cc8157046c37382df05b63b4c1038ec704123c0c00f80330196037c90480ab0372225425481f50089051e37382df05b6051c7698207035e3b1c1048f03003e06f43e580cb241202ac0dc81e7008a27ac50a8a17064228b2055c0ab015a006437841478d121b9c16f824904b6099c0a386e705be1a24133825f829a01120a3c50124f234e41678045027e082c7fd81471f91096e34486e705be0624132825a831306240958c812571096e0a686e705be011212cc1bd00b2044a124c6890dce0b7c339825924f21d1412d837904be092496a425f8dce0b7c93c825e84b71b9c16f92790d12096a12fcead2012279c02242598d121b9c16f825f04b2096e022825b04cf39ac09542598a0234e445582cf1ffa001c12c823d1fd5097e12f826581164824066875a84bf011412f8c8104b64ae4095425f8312096e75689e72011053e0a788ae84b3401c00390030f464002124c737243509167778d7084733fcc7fd83f11ff1085610a92be84674434595422b90de0112111c66f13a9088634e8362829f088c0a78221028622da111c8cb181a08441078fea8443053c73a413f9426414409f9012843f29744558cba843741cc61f8c6118f61d0c63f4215805e00a424c8a0c840714e42a242018a561fba098c4970ef204c20fcc51d0a8244620f8c5f91fb507b608f89ce83d7396c02241e99e7e419c0a09026809301244c641c1828212ca0dccec7141d06b616e8342834f14ac25a41718a5e05c20cfc66f153506661ff8c62831b127c11541718c0611020b6c2c32275051636086b5132d03de0128ac8809b1ad402640d998922d8a06bc16d027a01ec581806d02d605c457f867d01b22bf406b8145210a020c2728695075220ba06cc5d500da05ac950816b00da0c440b6813d02de01ec581817115fe19f456384e70d2a20a491d89d300e603dc06c8f4681ef01b4375816b0d5601340c640d982d601b403d8b03158e1bac30483110c5e036402085ab0892196a06cc16b00da1bac188862f0a3601ec0b689d3160605c456384e700e62bfc33e8695105e1d4c414923b0f8a0a3c1a4822f115a22c40e7859d034a086410a81f103da066457284f71e5a03dc1cd838f050a2f1c3b680d90de906660b88aff02d601b43758311067a1c7c0c6caf115ae020c2be895082e3171c03d8b0300da2c1497c882f02d60a3c304831115fa30dc041416d930201ec581818d02e2065c0b6418d80da05ac8e38aff062a01ec5818b050106184c424417182d601b416c8dba80f701b40b885d902d601b4188813d00f605be1678a0080f705ac03685cd0bb22b1c4e9807305b62bfc54581f3238e06bc77a81471d7d01b603d8aff02da06340b78b0300da020a0c6c16f160608a40c6808300f62bfc55a88b30332171c57e819f0cee2b1c03d8aff02d6139c74889810032125409292ef024614fc3cb88c51609067e2fc853b0cee1a946fe90eb0d56291c8c04199958e2cac572845902d905be03d816e831b01ec2e78afe80f7063458182290b42063458189a5105e200c5828ab50106184c2d48043109207a455083150d2201ea0c9c31517f5063658285d9158e06342e98afd0106184c0c981991b16212c3f9821f1132232456b419982d60c545fd8a9883272b1c595845915c906365458ab5160a274c0c1c0a5010505f604186a5213105c67c2898082db171c57e416b82d62c0c0b6816f8b9a2bfa0b6c16d02d6174c581416d81062bf499f816f212605b4550416f944608842c5933f100a184c582416b960a1a8c511808302d617f40b68fda82d7288c0418aa104422c140b5867b165643ac0b78afd19ae1a5c19591a5105105be511816b165643ac24b906f217d05b685f801121d505ae04185fd0ec62c120a2caff160a26944148827231a248491d8aa10cda231c7008af11656125c0e0808281af2b5c041857b0bfe2c0c5828b6b1f9d01b685f8acd10ad01ae69c927908ad019602a877680970ba44d0404980223012022c04b0092260c012806b008a01260b78979009226242c585cd130a01944b2404b8096262c4bd806d0ba605ac0a2898480db012c4c5816f12f201b4041404b81ae25ec0b7804a81af06044c4804913060094035404b884e012c4c080250a6e260c02485031311012e4c58979084e012c4c180d70ba6262206bc693010626244bc81710092260c01289810cda324c41488311356))) (q (ReplayFast.packedGroup 6 0x27e4d18aa880c3027c056806100ca0b946dd409f8032027c20f80ad00ca028c1d980c504522c2a062c0ad018a018408940c580ca065a056c0a3092a1a241fc84ce8147175465d80a300c22112051c3a30d96169465d80a31666130a051c01907461b2c2d286c100ca018412b86d703d6028c02982e503d5028e8bb82e680c31694032801901460e8c65d910d0d9602b40308999018a02e42c18c5f01a6075c08283e70dae0572069c6c10d96006406983e7068e4392069c01904ae0d1c17e40c58d9600641eb818911a2095c07c87e880c30a3c24a83450b4a4d4405183a30d96019400c82c5018a0f6c88680ad045217641718b11175627fc0308b4c818b12541a285a526a209ec0518cbb221a02b41d186c100ca10040a988110bce1344267865d0716314c5e5817f04522c445938bab01d102b68d3915b09a1028e2d280a3092a0d1400c8609184d028e05183a7092a0d1400c8b49013e0ecc24a83450cee186c34686890cf2169409882b500ca028c0e783b320e602b461790cf1622034c86790730189034e34686891622169461783b3071a0194767864116d231ac6308c7f0e662e9a056d1c70451028e2d2806507f2459c05680a307f202b406983b300322d7c09183a7092a0d1404f806510ee2c545c28ed5035e0732069c495068a169400c818d195d02b61fc9167074e0ecc24a83450b4a019400c83ff1112065445d8caf19ae157405680d3152e4d6c07d419591120fe48b383b3092a0d140328195037a2a5c19f8ecf0ab906f662f81e2832b12e42d28065003219dc0988609067a321482b40fb813a00d2056c55d23a2163c421835307cd028e9088d251086093204fc0650d5a169435586b907460d5404f8a970cae12542f38b811cd5019624a869100ca041c05180ad01f6197c422877e81f7028c33b8065020e02b402b80fb0d2212545d440fb874632ec35c88dd04a2119a02bc107043e028c07d805b00ae32ea07dc4950cee03ec08386910c36028a07dd30b0d7212541ee83df0976125405186b9213e1adc08383c31ca6390c35580fb1d06125432f80ad00ca1a4412c877e81f7125405186b9213e02b40f488ba815b028c083806526164bbc23a80ad01f60f740ca86b50d56390c741856907a9065698583dd0d22125433b81c71c0a3bbc5ca80b881f74bbc98584750cee124c1f086b91bd902b6977930b08ea028c08380650d22125433b85e707ae065435a86ab0d72079c72140a3a616028c1fc80fa814702b40518019092a32ec25d8125031b1b2c61340fb815a028c985810718b64afc4f6837910ee00d40278156815b12542d2860f1d72201c1dc82068147028c056849501f612ec82681e881f7028c05685a500320712056c5a5020e01943488019092a19dc65781bd1976243436586b9076a06ec5208b850159028e0c680a30032125407d86b70d721304116823904ae0c7c7e04239845a34e47e0422d8d6e48f207dc60900320634261824f01f608b400c8631170d08b64218cba843f028c2ed418d8c12063402884c2831b0634032821f11ba041c24a8677261608b42dc8588845b019410f88dd031a161c39b418d80ca087c34886770319087e10384950d7212ea103c0191482041c0328691092a133c64b837908ea32041e182070d6a1aac72185691d05081e24a86770286161202cc05903d107f64de8b4707e60fa2083c5d500ca041c42388dc820f1ae49b0804d0d561ad424a84bb075e0d5404f810726120f7c64b81e78aea3a0a09bc1fd1936021a083c495026d028e24a80a303ce0ebc1d981070b9204de4489308820f079c0518065092a041c09b41e780a6019434884950cee079c103847b035a0b7416986b5240210d2103c1e7195e125482680a303d3050c09341e7814601943488019092a19dc36586b90a7623741be85af015b16240ca801f184d028e0328495074632ec36086b908f6237451b80a30b5e119a051c1070bae1cda032c667054a01940519011015a0e8c3608cbb08f6049a056c0a300ca199c80880ad054a079a056c1e900ca028c0568f0905460064977910d0a7e171c5248b5514c2081c1b0866d0d2e20a406b808326b22b4a103cb1103ea2f0c5f08be517ae425a0fac1b101ad07a62ea80a283cf049c65d40ad80ca0a9415180ac8147019415286630d22006424a86771d7232ec25d80a3038b1b2c0eb40ad8a76183c22a81c50932049c7b9406580ca0a8c15281e7012e00d4331834d11a20eac00c82910159079e00c8065054635543bb40658032016c03241c58032125430780a9045a015c12a41bd874e32ea0dcc0d702b706ac0224039807227ca025c2a5005e1a44025937a828706ec0144113935a2652014c1b900620074014802f0d22050c5a792bf253e044c3d68691054a19dc94f84a10a7616e40ad41438cea06e400e8029005e1a4494f8113108e050a0ddc69107f24a7a0dcc02f005200c443b801d0d224a7c08983f90d224a7c25082a5141a1f643d68de48313160490c414f810617f450d40f981f210020a3c579104104fe07188e7095207440f6409d838a0c248f0405380a61764373868905be027413385cd0311027637389cb013a0b7c022813f028e273c0f684dd1d762c84006837912023fec2e685d321363b2c6408cf71362188c7e18b9c828f272c74888bb139a01ec24084e303d1) (q (ReplayFast.packedGroup 6 0x18340808776838b1754282860d0c621b0c1af82568203040442141bd962203640f981b1166106de58881af93b607cc54941ab8f5e035c2a08ab300862a7a082c9190b55025614786eb062218343f582530b8e025408090e4812b17542e3860d051e0a345968915012a1d2c8e34095812a18341478b2d0b8e2454012896d09a10256375860d0cea0c4435586d1012a0a3c97d81050de505ae0418a270bfa05ac04186a51fb62c4a0b5c0250a5205aa0cfc6a716d903061d780c0832b0044050418d830a20a433687ef0ec60cca0c4c4e115c906160c282bf0312063497c89a5030a1a6c28381950e0606ac5f88c19033e2ff20d5c4db1852315c29e89f0832b00940328f0903ca215a0c6c185004a1a6c97c8ac909b6314445d8f0926160afc05e41898b9e26920c2c69b030a01940c484e102d506260c486970cfa4be40c6818925f2172c568418d8baa30520c4c18500ca1a6c34b867d25f20624270818d0b9e29e40668c78831b2b240668a4c831331b40668a6e830b1a6c34b867d25f21a4c5e785cf171d05fe33b81c7237647c425f41738c1649220afd0a91221003e00781ee82bb003c5f94141801e112a091c00f1269047e0078720823b003c95840fb801e4a0a07cc00f135d02d645d87a503d102c6029871a8143077c42b40958a6a1c72049cc69141207cc5b04091804a433a047cd491942052468f407b804a077a020cadf014228aa009c5fd08fd003e020811d0026247c05a88290f62003c058892c801f010408e8013123e17fc03d800f069208a40488095011e024c3f9877d0f6203e41c688650b1a10fc46085770c8e148434782fb1276208c47f40f98fae03ec67e80f881f70474009891f0122025424784971276148427f40f980820474009891f00f6003c1a48229019a251c446818501f5004e08e804100f6004c07c411d808201ec00783490452024404a8083175a2024406882b0fea1f7497c869711320e3475c811d12662c8c23781e0823b02540498b2b1f8d03ee032892c8083003c0208953004a0572020c07b01f6202441592f90d2e255c33e804081f701ec0078349045203ec460868f0d4a19b40488095012604742e38957123a4be42fd88290be61df43eb85770c8a331c8ca88f712720a843ba82011255047603d800f069208a407d88c1023a15dc31d86470d2e20a43be87d70b8e003c04880950126255c90e88f7002224e459186871255047603d80fb1182025404985f30bfa171c4ab888b1faa047c303800f01220254049877d0fae331c47b830f002224e45918c951256090c4a240fb801e025404985f512ae00940d8894e801f003c05ac07b25f2234a020c5c71181003e44e800f008102c604a808f0bfe333a020c829247622e45d68082801f03ec00780b1002201ec02086050dd602d487281058b8e040205ac605051e0c3412940b190521f5c33a86050dd6237c28d802501ae024404a88a909fa1504469400f8cea181437588df020a18142c580b5001e025404780931f46171c4dc80b11dfe109c224912b0202448c93b904707e60e840a0900c820b047402440fb912e20a407d802510521df406b809101260bec17c81ab052e0c54612804481f71df404880931126132c44b40f99dae33ac5d6407b824601ec44188cd0ba621c4047815f1182477445c407b91a623340b9807b119a1b9407d89410122025404980f9101e20343c287dd03120094082852309fa14fc31a8fc70bf644c448e410581f6233433981050122025404989071272331c7e388ef0a3614bc3ab891681f3233437280fb02fe03e40c4c091012a24ec2918b2309fa24b429f856a81f3025404980f882ff233404a80930fbe1f743c2802501f203ec4668673023e04140488093121224ec4a98cc70a4619bc47f883b061e17fc13b891e82e706c409140fb81f6234a098c66f191d03ee0418131020a03ec0488093112e331c44e40fb919a025404980fa82bf173446641318262048a0aec1b1128d04c618781b1119a047c66f853100f5048e082889c823f042c93d410f823e0112082c053119903ee3c0880b01f317d42e688c081a706c45e040cd8c0203340e880c506ee0e340e780c510ae3ae45de8dfd0d4e1aa44e88011138d03363008409018b14a406b40ad866a098a051c0251e1214dc02a85f1226206dc062405580ca0b8c051806100aa12e47ee80ad018b019400c867718ea107a056c0610146019424a80c5015a08a4863810f17ba03a43388b10815b02f430a40558146015403080651e1202b4092910d018a03340698bab01d32f0c0d88c3881a7019411440cda34e09d426891d1010d03165648197181606c45dc40bd86f230ea051c061092a32ec25e8cd70a36028c26880bd071a0de41ef83c300b6215c6338b11219e031205ec4d1183a1332051ccd7197622ec02a806100ca474405181a11746178417340a380c222ec66b849519764afc02a8065003205cc2ae858f22e219748e982290179015602a82fd0192018424a80a31e12443443a91708147019483982fd24060334030801918764bc41bc841f09a214fc24a861500ca08a486790c71622449c3f78c73109610f40874055812e018403284951176034c1738cd71976028c10a8c5b00aa474401a83791e92176a069c6d702be1b5c11540c59916086a056c113032e2642051ca511975) (ReplayFast.packedGroup 6 0x19cc362810110ae223a00bc017198a011c6564017807e00f46d8400f804e005c02f800f0c9a1954169835320c9009e00786530b7a185200bc05f001e168433a801703be173c316806f06a60bbc0138085030e19d433993410d46021a042cdbd1aa636b46e38da108c20212043c6750cee134c0b5402780be0d4c07b867503be003c32a86730cee207c41f85bd0f96007c01983c503fa2eec9a08027030e0c840cb8aa280df003c2e780f70cea005c0ef86730cee36a49a0819715ce136c71f405f80be005c28f867305c619d40ef8da914c6009c8fb8187063a38ba02fc51f0caa017c138826f0f0d017e33a8017249a077c92d8d8d05de017c06e8cac80bf005c329800f0bce03dc33a81df0e220bbc33a80dc801f003c33a864d0ce6194c91b85da80574d04693400f810e003c33980170cea077c46c937905d2038c0a88e3e801f19cc0438675002e077c33b800f008a4d04656814b1879003e00b802b0ce619d40ef882d084e003c6568da11b7a36a402f862d0bb603c41a98dc707c636b413580d8801f005c0158087012619d433b818700de40cc03780170cea021c07182ad0056137c00780fd0006295405640fd8056193432a835305ad02b600b8675105a083405687af0a7e44c406689b0815b083401e826b1e8a1d3c93587a70e0a1b1c33a86730d8a176c72983e31602364c68b83d91cd9003e33a8017105a109c339800e80df005c33a808701c620b42138673005619dc57384df00de003e6588cbd00c60d4c31685db1982334466e83e301ea1794134800e80df005c33a808701c619dc57384df105a109c015805f1c7e0d4c056807300de08343168dd71be2379c13680d9831e003a056c67513a9024e339867503be0b9465e8da900064d04106819713a9021e33a8017015a077c043802b0d8e19cc65b8093268236846de8dc10ace0362049c62d0d8e32dc33a801703be04f433b819701fa04b40498515267d024e33a8da10ace024a096c6750cee379c28a809281fb19d40ef8e811c7e37046f58cd51d1e03c42308353004e08340c3803d04d605741938e50815b021c015801704f619d433981df05c633340018e3b1b52009c01e820d14c63e840e48e4b030d021e01580170d8e19d432a86531c9a1e1c0ef82d904e24cdc92682ef26122e048d686750ce6215c9a08a1101d100ae00b812d04de1934329892901fa007c015808723be082414a9205268a02b2096cda304de005c33a864d0cee194c1048205055a007c0178033099a133c64083e3029e04b40a6828101c6354c0e08d26829f19dc94940f781ee062456541358632150435983d3186207e43c2863f026a0bd207bc14f01ee3e6c0cc81b7045e2b44340817d06920c44041857d0c2606f44338ac503562b245a985f9047623b441c8c4f057a13c44e586f9033a0a3c57581be837b03dc2e9808302fa2b042fd8ad10c2606dc340819916a620f415e417d810605f44e587ff037a2b446108a8282fb03dc2e98ac90cde06640be41bd95a21a040db819901ee174c5648b53039a020c2fc81bd03260af20e6cad1038b184c04141bd953a0af20dbc0f70ba606647cd8ac91396051c50d41ab8ba603da0ccc0f7175e14bc2968ac104062b0a0a7c0f70ba62b4404181891596184c2be814f155a182450d86cb0d6e1b348c98ac115923e6c4e58a03028e21ec21985588313173407b414f80a603de567814f03123e6c04180f703e22b420c4cacf029e3e6c35881891592065c0c28829010606649718ac28333301c0c24189804a053e5d78acf031219b47cd8199030a20a40a787ee83332b3c7cd8a830cfe053c6bf4189831200a45644189959e19b47cd8197030a20ac5d789210ee105b63368ca882d7065c595823e82c7136c0c4415591e215c2086c66d0ae1040629c8e5281cb215c0e7818510521fcc442828a81a7020c0b58747142902962fe8082812f1a9c194404d9f4e035a01cc6ef01c900a62e980950052171c01c8097004a02542e9804d0b8e01945958fe522523ea44d288290fde01b4041810d0bf6034c5708aaf0c26010a04bc0290b3207640ed86750d5a05542e98029012a08a42e38b11009a16740ec830f14920b8c0d78002809b04040128095005202940b1804d0b3a16640ec81db0b8e19d40328c1b165631bc0c6909d02da0a5c38080970136113a0b6c18510521df404181ab18b2184c2ef921d1549058e052804d005216640ec81db0cea055674d8a3c8203174c04a8025225102962e980950052171c01ccec705c6000c11481b68053009404a85c70ba6040405282290c1a0c3c01485830d320b8c00181bd007104060148c550c1a02941878a410202160402485c7089e02a45b881098baa1f62014c60d0202029418785d50ba602542cb83b70332055440b8029021204aa0aac0250372025408080a50c1a0c3c52083bb075a2c540cc85970ba605541718a3b02da0732052c0a500321dda052c163014a0404054809718aa2dc42ea85c70fb1058e00c8101089201341e48631179902962e9809504522c9c19f85d51232040402685c70c1a19d40528f030c62091c66186d1088e0b8c8a39149194e45140118f0c814b171c30680a5179a3002052c5d3012a08a408085c7162200942ea822902c607145e789a716a2487c0528c16838b22bc01c41018baa141400c81c50b8e)))) (q (q (ReplayFast.packedGroup 6 0x52c42b81cf1109052e0a582bf002e1a9c0cb81851052162c33680cd11861fbc53481b10bdd052e2c58194829306c450c4123824607520a2c6ab22b60b520a0c08503c504e62d885bb00ed04ce51689dd152a2afc1098b12825b142400b4123930e2dc208fcee104623bf208cc1ed12c904060b4840101ed03f63658a06800b00140a240f9800a27f2078c005023103be0028a9081cf00142dc40e3800a2fb206cc00504ed0356002875c81a7001494d40c9800a4a62063c0051835030e00285c0815b001482b409b800a110a049c0051d25023e0029200811b001449b4085800a071a03cc0050da101de002866a80eb007c010858880df00fc2e3803f005201bc07b802502c619b45b78695105220bc40180d7010601c44d5916f01a501c64d589b080df00fc037807100ea14ec472927702e501d601f806f171101c611486eb007e171c30282931cad01be014803e80bf3be4046403f832e003601f800d151900fe07b8005032e2a3401f8b0d25f220a43be805f105a289430385391d262a8c035c1330105017e00286eb032e2c3497c882b151a0c4414786090f92005c023803d00d2104c55140478cda2b64145896e807f00143758b0d25f2209c8c686a301ae00fc188828f0c12152c00b86ab067a1b44573853515b20e541458174807f2c3406b86a30cfe134c10e402b875e0ef458b4017807e00ac00b804715f2274434f8a890b9a2bec0c18af4809f12ac07b404d873203da023c04d009e011a00bc0170089013e15f803e809b00fc0128af2808f2bec0f086a30f86243c56a401d9d7634e4904808b0aea3fa400e80c925f9005e00b81a9156500fe0fa802b9566005e041805315f22bec00b8a210056035c33d802515e60e444e8403d800a04e200bc03d002e014c57c8185105202541478af3007e1e54041403f80a62be400b87c315aa17fc0c6403d81ae00ae2af805315f22bec33d86a321d6020c5e981f10bfa2bcc04a8a20802f014c57c819715e602545108a89002e2b8c01280d715f61a8c33f80a51b05005e01290eb01ae02545108afb002e2b54013c02709c2175407b40278c06457200bcafb210a171c54f8af501aa2742007c1d124a10036156822880131e3c3f3811f0246018c15c4005802e00f4002800f0d921b1400684830011003698e80048013001448c8005001a009c0a98009005600fc07380090cea19cc9a0403f801e349c699823d000d00ae3398a2a804f00240068005001e19d436486730cee1b141678d3904ae040c023802a801319dc308803f0a7e01343d781d3007e11e400786c9009e030c0138008809f00fc026811b009e017c00682d9000a0204308853f0f5e1a7455f80c7001e39441a58e2880bf0014040800f0d921af43398a2926960882027c04d018e001400786750ce638a42ed8919263a16842db8d151b8218846f5404d801a001436386bd0cee00f407b804d02a635242ba8162809b001436386c5059e01ac42b403f807e0014326865307fa1322023c0050cee054c095403fa67203dc33b816300990036006803d800a0ff464f400d9c7600f4719800d1c7d00f671d80f7007a0f94718403d800a1b1c33a86770d8a013c1df83c506f62464229400d800a00341fe8e3100470fc407b4005800a327a00bc00f0d7a1b1431940098d8e193c04c809b019e0dc2002c06f0a7e003c33a86c90d7a19cc36280050c66184400481a5007a32b2004c005001e195436486bd00120d8c3c38ccc801301c435e800f0d8a18cc2e7800900dd001603883e3001e4d0c1fc80051cc638a401f80171b820214023870d0ede0a0c7074017801e38a403885cf07c619d435e86c503be070c11785171bd5001603883f90cea19dc0638005007e005c4978d3a800b031c038800f07f2173c9a186bd0d8a19d433b80230e0a49d400281df1dde070c11780931cd2003c0478d331a8a27646954005801e1af436286330c2201bc29f86750d9219cc002803d849e4d043d78186800b0014063806f1a4e354c0a48b9b262e35e2011c07107c6003c33a867700ee04f40a4808f1ab60914023803c800b01c41fc8075018e003c038934307c619d433b80230f764b84002807700f204f4047824500bd01d600786bd0d8a07ec3194023801e01c49a183e30cea008c0ef822f000a024c03a807107c6003c7128d751c41024e03883e3001e024a002c00f000a00fc70d8e5f1bb639746b1845b04ba05240a040939c36145c6ed40758a2e378c6ba8de68047003c038934307c619cc00b805f00f21c1493a8093004602b46ba8de71ad605444368075055a2d6c71d40ad80e20f8c02f80790e1a1dbc6dc8de3082a381a049c00f00be386c72f8ddb1b6239746b1845b04ba03e2038c0ad00e203dc04983ef07ee39b2056c07101ee024c00786bd0d8a18cc0069334812701c407b800f0d7a1b143198cd107d60fc4664800d198901c666a806f001e19d433b80ad08ea03647148e63077e2ca41bc8ba5084e34545a786ef1ade352404980711b8103662a780f6815b39c407b83ed1d01024e2de805e80e308f40384023801e389465c80231c41021e2da85da810b003c32c406f8c9a194c266405f80be01bc656820f1b4101be10889f480bf003c65c8da7041a373a023c2110df500f60078da701de01dc0a48d52804f1b2432a8d81001e277c363865324e6) (q (ReplayFast.packedGroup 6 0x1d4021860900220c3c1818297054201bc341831d102a028400b80ef03e90286021830f0d5a30c424880d7083e01b204ac095020e02844f180e48143025408385f10a46005a04ec01901dd0256296806c812302ac01d4087872e03da02dc1391205015e6258082807b171c006813911f900ce0b0935c8023004401980a500220004014805480230c3c3048057049e09ec0088033062a020c01480e70079015e0088033039e020c01480010069012624080f6806b003407486fd2121004602b830f00522d7c0088eef11a2027402480350152016c2274057810600a400685f9061e000400880170d4e00cc378827b1fca2cac02b40638052003201ec0010d4a41cc050803c80af0c5401ed1a300e9000e0a58002807304bc51840338c120c3c07780170d4e1ba401e80e5004a0034356841f010602442bd810317f100060a68063051e0254375860900ae00040a68311051e02543048039006615ba031c3110c123e4c08240578c66021c0804001829a015c19e8311029e14dc20f80d3010605348e38001002e0c4414783490c1208bc9328a9701da246471e874d0e8a1da412e8063081603cc5fb80fa829f0cf40a6828f012a1bac30491c70c66176c2da8e850ec905360a6828f0dd61824319847708f213420a6c5cf051e1bac3048633244a471a052c0290106003429d83a300220294625400d801a2c2a0a5c00d035d05260069128812300340484041801a0102074c00d01d1027e006809e82270034089412f801a04ba0a0c00d162104e60069340822f003480c410d801a4162083c00d2129040e006934881cf003486740e5801a30ba071c00d127d036600687d4819b003427d40c5801a040a061c00d14fd02960068c5c814300348634097801a2492049c00d119d0226006894c80fb003456f4075801a2af2038c00d155101be0068a9280db00345764069801a2202023c00d14d9010e0068b18807f0034515403b801a276a013c6ad054201da00ac3150dfd003601f803b001a041c01d8027002a003402188fb0371010e01d886b0d5600fc0068b1f14ee057a013c027001a025400b803f030a20a433680970076003409d8cee807700ec01fc093001900ee013800d012a0614413918d10521f5c00a8b2b0cda3e6c041803f007601f43f78a1f05d6020c06b8cef0baa12c400b8869093a246c2e38a2707c210f429f8cbe807f020c7cd9089145900ee04180d7012a0614414866d135623a450b4027802a0034013806d0052020c2fe8148804f08a400a8027217e06140b68828804f08a40c288290cda009c0c687ef00223ea2013c0c5002b0094006c00d0142010c01d8027001a169400a803e808700ec00684d30ec500ee01d85290a46005c021872b1865010e01385f101ad00560c2882b00760aec33680150ee1009e01380470a5a010a023c03b15cd010e01d82d0804f003401d80a514490036006803b16190036041806f00761824013800d04520c441478068804f0064023860900de010c147802700d323d42e78611191a1ebc59c853f053d009e30480ef004e1faa021c60900de011c021803b1545010e374803b00862ada013c1cf0dd24be44178753004e1a4c468807101b202242ed821904f601a43088625070a2122038d2f9105200ec5c180710219011e03786e90c124be4415803b061e00f40778047002d01be06b807500de08a414783110dd6182497c8827231a152c00b86ab00f214d48e392110de501be97c8827231a030c18a91fb0a7e01d40378f91002d030e03a806f002e1aac24e85290ec6039443480cd01861e1c0e581390b110336304801916be1d8c00c86ab01ca14d42fb807914b602a40ff406fa05601bc18a803b00ca471c4434075a5f2209c8c6882b0cf600ec15d830f019a0a8403a80172602417c2ee8bd280eb03340c980cd0022215c15086ad25f2209c8c691fb0a7e1a4424e80c3028232fc0738074819b08a49508229107a2122038c03b051501be26b8c9310521f5c3e28116804f03340d889c90296009c2d2806f030a20a407180cd0cda01c2013c0cd0a52038c4e689dd0052009c4d8414b807627544ee80cd139e135c3368c93105206c44e48071812a01c404140e380762752066c0d7007600944ea40938baa01ba01dc197012600ec42b4093839e22840c24043830a20cc3c98d3121da010a01dc197030a20bc01d860f0106052c27780cd032e061441487f3010617e444c838d01260044119814c812706144158093002d03360a58197010617e401d860f0a7203bc07180cc8297006401d40cd830a20a4336806502a9024e336819f00d900ee0418197030a20a43f9858b1dae061c0a58197030a20a43f98ed7039e22641c6923b02ca181c0ae80cd262600ec0bc8093029d05760a5819711d219ec0ae8017032e061441485f90cda231c50b415d8296065c0c288290fe63b5c0e781650bf21a945e980d70f2a18b42a9414b8296157c0668148829f100c59289c6829b19b43f787632235052e2c580d709a605340a58313032e0614414815d0cda053a0aec6ab01b1053e04b8016829b065c0c288290fe620ac42b81cf044e053c2ff8595073a053488b9029143d05362ff866d0299053e0cb8857039e089c0c288290fe6162c1ac8d19143a2b6c814868f0f860b0488b414d871a25bc78880168297065c0c288290fe6) (ReplayFast.packedGroup 6 0x10c024819b10c201c428c8cf2803f32ec001c003003e16741d14003803e008400a80050b8e050401183a3004e0b8c07580cb0412000a013c021004600a424a86050182171c938865d000a1bac02f887718023112011c021002a001402288ab05ca396a00fc021002a001442384b90d96167c05286cf0052007c412802f054e478464392ca803f171c0a08029010615f400f40218baa173c00a814100c2025409c800d0af2169406685930085007e041806f007e010c038812f006d006e09c91c2802b176400a86890b9a037a00ac0050d1202c400a8019024a12542e986890c1215140c086b901aa309a00ac0151262006a00ac545002a014c2e980050d961b0428d80a50a761a9c18b86330c22088c41c918d13ba27243ed89c4802b24c402985d301ba005400dc4950d12014c112924d0a8a029407284cc802b00540a98e26802b174c0ef80150ba6077c24a85d90d12006c45780e90046133c77081810179006e39d84950d120014064808d011e034404d8876802b176477390e101de434c25c8544800b00142e9801b25de4c2c23a801505b202fc00f83a30d9e029415780e4803f006c00a8005017e4bbc985847509ea142c16c813b07660ef41d78159214212e401380cf0065006e00a800500ca011400d83b3076e0ebc93c801f0c9600ac010809f02161c9c069881900ba0514681402b8132171c044809700d2029c5388141009201cc01a4021800a1a4424a802b0b2e01da00fc0b500370014302849500ca1a44002801b003e167c2bf8cbb003600140848126803f2c7c0ee8127010a1ae4260401b800a17543d28005077a005403288e9003e006c0288cba803f00141de8065003e209465d401b877a006c2e381410c0a0084022802d006218b401a8073007500d60418f431e02184c0614031805a2cb44aa81008037171c3028045013a045c039801b005b140491f808a8037006c7708efd1d3e01f411b8049008d006e07b80411d4201f480b8066802b001400a801f003600841de87a50172044a00ac02d11760054089402d800a1a440328495005a04440a180310afe2c7c3504031805a0054025402d824e005698592ef0f5a001400a88470d22125403b82a30292024c51c40158baa001603280050d82146c29b801500a611ec0168045006206cc06b403194c623f2016c015000a1b0423d80530a6e264200ac005014a14dc35c8691092a0054151808f25de4c2c3c384750346039200ac00500ca1ae4348849502fe001405285370d9e1254016803500b20a8408992ef002a0c149654015802a00c405c81bb042901669b592ee806b1ae4348803511d24dac05480ab197e045406382d701b616fc0784035865e0cdc055402d800a14ec032802d0c9602cc65d402d80ca04e4002853b00ca0294367802d0da601c2016c16700823dd200ac093003600b400286c1092a11ec9b285d90c85001665780150746016401a847b26160fe4002402787464c2c1bc86ff026e028200ac095004e32bc02d808107464bbc9858125071a14fc1bc8015195e01940ef815302721cec04980a0810332bc02c8f090371005606c90730126010c00a808080b7009c06c800d074608d40a08579071a01942d280cd012a016a013c495004e031478492ef053a4c2a062d073018a08d497781410a7e019404a803f008604a404140c58d5a024c05081b881030034031881d0fee1b7c31d858c80ff014c384806d01f204140298709018a041c1ba8093023e0c3408d8157010201fc65b86d50aaa03840d08c89024604e443940e181c20cc407f411f823626e40ab41078e12014c062894300a61c2406282d900de01c4376804306420dd429f8783014615d2082c053000103e6384810500a604f42af80250002003409c803f03be180415f83bf01c643542ca87f90ff61ed43b3806d008201f4090817104823e3c07c89b31232047a082c70900a60312003c041000d00460088138804f1a4401341038022040c03e81f5007e02540128043001a1a8c09887670f3e00ea081d13103e903ee1f1848c81ef0f9407b40f988fa03da077c3f501ed01ce03980f681db137407b40e987ee03da073c4d501ed0396275855c81a713ac21140ab89d648ca054c4eb02ed005e2a88016814b14cc00b40a38a62005a04fc6ab002d027629d817281371a340fb40359f0a06b2019cdd90ab90046008807100661824041812f0282025404f8017013a027c00b86ab005241cc02186a30002018c41c877b103a1ecc3f7884b001a15ec03a83190c12035c00c849d006a028c341806f013618a498a40a3800201d4021831900c61a8c01490730fde212c3b887c7001a47d440a829900de019403685630aca149405280f6806b000403a804306320064019860900520034031863d0c9247d417b921d0a7e05842f48d9110ba01f408180352182281204fc06300861a8c000802920e620743fb80750632027c06b87590269027e0008029001a028c03685cf114e03da019c00100ea00a483980430066004403883190d46018c04a8839057a027c3c840338106000403a802920e6003402186a300c600440388319012a1fbc41c88ed057a212c3bd84030dc218fc29f803305ed02961ed9309230601bc29f868310a1018e04185fd0bf2018c01f40a181f2124a008c0830052000483986a5001a17e404a87710af6))) (q (ReplayFast.packedGroup 5 0x19bc00b813d0d0607143518039063a22f4009883904961b7c3b9826101e611b40c8811d00124a4430f90930416479415c829b25b5004e0018012807307140144005838a003454740018002001201bc0450352011401580370256009c0dc802f000e01cc076801c806f00dc00683cf0022011408c827f045e239c09f8f0b0ff61d546074037821e00aa005c00b132100d600581328067002c5ac403180163162000c2dd000100be3728000805b1b8c000402b80162ac2014c00b1571009e00589c8804b002c55b402380162afa010c00b1501007e0058a18803721fc546401780160b8400240139656148c009401583520112009c12d000100462e98000801b1734000400b80a60002003c5d9000100167138001800600140008007165600447f28063002a005c0388043007e035c359878500d601bc16c815a800f007c01280050002004409c800d00c6004c00d8007131e04ac1e382d902a60dd408082ab0daa173c1e581410016308c52f84b6800f001400080250272077c009801b00fe157c1a48ff91ff6001c09e8375196e028c9b580f51fae062c0da873f0f8203ec2f584ad080a3fd431c8ff6800f001403f8025000204e40ef801b008a001c7fd80af02a23aaa00dc6eb0ad1004e15f8025000a00040ef813900fe038c1df8ff3016601047c74011812a0014000801500220014000807b0022004c01081cf0036171c00640139fca0014000806300260502010c005000200442ea81de8027020c08680388023004459580430d4600140008021007600fc00681470282004c2e7801a8043004c00880d700da175407390ca8027001400081390b8e050402186a3002200fc5958fe500c62074405801f01060434009401f800a000400a4011804a0044002807f1fe2000409582bf145e01047c6401b80da018c5d8804e802f036400ac0430d46000c03680631fca025440e87f7002a006c2e785c7001a04e400b401b825e050200ac063012a000c7f280430d4620e43fe918d002a0c34041801b0076050439a82a10e8e01ba00dc0950079005e0268594802b000c002cfe500ea018c04a80430d461dc43e38003020614fc03680630362035c0128017001a0afc05d849100fa05ec0d34003802a0254001800d000a008c47e4005802a0014001800d012a015402b8eb8800b001400a8eb9071a000484280630035001600a8003001a008400f80048037005406c80950006006c0064005812a0012011c015000604e200fc08700f900164d4800c800700140108003117623942e38caf014a1b3c0148015003e192c1d7838d092a49c432e806f02821a9c01d81f3012a018c06b807d0082) (q (ReplayFast.packedGroup 4 0x600380030012002c06b802f000a003c0088b0d03062a34000804500e6239c095801c8017004400485a1001e2c340e2800b00022a3400d831d0025002e007855f00150016001800f00222c3457380050002011400380ec800b00240078a8d063a00340028b070036004e3ed80b7109a191c243400f8012003c0008014801f005c007860900260034589802d152a07cc00c87f10ff61ff43aa872521da085a00cc0030026001c00f8aee802f000c009800715de013400c8003001a004c589800700e601140008a95001e2bbc02680090fe21dcc94780171351003e001800700262bbc026800d001228b401a800f000201cc02240138026000402281a90011003e1b48751001d005e001802d0a3602b43e640138026000c2c580050012001c00680170fb6212c42687f310021c94574801f809a006644c8082802f000c543804d13510026003800900220092004c00d0052008c0018579004e00ac0268009003e180401985950fe21ff40e28f830042000401b40098022000c0128083004e001c015804d11321fc43fe857b001a00a40188f830042000400b80450c5a140400440178002000c0228609005a0094013802b000e013403980ed003205bc3c58f2d00f21c641df844901f9002603980ed1e8d001600681c5160e07144eb80051242) (ReplayFast.packedGroup 1 0x6002400286a30002273c006809113ae21e44e682bf03e900164ee80018002003c008800d160d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40997 : (runProg 6 (evenMask 217) (s40997,get4 s40997 0) p40997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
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
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h84 h85 h90 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,Z7099,(R u1 Z3 1)⟩,⟨Z958,(R Z5155 u84 84),Z958,Z958⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5683 u117 117),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u62 Z2790 62),(R Z6464 u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z185,(R Z4184 u84 84),(R Z7336 u85 85),Z185⟩,⟨Z1203,(R (R Z5314 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2041,(R (R Z5871 u117 117) u127 127),Z2041,Z2041⟩,⟨(R u57 Z3029 57),(R (R Z6674 u104 104) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,(R Z4408 u117 117),Z7599,Z387⟩,⟨Z1485,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1485,Z1485⟩,⟨Z2323,(R Z6064 u28 28),Z2323,Z2323⟩,⟨Z3339,(R (R Z6824 u85 85) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z4792 u26 26) u90 90),(R Z7827 u108 108),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u65 Z1698 65),(R Z5520 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z6248 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z6924,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3837,(R Z7158 u104 104),(R u65 Z23 65)⟩,⟨Z1032,(R (R Z5200 u26 26) u90 90),Z1032,Z1032⟩,⟨(R Z1921 u117 117),Z5711,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2849 u56 56),Z6510,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4266 u26 26) u90 90),(R Z7378 u104 104),(R u14 Z267 14)⟩,⟨(R u121 Z1274 121),(R (R Z5333 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5958,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3124,Z6724,Z3124,Z3124⟩⟩,⟨⟨(R u14 Z458 14),(R Z4540 u117 117),(R Z7654 u85 85),(R u14 Z458 14)⟩,⟨Z1566,Z5423,Z1566,Z1566⟩,⟨(R u62 Z2356 62),(R Z6104 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,(R Z6851 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4860,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5562 u117 117),Z1735,Z1735⟩,⟨Z2613,Z6350,Z2613,Z2613⟩,⟨Z3645,(R (R Z6972 u28 28) u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R Z7220 u75 75),(R u1 Z41 1)⟩,⟨(R Z1102 u30 30),Z5236,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1950,(R Z5742 u127 127),Z1950,Z1950⟩,⟨(R u57 Z2942 57),(R Z6558 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4295 u26 26) u90 90),Z7516,(R u7 Z316 7)⟩,⟨(R Z1366 u28 28),(R (R Z5352 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2187,Z5994,Z2187,Z2187⟩,⟨(R u126 Z3202 126),(R Z6753 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,(R Z4647 u127 127),(R Z7719 u108 108),Z548⟩,⟨(R Z1602 u127 127),Z5452,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2404,Z6146,Z2404,Z2404⟩,⟨Z3489,(R Z6875 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z830 1),(R Z5071 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨Z2658,(R Z6386 u108 108),Z2658,Z2658⟩,⟨Z3696,(R Z7022 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3992,(R (R Z7274 u75 75) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5276 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z5826,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R Z6612 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4340,(R (R Z7557 u104 104) u108 108),(R u71 Z333 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5372 u26 26) u90 90) u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2259,Z6029,Z2259,Z2259⟩,⟨(R Z3235 u64 64),Z6798,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,(R Z4732 u127 127),(R Z7771 u104 104),Z599⟩,⟨(R Z1655 u80 80),Z5488,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2459,(R Z6200 u75 75),Z2459,Z2459⟩,⟨Z3525,(R Z6896 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R Z913 u84 84),(R Z5090 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1814,(R Z5648 u117 117),Z1814,Z1814⟩,⟨Z2726,Z6424,Z2726,Z2726⟩,⟨Z3750,Z7060,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R Z7103 u108 108),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5172 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R Z5689 u117 117),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6472 u85 85),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z191 u84 84),Z4224,Z7346,(R Z191 u84 84)⟩,⟨(R u120 Z1212 120),(R (R Z5319 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2054 u56 56),Z5898,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6688 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4455 u117 117),(R Z7614 u108 108),(R u1 Z402 1)⟩,⟨(R Z1498 u85 85),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2332,Z6074,Z2332,Z2332⟩,⟨Z3353,Z6833,Z3353,Z3353⟩⟩,⟨⟨Z705,(R (R Z4797 u26 26) u90 90),Z705,Z705⟩,⟨(R u65 Z1704 65),Z5525,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z6262,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,(R Z6928 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7164 u104 104),(R u65 Z28 65)⟩,⟨Z1046,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1046,Z1046⟩,⟨Z1925,(R Z5716 u127 127),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6518 u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z292,(R (R Z4283 u26 26) u90 90),Z7387,Z292⟩,⟨(R u121 Z1280 121),(R (R Z5338 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z5966,Z2140,Z2140⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6732,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),Z4562,(R (R Z7669 u85 85) u108 108),(R Z488 u78 78)⟩,⟨Z1574,(R Z5430 u127 127),Z1574,Z1574⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6116,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3427,Z6857,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4867 u127 127),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1741,(R Z5577 u117 117),Z1741,Z1741⟩,⟨(R Z2635 u52 52),(R Z6362 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,Z6986,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7240 u75 75),(R u65 Z62 65)⟩,⟨Z1119,(R Z5254 u117 117),Z1119,Z1119⟩,⟨Z1968,(R Z5767 u127 127),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6572,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R Z7526 u28 28) u104 104),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5357 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R u107 Z2236 107) u108 108),Z6002,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3206 126),(R Z6758 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z555,(R Z4660 u117 117),(R (R Z7736 u28 28) u104 104),Z555⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R Z2423 u43 43),(R Z6154 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,Z6882,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,Z5611,Z1764,Z1764⟩,⟨(R u116 Z2694 116),Z6400,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3712,(R Z7039 u75 75),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R Z7308 u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5292,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6628,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4368 u127 127),(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5377 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),(R Z6034 u75 75),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6802 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z615,(R (R Z4764 u84 84) u117 117),(R Z7783 u108 108),Z615⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨(R Z2475 u64 64),(R Z6212 u75 75),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,(R Z6901 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z917,(R Z5107 u84 84),Z917,Z917⟩,⟨Z1822,Z5655,Z1822,Z1822⟩,⟨Z2735,(R Z6432 u104 104),Z2735,Z2735⟩,⟨Z3757,(R Z7064 u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,Z7122,(R u1 Z15 1)⟩,⟨Z982,(R (R (R Z5189 u84 84) u117 117) u127 127),Z982,Z982⟩,⟨Z1894,Z5696,Z1894,Z1894⟩,⟨Z2825,(R (R Z6480 u85 85) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4252 u127 127),(R Z7355 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2089 57),Z5922,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6700 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4500 u117 117),Z7622,(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R (R Z5410 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2342,(R Z6082 u104 104),Z2342,Z2342⟩,⟨Z3372,(R Z6841 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4832,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1717,Z5530,Z1717,Z1717⟩,⟨(R Z2583 u52 52),Z6269,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3615,Z6952,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R Z7181 u75 75),(R u65 Z32 65)⟩,⟨Z1077,Z5215,Z1077,Z1077⟩,⟨Z1931,(R Z5731 u127 127),Z1931,Z1931⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6538 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4287 u26 26) u90 90),Z7495,(R Z297 u78 78)⟩,⟨Z1353,(R (R Z5342 u26 26) u90 90),Z1353,Z1353⟩,⟨Z2157,Z5978,Z2157,Z2157⟩,⟨(R u62 Z3191 62),(R Z6738 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4582,(R Z7677 u85 85),(R (R Z492 u78 78) u90 90)⟩,⟨Z1581,Z5441,Z1581,Z1581⟩,⟨(R u126 Z2377 126),(R Z6124 u85 85),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,(R Z6864 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1749,Z5588,Z1749,Z1749⟩,⟨(R u116 Z2643 116),Z6370,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3672,(R Z6994 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R (R Z7244 u75 75) u108 108),(R u65 Z66 65)⟩,⟨(R Z1125 u85 85),Z5260,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R Z1973 u104 104),(R Z5778 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6586 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4309 u26 26) u90 90) u127 127),Z7539,(R u71 Z325 71)⟩,⟨(R Z1390 u75 75),(R (R (R Z5362 u26 26) u90 90) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6010 u104 104),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R u126 Z3210 126),(R Z6767 u85 85),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u16 Z564 16),(R Z4672 u127 127),(R (R Z7743 u28 28) u104 104),(R u16 Z564 16)⟩,⟨Z1634,Z5466,Z1634,Z1634⟩,⟨(R u107 Z2428 107),(R Z6172 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,Z6888,Z3509,Z3509⟩⟩,⟨⟨Z877,(R (R (R Z5080 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨(R Z1789 u43 43),(R Z5616 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2700 116),Z6408,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3727,(R Z7044 u75 75),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4127 u26 26) u84 84) u90 90),Z7314,Z160⟩,⟨(R u71 Z1163 71),(R Z5299 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5846 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6638 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4392,(R Z7588 u28 28),(R u7 Z341 7)⟩,⟨Z1461,(R (R Z5390 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2306,Z6046,Z2306,Z2306⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩,⟨⟨(R Z646 u78 78),(R Z4783 u127 127),(R Z7803 u104 104),(R Z646 u78 78)⟩,⟨(R u1 Z1674 1),(R (R Z5505 u117 117) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z6220 u75 75) u108 108),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3559,(R Z6910 u75 75),Z3559,Z3559⟩⟩,⟨⟨Z924,(R (R Z5114 u84 84) u127 127),Z924,Z924⟩,⟨Z1829,(R Z5662 u127 127),Z1829,Z1829⟩,⟨Z2743,Z6446,Z2743,Z2743⟩,⟨Z3775,(R Z7085 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R Z7141 u108 108),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5195 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1899,(R (R Z5704 u117 117) u127 127),Z1899,Z1899⟩,⟨Z2839,Z6500,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4260 u26 26) u90 90),Z7364,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5328 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5942,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6717,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z436 u75 75),Z4524,(R Z7637 u85 85),(R Z436 u75 75)⟩,⟨Z1557,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1557,Z1557⟩,⟨Z2347,Z6092,Z2347,Z2347⟩,⟨Z3384,(R Z6847 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4842,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z5545,Z1726,Z1726⟩,⟨(R u116 Z2590 116),(R Z6278 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3633,(R Z6961 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R Z7204 u75 75),(R u1 Z36 1)⟩,⟨Z1083,Z5227,Z1083,Z1083⟩,⟨Z1943,Z5736,Z1943,Z1943⟩,⟨(R u57 Z2938 57),(R Z6548 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4291 u26 26) u90 90),(R (R Z7508 u85 85) u108 108),(R u7 Z305 7)⟩,⟨(R Z1362 u28 28),(R (R Z5347 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨(R u126 Z3198 126),(R Z6743 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4627,Z7705,(R Z518 u43 43)⟩,⟨Z1590,Z5447,Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z6136,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R Z6870 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R Z5063 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5596,Z1756,Z1756⟩,⟨(R u116 Z2647 116),Z6378,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3690,Z7010,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R (R Z7261 u75 75) u108 108),(R u65 Z70 65)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨Z1977,(R Z5788 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6602,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4319,(R Z7548 u108 108),(R u71 Z329 71)⟩,⟨Z1426,(R (R Z5367 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2255,Z6018,Z2255,Z2255⟩,⟨Z3231,Z6776,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z4696 u117 117),(R (R Z7754 u28 28) u104 104),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1643,Z5482,Z1643,Z1643⟩,⟨(R u107 Z2438 107),(R (R Z6188 u75 75) u85 85),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩,⟨⟨Z897,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z897,Z897⟩,⟨(R u107 Z1796 107),(R Z5631 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6416,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3737,Z7055,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z164,(R Z4148 u84 84),Z7326,Z164⟩,⟨(R u71 Z1175 71),(R Z5306 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z5856 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z6656 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4400,(R (R Z7592 u28 28) u104 104),(R u71 Z361 71)⟩,⟨(R Z1471 u30 30),(R (R Z5395 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,(R Z6056 u85 85),Z2316,Z2316⟩,⟨Z3323,(R Z6818 u85 85),Z3323,Z3323⟩⟩,⟨⟨Z651,(R (R Z4787 u26 26) u90 90),Z7822,Z651⟩,⟨(R u65 Z1689 65),Z5514,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6238,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z6920 u85 85),Z3579,Z3579⟩⟩,⟨⟨Z940,(R Z5136 u84 84),Z940,Z940⟩,⟨(R u116 Z1847 116),(R Z5668 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2777 62),(R (R Z6454 u28 28) u85 85),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3782,(R Z7090 u104 104),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,Z7100,(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R Z5156 u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z6466 u85 85),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4191 u26 26) u90 90),(R Z7337 u85 85),(R Z188 u84 84)⟩,⟨(R Z1205 u56 56),(R (R Z5315 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2048,Z5878,Z2048,Z2048⟩,⟨(R u57 Z3031 57),(R (R Z6676 u104 104) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,(R Z7607 u104 104),(R u1 Z389 1)⟩,⟨(R Z1495 u85 85),(R (R Z5401 u26 26) u90 90),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2325,Z6068,Z2325,Z2325⟩,⟨Z3341,(R Z6826 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z4793 u26 26) u90 90),(R (R Z7833 u104 104) u108 108),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u65 Z1700 65),Z5521,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6252,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z6925,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,Z7160,(R u65 Z25 65)⟩,⟨Z1038,(R (R Z5201 u26 26) u90 90),Z1038,Z1038⟩,⟨(R Z1922 u117 117),Z5712,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2850 u56 56),Z6512,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z270,(R (R Z4270 u26 26) u90 90),(R Z7383 u104 104),Z270⟩,⟨(R u121 Z1276 121),(R (R Z5334 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5960,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6725,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z470,Z4545,(R Z7661 u85 85),Z470⟩,⟨Z1568,Z5426,Z1568,Z1568⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6106,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3422,(R Z6852 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),Z4861,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1738,(R Z5565 u127 127),Z1738,Z1738⟩,⟨Z2632,Z6352,Z2632,Z2632⟩,⟨Z3647,(R Z6976 u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R Z7221 u75 75),(R u1 Z42 1)⟩,⟨Z1113,(R Z5243 u117 117),Z1113,Z1113⟩,⟨Z1955,(R Z5748 u117 117),Z1955,Z1955⟩,⟨(R u57 Z2943 57),(R Z6560 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z7518 u108 108),(R u7 Z317 7)⟩,⟨Z1369,(R (R Z5353 u26 26) u90 90),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z5996,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3203 126),(R (R Z6754 u28 28) u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,(R Z4648 u127 127),(R (R Z7723 u104 104) u108 108),Z550⟩,⟨(R Z1603 u127 127),(R Z5453 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2409,Z6148,Z2409,Z2409⟩,⟨Z3491,(R Z6877 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5072 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5606,Z1761,Z1761⟩,⟨Z2659,Z6390,Z2659,Z2659⟩,⟨Z3707,(R Z7023 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3997,(R (R Z7278 u75 75) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5285,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5828 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6614 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,Z4344,(R (R Z7568 u28 28) u85 85),Z334⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5374 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2260,Z6030,Z2260,Z2260⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6799,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4751 u84 84),Z7776,(R u14 Z605 14)⟩,⟨(R Z1656 u80 80),Z5492,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2461 16),(R Z6202 u75 75),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3528,(R Z6897 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5094 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1818,(R (R Z5649 u117 117) u127 127),Z1818,Z1818⟩,⟨Z2729,Z6426,Z2729,Z2729⟩,⟨Z3753,Z7061,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7107 u85 85),(R u1 Z12 1)⟩,⟨Z971,(R Z5176 u84 84),Z971,Z971⟩,⟨Z1885,Z5691,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R (R Z6474 u85 85) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z192 u84 84),Z4231,Z7347,(R Z192 u84 84)⟩,⟨(R u120 Z1217 120),(R (R Z5320 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2055 u56 56),(R Z5906 u85 85),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3048 121),(R Z6690 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4467 u127 127),(R Z7618 u104 104),(R u1 Z404 1)⟩,⟨(R Z1499 u85 85),(R (R Z5406 u26 26) u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2334,Z6076,Z2334,Z2334⟩,⟨Z3355,(R Z6835 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1706,Z5526,Z1706,Z1706⟩,⟨Z2560,Z6264,Z2560,Z2560⟩,⟨Z3610,(R Z6947 u85 85),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7167 u108 108),(R u65 Z29 65)⟩,⟨Z1047,(R (R Z5206 u26 26) u90 90),Z1047,Z1047⟩,⟨Z1926,Z5726,Z1926,Z1926⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6524,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4284 u26 26) u90 90),(R Z7394 u108 108),(R Z294 u78 78)⟩,⟨(R Z1282 u90 90),(R (R (R Z5339 u26 26) u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2145,Z5968,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6734,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4567,(R (R Z7673 u85 85) u104 104),(R (R Z489 u78 78) u90 90)⟩,⟨Z1577,Z5431,Z1577,Z1577⟩,⟨(R u62 Z2365 62),Z6118,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,(R Z6858 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4883,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1743,(R Z5580 u127 127),Z1743,Z1743⟩,⟨(R Z2637 u52 52),(R Z6364 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R Z6988 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7241 u75 75),(R u65 Z63 65)⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨(R u57 Z2948 57),Z6576,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4306 u26 26) u90 90),(R (R Z7527 u28 28) u108 108),(R u71 Z321 71)⟩,⟨Z1385,(R (R Z5358 u26 26) u90 90),Z1385,Z1385⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6004,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R u126 Z3207 126),(R (R Z6759 u75 75) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4666,(R (R Z7737 u28 28) u108 108),(R u16 Z557 16)⟩,⟨(R u16 Z1614 16),Z5458,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2425,Z6160,Z2425,Z2425⟩,⟨Z3503,(R Z6884 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5612,Z1765,Z1765⟩,⟨(R u116 Z2695 116),(R Z6402 u85 85),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3713,(R Z7040 u75 75),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4048 u127 127),Z7309,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5294 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5841,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6632,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4371,Z7581,(R u7 Z338 7)⟩,⟨Z1447,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1447,Z1447⟩,⟨Z2295,(R Z6036 u75 75),Z2295,Z2295⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6808 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z625,(R (R Z4768 u26 26) u90 90),(R Z7798 u104 104),Z625⟩,⟨(R u1 Z1663 1),(R Z5498 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6214 u75 75) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3546,(R Z6903 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z919,(R Z5108 u84 84),Z919,Z919⟩,⟨Z1823,Z5656,Z1823,Z1823⟩,⟨Z2738,(R Z6434 u108 108),Z2738,Z2738⟩,⟨Z3760,Z7082,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R Z7124 u108 108),(R u1 Z16 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5192 u84 84) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1895,(R Z5697 u127 127),Z1895,Z1895⟩,⟨Z2836,(R Z6484 u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4255 u26 26) u90 90),(R Z7356 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),(R (R Z5325 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2093 57),Z5926,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,Z6708,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4512 u127 127),(R (R Z7623 u104 104) u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5411 u26 26) u90 90) u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2344,(R Z6084 u104 104),Z2344,Z2344⟩,⟨Z3373,(R Z6842 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4834 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R Z5531 u127 127),Z1720,Z1720⟩,⟨Z2585,Z6271,Z2585,Z2585⟩,⟨Z3619,Z6953,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z7182 u75 75),(R u65 Z33 65)⟩,⟨Z1079,Z5216,Z1079,Z1079⟩,⟨Z1933,Z5732,Z1933,Z1933⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6542 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4288 u26 26) u90 90),(R Z7497 u108 108),(R Z298 u78 78)⟩,⟨Z1358,(R (R Z5344 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2159,Z5980,Z2159,Z2159⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6739,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z514,(R Z4587 u127 127),(R Z7691 u28 28),Z514⟩,⟨Z1582,Z5443,Z1582,Z1582⟩,⟨(R u126 Z2380 126),Z6126,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,(R Z6865 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z777 16),(R Z5059 u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1752,Z5590,Z1752,Z1752⟩,⟨(R u116 Z2644 116),Z6372,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3675,(R Z6995 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R (R Z7251 u28 28) u75 75),(R u65 Z67 65)⟩,⟨(R Z1126 u85 85),Z5261,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R Z1974 u104 104),(R Z5782 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6588 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4311 u26 26) u90 90) u127 127),(R Z7541 u104 104),(R u71 Z326 71)⟩,⟨(R Z1391 u75 75),(R (R Z5363 u26 26) u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6012 u104 104),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3228,Z6772,Z3228,Z3228⟩⟩,⟨⟨Z586,(R Z4679 u117 117),(R Z7748 u28 28),Z586⟩,⟨Z1637,Z5467,Z1637,Z1637⟩,⟨Z2431,(R Z6178 u75 75),Z2431,Z2431⟩,⟨Z3512,(R Z6889 u85 85),Z3512,Z3512⟩⟩,⟨⟨Z883,(R (R (R Z5081 u26 26) u84 84) u90 90),Z883,Z883⟩,⟨(R Z1790 u43 43),Z5625,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6410 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3729,(R Z7047 u75 75),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7320 u85 85),Z161⟩,⟨(R u71 Z1165 71),Z5301,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5848 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6644,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4393,(R Z7589 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1464,(R (R Z5391 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2308,Z6049,Z2308,Z2308⟩,⟨Z3319,(R Z6813 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4784 u26 26) u90 90),(R Z7804 u108 108),(R Z647 u78 78)⟩,⟨(R u1 Z1675 1),(R Z5508 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z6224 u75 75),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3572,(R Z6911 u75 75),Z3572,Z3572⟩⟩,⟨⟨Z926,(R Z5125 u84 84),Z926,Z926⟩,⟨Z1831,Z5664,Z1831,Z1831⟩,⟨Z2744,Z6448,Z2744,Z2744⟩,⟨Z3776,Z7087,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7148 u108 108),(R u65 Z20 65)⟩,⟨Z1027,(R (R Z5196 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1902,(R Z5707 u127 127),Z1902,Z1902⟩,⟨Z2842,Z6502,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4262 u26 26) u90 90),Z7370,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1251 57),(R (R Z5329 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),Z5950,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6719 u85 85),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z440,Z4528,(R (R Z7639 u85 85) u108 108),Z440⟩,⟨Z1558,Z5418,Z1558,Z1558⟩,⟨Z2348,Z6098,Z2348,Z2348⟩,⟨Z3385,Z6848,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z4845 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1727,Z5559,Z1727,Z1727⟩,⟨(R u116 Z2598 116),(R Z6280 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3635,Z6964,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R (R Z7205 u28 28) u75 75),(R u1 Z37 1)⟩,⟨Z1086,Z5228,Z1086,Z1086⟩,⟨Z1945,(R Z5737 u127 127),Z1945,Z1945⟩,⟨(R u57 Z2939 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4292 u26 26) u90 90),(R Z7511 u85 85),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2183 u108 108),Z5988,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3199 126),(R Z6744 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4635 u117 117),Z7706,(R Z519 u43 43)⟩,⟨Z1591,Z5448,Z1591,Z1591⟩,⟨(R u126 Z2391 126),Z6138,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,Z6871,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),(R Z5065 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z5597 u127 127),Z1757,Z1757⟩,⟨(R u116 Z2648 116),Z6380,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3691,Z7016,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R Z7265 u75 75),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5267 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5819 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6604,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4324,(R Z7552 u104 104),(R u71 Z330 71)⟩,⟨Z1427,(R (R Z5368 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2256,Z6020,Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R Z6794 u85 85),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4704,(R (R Z7755 u28 28) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1650,Z5483,Z1650,Z1650⟩,⟨(R u107 Z2440 107),(R Z6190 u75 75),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩,⟨⟨Z909,(R (R (R Z5086 u26 26) u84 84) u90 90),Z909,Z909⟩,⟨(R u107 Z1799 107),Z5632,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6418,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3738,(R Z7056 u85 85),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z165,(R Z4160 u84 84),(R Z7332 u85 85),Z165⟩,⟨Z1182,(R Z5308 u117 117),Z1182,Z1182⟩,⟨(R Z2024 u104 104),(R Z5858 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3019 57),(R Z6660 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4404,(R (R Z7593 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5396 u26 26) u90 90) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,Z6057,Z2318,Z2318⟩,⟨Z3326,(R (R Z6819 u28 28) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z4788 u26 26) u90 90),(R (R Z7823 u104 104) u108 108),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u65 Z1692 65),Z5516,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6240,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z6921,Z3589,Z3589⟩⟩,⟨⟨Z941,(R (R Z5137 u84 84) u127 127),Z941,Z941⟩,⟨Z1848,Z5670,Z1848,Z1848⟩,⟨(R u62 Z2780 62),(R (R Z6456 u28 28) u85 85),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3783,(R Z7091 u108 108),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,Z7101,(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z5168 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,(R Z5686 u127 127),Z1873,Z1873⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6468 u85 85),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z189,(R (R Z4192 u26 26) u90 90),(R (R Z7338 u85 85) u104 104),Z189⟩,⟨(R Z1206 u56 56),(R (R Z5316 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2052,(R Z5886 u75 75),Z2052,Z2052⟩,⟨(R u57 Z3033 57),(R Z6680 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4421,(R Z7608 u108 108),(R u1 Z392 1)⟩,⟨Z1496,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1496,Z1496⟩,⟨Z2328,Z6070,Z2328,Z2328⟩,⟨Z3351,(R Z6828 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R Z4794 u26 26) u90 90),(R (R Z7845 u104 104) u108 108),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u65 Z1701 65),Z5522,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6926,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,Z7162,(R u65 Z26 65)⟩,⟨Z1041,(R (R Z5202 u26 26) u90 90),Z1041,Z1041⟩,⟨(R Z1923 u117 117),(R Z5713 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2857 120),(R Z6514 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z286,(R (R Z4274 u26 26) u90 90),(R Z7384 u108 108),Z286⟩,⟨(R u121 Z1277 121),(R (R Z5335 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z5962 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6726 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z481,Z4548,(R Z7667 u85 85),Z481⟩,⟨Z1571,(R Z5427 u117 117),Z1571,Z1571⟩,⟨(R u62 Z2360 62),Z6108,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z6853,Z3424,Z3424⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4864 u117 117),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1739,(R Z5571 u127 127),Z1739,Z1739⟩,⟨Z2633,(R Z6356 u85 85),Z2633,Z2633⟩,⟨Z3649,(R (R Z6978 u85 85) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R (R Z7227 u75 75) u85 85),(R u1 Z44 1)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z1957,(R (R Z5749 u117 117) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6566 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7522 u28 28),(R u71 Z318 71)⟩,⟨Z1372,(R (R Z5355 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u107 Z2226 107),Z5998,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3204 126),(R Z6755 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 Z551 16),Z4651,(R Z7733 u28 28),(R u16 Z551 16)⟩,⟨(R Z1604 u127 127),Z5454,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2415,(R Z6150 u104 104),Z2415,Z2415⟩,⟨Z3498,(R Z6878 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,Z5609,Z1762,Z1762⟩,⟨Z2665,Z6392,Z2665,Z2665⟩,⟨Z3708,Z7026,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R (R Z7279 u75 75) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5288 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6620,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4350,(R Z7572 u85 85),(R u7 Z335 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5375 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2261,Z6031,Z2261,Z2261⟩,⟨(R u126 Z3302 126),Z6800,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z7777 u104 104),(R u14 Z606 14)⟩,⟨(R Z1657 u80 80),(R Z5493 u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u16 Z2463 16),(R Z6206 u75 75),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3531,Z6898,Z3531,Z3531⟩⟩,⟨⟨(R Z915 u90 90),(R Z5103 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1819,(R Z5652 u127 127),Z1819,Z1819⟩,⟨Z2731,Z6428,Z2731,Z2731⟩,⟨Z3754,Z7062,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,(R Z7112 u85 85),(R u1 Z13 1)⟩,⟨Z973,(R Z5185 u84 84),Z973,Z973⟩,⟨Z1888,(R Z5692 u127 127),Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R (R Z6476 u85 85) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z194,(R Z4239 u117 117),(R Z7349 u108 108),Z194⟩,⟨Z1222,(R (R Z5321 u26 26) u90 90),Z1222,Z1222⟩,⟨(R Z2056 u56 56),Z5910,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6692 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4469,(R Z7619 u108 108),(R u1 Z405 1)⟩,⟨(R u126 Z1530 126),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,Z6078,Z2336,Z2336⟩,⟨Z3357,(R Z6839 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4814,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1712,Z5527,Z1712,Z1712⟩,⟨(R Z2581 u52 52),Z6266,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3611,(R Z6949 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R Z7176 u75 75) u85 85),(R u65 Z30 65)⟩,⟨Z1049,(R (R (R Z5207 u26 26) u90 90) u127 127),Z1049,Z1049⟩,⟨Z1927,(R Z5728 u117 117),Z1927,Z1927⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6532,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4285 u26 26) u90 90),(R Z7491 u28 28),(R Z295 u78 78)⟩,⟨Z1341,(R (R Z5340 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2149,Z5974,Z2149,Z2149⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6735,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4575 u117 117),(R (R Z7674 u85 85) u108 108),(R Z490 u90 90)⟩,⟨Z1579,Z5435,Z1579,Z1579⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6120,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3430,(R Z6859 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4887,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1744,(R (R Z5583 u117 117) u127 127),Z1744,Z1744⟩,⟨(R u116 Z2640 116),Z6366,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3668,(R Z6992 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7242 u75 75),(R u65 Z64 65)⟩,⟨(R Z1123 u85 85),(R Z5257 u127 127),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z1971 u104 104),(R Z5773 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2949 121),Z6580,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4307 u26 26) u90 90),(R Z7530 u28 28),(R u71 Z322 71)⟩,⟨(R Z1388 u75 75),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6006,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R u126 Z3208 126),(R (R Z6760 u75 75) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 Z559 16),Z4668,(R Z7741 u28 28),(R u16 Z559 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),Z6166,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3505,Z6885,Z3505,Z3505⟩⟩,⟨⟨(R Z859 u85 85),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1787 u43 43),(R Z5613 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6404 u85 85),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3715,(R (R Z7041 u75 75) u85 85),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R Z4121 u84 84),(R Z7310 u28 28),Z141⟩,⟨(R u7 Z1149 7),Z5296,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5842 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6634 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4380,Z7582,(R u16 (R u7 Z339 7) 16)⟩,⟨Z1458,(R (R Z5380 u26 26) u90 90),Z1458,Z1458⟩,⟨Z2299,Z6038,Z2299,Z2299⟩,⟨(R u126 Z3306 126),Z6810,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z641,Z4770,(R Z7799 u108 108),Z641⟩,⟨(R u1 Z1666 1),(R Z5499 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R Z6216 u75 75) u104 104),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3547,(R (R Z6905 u75 75) u85 85),Z3547,Z3547⟩⟩,⟨⟨Z921,(R (R Z5111 u84 84) u117 117),Z921,Z921⟩,⟨Z1825,(R Z5659 u117 117),Z1825,Z1825⟩,⟨Z2740,(R Z6436 u108 108),Z2740,Z2740⟩,⟨Z3762,(R Z7083 u85 85),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7131 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5193 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1897,(R Z5701 u127 127),Z1897,Z1897⟩,⟨Z2837,(R Z6490 u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4256 u26 26) u90 90),(R (R Z7357 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5326 u26 26) u90 90) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5930,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6713,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4516,(R (R Z7633 u28 28) u85 85),(R u65 Z430 65)⟩,⟨Z1553,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1553,Z1553⟩,⟨Z2345,(R Z6086 u108 108),Z2345,Z2345⟩,⟨Z3375,(R (R Z6843 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4836,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5541 u127 127),Z1723,Z1723⟩,⟨(R Z2586 u52 52),Z6272,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3620,(R Z6955 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R Z7184 u75 75) u108 108),(R u65 Z34 65)⟩,⟨Z1080,(R Z5218 u117 117),Z1080,Z1080⟩,⟨Z1934,Z5733,Z1934,Z1934⟩,⟨(R u57 Z2935 57),(R Z6544 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4289 u26 26) u90 90),(R (R Z7502 u28 28) u85 85),(R u7 Z302 7)⟩,⟨Z1359,(R (R Z5345 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2161,(R Z5982 u85 85),Z2161,Z2161⟩,⟨(R u126 Z3195 126),Z6741,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4588 u127 127),(R Z7696 u28 28),(R Z515 u43 43)⟩,⟨Z1584,Z5444,Z1584,Z1584⟩,⟨(R u126 Z2382 126),(R Z6130 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z6868,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z783 16),(R Z5061 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1753,Z5591,Z1753,Z1753⟩,⟨(R u116 Z2645 116),Z6374,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3677,(R (R Z6996 u28 28) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u65 Z68 65)⟩,⟨(R Z1127 u85 85),Z5262,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1975,(R Z5784 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z6592,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4313,(R Z7542 u108 108),(R u71 Z327 71)⟩,⟨(R Z1392 u75 75),(R (R Z5365 u26 26) u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2253,(R Z6014 u108 108),Z2253,Z2253⟩,⟨Z3229,Z6773,Z3229,Z3229⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z4680 u117 117),(R (R Z7749 u28 28) u104 104),(R (R Z593 u75 75) u80 80)⟩,⟨Z1639,Z5468,Z1639,Z1639⟩,⟨(R u107 Z2432 107),(R Z6180 u75 75),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3515,Z6890,Z3515,Z3515⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1791 u43 43),(R Z5628 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6412 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3733,(R (R Z7049 u75 75) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z162,(R Z4130 u84 84),(R Z7322 u28 28),Z162⟩,⟨(R u71 Z1172 71),(R Z5302 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6652,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4396,(R Z7590 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1469 u30 30),(R (R Z5392 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z6050,Z2310,Z2310⟩,⟨Z3321,(R Z6814 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4785 u26 26) u90 90),(R (R Z7808 u104 104) u108 108),(R Z649 u78 78)⟩,⟨(R u1 Z1677 1),Z5509,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),(R Z6230 u75 75),(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3574,Z6918,Z3574,Z3574⟩⟩,⟨⟨Z935,(R Z5131 u84 84),Z935,Z935⟩,⟨Z1833,Z5665,Z1833,Z1833⟩,⟨Z2745,(R Z6450 u85 85),Z2745,Z2745⟩,⟨Z3778,Z7088,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R Z7153 u104 104),(R u65 Z21 65)⟩,⟨Z1028,(R (R Z5197 u26 26) u90 90),Z1028,Z1028⟩,⟨Z1919,Z5709,Z1919,Z1919⟩,⟨Z2843,Z6506,Z2843,Z2843⟩⟩,⟨⟨Z247,(R (R Z4263 u26 26) u90 90),Z7371,Z247⟩,⟨(R u57 Z1253 57),(R (R Z5330 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5954,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 Z3106 116),Z6720,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u14 Z447 14),Z4531,(R (R Z7646 u28 28) u85 85),(R u14 Z447 14)⟩,⟨Z1560,Z5419,Z1560,Z1560⟩,⟨(R u62 Z2351 62),Z6100,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z6849,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4847,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5560,Z1729,Z1729⟩,⟨(R u116 Z2602 116),Z6284,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3642,Z6965,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7209 u75 75),(R u1 Z38 1)⟩,⟨Z1088,(R Z5231 u117 117),Z1088,Z1088⟩,⟨Z1948,(R Z5739 u117 117),Z1948,Z1948⟩,⟨(R u57 Z2940 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4293 u26 26) u90 90),(R Z7512 u28 28),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),(R (R Z5350 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2185 u108 108),(R Z5990 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3200 126),(R Z6750 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z546,(R Z4636 u117 117),(R Z7713 u104 104),Z546⟩,⟨Z1600,Z5449,Z1600,Z1600⟩,⟨(R Z2396 u78 78),Z6140,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3472,Z6873,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R Z5067 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5598,Z1758,Z1758⟩,⟨(R u116 Z2649 116),(R Z6382 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3692,(R Z7017 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3986 u26 26) u90 90),(R (R Z7268 u75 75) u108 108),Z88⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6606,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4328,(R Z7553 u108 108),(R u71 Z331 71)⟩,⟨Z1430,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1430,Z1430⟩,⟨Z2257,Z6026,Z2257,Z2257⟩,⟨(R Z3233 u64 64),Z6795,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z4716 u117 117),(R (R (R Z7759 u28 28) u104 104) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R Z1653 u80 80),(R Z5484 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2451 u127 127),(R Z6192 u75 75),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3522,Z6894,Z3522,Z3522⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),Z5636,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2722,Z6420,Z2722,Z2722⟩,⟨Z3739,(R Z7058 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z166,(R Z4162 u84 84),(R (R Z7333 u28 28) u85 85),Z166⟩,⟨Z1187,(R (R Z5309 u117 117) u127 127),Z1187,Z1187⟩,⟨Z2031,(R (R Z5859 u117 117) u127 127),Z2031,Z2031⟩,⟨(R u57 Z3020 57),Z6664,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4405 u117 117),(R Z7594 u28 28),(R u71 Z366 71)⟩,⟨Z1476,(R (R Z5397 u26 26) u90 90),Z1476,Z1476⟩,⟨Z2319,Z6060,Z2319,Z2319⟩,⟨Z3328,(R Z6821 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z4789 u26 26) u90 90),(R Z7824 u104 104),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u65 Z1694 65),(R Z5517 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R Z6922 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z942,(R Z5142 u84 84),Z942,Z942⟩,⟨(R u116 Z1854 116),(R Z5671 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2781 62),(R Z6460 u85 85),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3784,Z7096,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R Z7102 u104 104),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z5171 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,Z5687,Z1876,Z1876⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6470 u85 85),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z190 u84 84),Z4200,(R (R Z7339 u85 85) u108 108),(R Z190 u84 84)⟩,⟨(R Z1207 u56 56),(R (R Z5317 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2053 u56 56),Z5890,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3046 121),(R Z6686 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4439,(R Z7613 u104 104),(R u1 Z398 1)⟩,⟨(R Z1497 u85 85),(R (R Z5403 u26 26) u90 90),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2330,Z6072,Z2330,Z2330⟩,⟨Z3352,(R Z6829 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z4795 u26 26) u90 90) u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1703 65),Z5524,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6260,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,(R Z6927 u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7163 u104 104) u108 108),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5203 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6516 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4276 u26 26) u90 90),Z7385,Z289⟩,⟨(R u121 Z1279 121),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z5964 u75 75),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6731 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4560,(R (R Z7668 u85 85) u104 104),(R (R Z487 u78 78) u90 90)⟩,⟨Z1572,Z5429,Z1572,Z1572⟩,⟨(R u62 Z2362 62),Z6114,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,Z6856,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4866,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1740,Z5575,Z1740,Z1740⟩,⟨(R Z2634 u52 52),Z6358,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,Z6985,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7232 u75 75) u85 85),(R u1 Z45 1)⟩,⟨Z1116,Z5251,Z1116,Z1116⟩,⟨Z1959,(R Z5752 u127 127),Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z6568 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7525 u28 28),(R u71 Z319 71)⟩,⟨Z1374,(R (R Z5356 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u107 Z2232 107),Z6000,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3205 126),(R Z6757 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 Z553 16),(R Z4659 u117 117),(R Z7735 u28 28),(R u16 Z553 16)⟩,⟨(R Z1605 u127 127),Z5456,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2417,(R Z6152 u104 104),Z2417,Z2417⟩,⟨Z3500,(R Z6880 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5610,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6398,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3710,(R Z7037 u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,(R (R (R Z7283 u75 75) u104 104) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5291 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z5837 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6626,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4356 u117 117),(R Z7577 u85 85),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1445 u84 84),(R (R Z5376 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2262,Z6032,Z2262,Z2262⟩,⟨(R u126 Z3303 126),(R Z6801 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4753 u84 84),(R Z7782 u104 104),(R u14 Z609 14)⟩,⟨(R Z1658 u80 80),(R Z5495 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u16 Z2472 16),(R Z6208 u75 75),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3534,Z6900,Z3534,Z3534⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5105 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1820,Z5653,Z1820,Z1820⟩,⟨Z2732,(R Z6430 u104 104),Z2732,Z2732⟩,⟨Z3756,(R Z7063 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R (R Z7114 u85 85) u108 108),(R u1 Z14 1)⟩,⟨Z976,(R (R Z5188 u84 84) u117 117),Z976,Z976⟩,⟨Z1893,(R Z5694 u117 117),Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R (R Z6478 u85 85) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R Z7353 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5322 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2083,Z5918,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z6698 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4498 u117 117),Z7620,(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,Z6080,Z2339,Z2339⟩,⟨Z3359,(R Z6840 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4822 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1714,(R Z5528 u117 117),Z1714,Z1714⟩,⟨(R Z2582 u52 52),Z6268,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3613,Z6951,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R (R Z7178 u28 28) u75 75),(R u65 Z31 65)⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨Z1928,Z5730,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6534 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z296,(R (R Z4286 u26 26) u90 90),Z7494,Z296⟩,⟨Z1352,(R (R Z5341 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2151,Z5976,Z2151,Z2151⟩,⟨(R u62 Z3181 62),Z6737,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4576 u117 117),(R Z7675 u85 85),(R (R Z491 u78 78) u90 90)⟩,⟨Z1580,(R Z5439 u117 117),Z1580,Z1580⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6122 u85 85),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3443,Z6863,Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z4900 u117 117) u127 127),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1746,(R Z5586 u127 127),Z1746,Z1746⟩,⟨(R u116 Z2642 116),Z6368,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3670,(R Z6993 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R (R Z7243 u75 75) u104 104),(R u65 Z65 65)⟩,⟨(R Z1124 u85 85),Z5258,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R Z1972 u104 104),Z5777,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6584 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4308 u26 26) u90 90),Z7533,(R u71 Z324 71)⟩,⟨Z1389,(R (R Z5361 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6008,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R u126 Z3209 126),(R Z6761 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z561,(R Z4671 u127 127),(R Z7742 u28 28),Z561⟩,⟨Z1633,Z5465,Z1633,Z1633⟩,⟨(R Z2427 u43 43),Z6168,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3506,Z6887,Z3506,Z3506⟩⟩,⟨⟨Z864,(R (R (R Z5078 u26 26) u84 84) u90 90),Z864,Z864⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6406,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3725,(R (R Z7043 u28 28) u75 75),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z158,(R Z4123 u84 84),Z7313,Z158⟩,⟨(R u71 Z1161 71),(R Z5297 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5845,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6636 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4391,(R Z7584 u108 108),(R u7 Z340 7)⟩,⟨Z1459,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1459,Z1459⟩,⟨Z2304,Z6040,Z2304,Z2304⟩,⟨Z3317,Z6811,Z3317,Z3317⟩⟩,⟨⟨Z644,Z4776,Z7800,Z644⟩,⟨(R u1 Z1672 1),(R Z5502 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z6218 u75 75) u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3550,(R Z6906 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z922,(R Z5113 u84 84),Z922,Z922⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨Z2741,Z6440,Z2741,Z2741⟩,⟨Z3763,Z7084,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,Z7139,(R u1 Z18 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5194 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1898,(R Z5703 u117 117),Z1898,Z1898⟩,⟨Z2838,(R Z6492 u85 85),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4259 u26 26) u90 90),(R (R Z7358 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R (R Z5327 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R Z5934 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6715,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4523,(R Z7636 u85 85),(R u65 Z431 65)⟩,⟨Z1554,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1554,Z1554⟩,⟨Z2346,Z6090,Z2346,Z2346⟩,⟨Z3382,(R (R Z6844 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4839,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5544,Z1724,Z1724⟩,⟨(R u116 Z2589 116),(R Z6276 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3632,(R Z6959 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R (R Z7203 u75 75) u85 85),Z35⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨Z1937,(R Z5734 u117 117),Z1937,Z1937⟩,⟨(R u57 Z2936 57),(R Z6546 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4290 u26 26) u90 90),(R Z7506 u85 85),(R u7 Z304 7)⟩,⟨Z1360,(R (R Z5346 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2162,(R Z5984 u85 85),Z2162,Z2162⟩,⟨(R u126 Z3197 126),Z6742,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4624,Z7699,(R Z517 u43 43)⟩,⟨Z1585,Z5446,Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6134,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,(R Z6869 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z811,(R Z5062 u84 84),Z811,Z811⟩,⟨Z1755,Z5592,Z1755,Z1755⟩,⟨(R u116 Z2646 116),Z6376,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3689,Z7003,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3914,(R Z7259 u75 75),(R u65 Z69 65)⟩,⟨Z1128,(R Z5264 u117 117),Z1128,Z1128⟩,⟨(R Z1976 u104 104),(R (R Z5785 u117 117) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2954 121),Z6600,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4316,(R Z7547 u104 104),(R u71 Z328 71)⟩,⟨(R Z1393 u75 75),(R (R Z5366 u26 26) u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2254,(R Z6016 u108 108),Z2254,Z2254⟩,⟨Z3230,(R Z6775 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z4691 u127 127),(R (R Z7750 u28 28) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1641,Z5471,Z1641,Z1641⟩,⟨(R u107 Z2434 107),(R Z6184 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,(R Z6891 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u107 Z1793 107),Z5630,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2706 116),Z6414,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3735,Z7054,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z163,(R Z4136 u84 84),Z7325,Z163⟩,⟨(R u71 Z1174 71),Z5305,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5852 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6654 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4399,(R Z7591 u28 28),(R u7 Z344 7)⟩,⟨(R Z1470 u30 30),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2313,Z6052,Z2313,Z2313⟩,⟨Z3322,Z6815,Z3322,Z3322⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4786 u26 26) u90 90),(R Z7809 u104 104),(R Z650 u78 78)⟩,⟨(R u1 Z1678 1),Z5513,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,(R Z6232 u75 75),Z2507,Z2507⟩,⟨Z3575,Z6919,Z3575,Z3575⟩⟩,⟨⟨Z938,(R (R Z5134 u84 84) u117 117),Z938,Z938⟩,⟨Z1836,Z5666,Z1836,Z1836⟩,⟨Z2772,(R Z6452 u85 85),Z2772,Z2772⟩,⟨Z3780,Z7089,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7154 u108 108),(R u65 Z22 65)⟩,⟨Z1030,(R (R Z5198 u26 26) u90 90),Z1030,Z1030⟩,⟨(R Z1920 u117 117),Z5710,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2848 u56 56),Z6508,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z259,(R (R Z4264 u26 26) u90 90),Z7377,Z259⟩,⟨(R Z1256 u26 26),(R (R Z5332 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5956,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3120 u108 108),Z6723,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4539 u117 117),(R (R (R Z7648 u28 28) u85 85) u108 108),(R u14 Z453 14)⟩,⟨Z1565,Z5420,Z1565,Z1565⟩,⟨(R u62 Z2354 62),(R Z6102 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z6850,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z4848 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5561,Z1734,Z1734⟩,⟨Z2611,Z6292,Z2611,Z2611⟩,⟨Z3644,(R Z6967 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R (R Z7217 u28 28) u75 75),(R u1 Z39 1)⟩,⟨(R Z1100 u30 30),(R Z5234 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1949,Z5741,Z1949,Z1949⟩,⟨(R u57 Z2941 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4294 u26 26) u90 90),Z7515,(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5351 u26 26) u90 90) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2186 u108 108),(R Z5992 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3201 126),(R Z6751 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u16 Z547 16),Z4644,(R Z7718 u104 104),(R u16 Z547 16)⟩,⟨(R Z1601 u127 127),(R Z5450 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨Z3475,(R (R Z6874 u104 104) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5069 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨Z2655,(R Z6384 u104 104),Z2655,Z2655⟩,⟨Z3694,(R Z7018 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3988 u26 26) u90 90),(R Z7272 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5273 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5822 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z6610 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4332,Z7556,(R u71 Z332 71)⟩,⟨Z1439,(R (R Z5371 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2258,Z6028,Z2258,Z2258⟩,⟨(R Z3234 u64 64),(R Z6796 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4720 u117 117) u127 127),Z7769,(R (R Z598 u80 80) u108 108)⟩,⟨Z1654,(R Z5487 u127 127),Z1654,Z1654⟩,⟨Z2454,(R (R Z6196 u28 28) u75 75),Z2454,Z2454⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5088 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5641,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2723,Z6422,Z2723,Z2723⟩,⟨Z3741,Z7059,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4176 u84 84) u117 117),(R Z7334 u85 85),Z182⟩,⟨Z1193,(R Z5312 u127 127),Z1193,Z1193⟩,⟨Z2035,(R Z5862 u127 127),Z2035,Z2035⟩,⟨(R u57 Z3022 57),Z6672,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4407 u117 117),(R Z7596 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1479,(R (R Z5398 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2320,(R Z6062 u28 28),Z2320,Z2320⟩,⟨Z3333,(R Z6823 u85 85),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z4791 u26 26) u90 90),(R Z7826 u104 104),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u65 Z1695 65),Z5519,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6245 u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z6923,Z3593,Z3593⟩⟩,⟨⟨Z943,(R Z5146 u84 84),Z943,Z943⟩,⟨(R u116 Z1860 116),Z5681,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2789 62),(R Z6462 u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,(R Z7097 u28 28),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40997 ok40997)
