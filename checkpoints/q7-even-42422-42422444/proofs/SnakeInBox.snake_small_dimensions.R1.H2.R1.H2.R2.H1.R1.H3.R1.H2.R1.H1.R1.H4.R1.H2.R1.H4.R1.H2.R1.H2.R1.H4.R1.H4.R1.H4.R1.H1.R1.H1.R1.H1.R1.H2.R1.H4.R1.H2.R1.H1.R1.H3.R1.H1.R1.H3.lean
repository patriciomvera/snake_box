import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39639 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 999900283755282474) (lf 90117)) (node (lf 95669055742090) (lf 864785693569187884) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510062301381) (lf 1117009263874359380) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 936859781019861066) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 16643981323) (lf 7453376422963449479230) (lf 1269899)) (node (lf 417827) (lf 119860189937736) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 1130488178260787212) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975227999) (lf 7305793433487435923464) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14161240211) (lf 8486276976612030644248) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 918834386655871030) (lf 1581121) (lf 1581121)) (node (lf 1810651) (lf 138001863180320) (lf 1810651) (lf 1810651)) (node (lf 3178785) (lf 765696601867157530) (lf 3178785) (lf 3178785))) (node (node (lf 35736342700049) (lf 15435874344) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027736546106405347334) (lf 8265060189303468556360) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418382426180) (lf 138000118513706) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293515) (lf 7010528450110397169700) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 3539327) (lf 999900284157935664) (lf 1335435)) (node (lf 97318390292621) (lf 8265096202707324796972) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 9371972933313251541088) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 16845226072) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 1008911878976176192) (lf 999907975236354118) (lf 253969)) (node (lf 135802505339063) (lf 123159530176596) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005383) (lf 1130512367516958732) (lf 14967005383) (lf 14967005383)) (node (lf 17249018081) (lf 6272586616372495335436) (lf 17249018081) (lf 17249018081))) (node (node (lf 1499283) (lf 9371765728147973521432) (lf 1499283) (lf 1499283)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 138001058660388) (lf 15101321435) (lf 15101321435)) (node (lf 3522857) (lf 101165405241370) (lf 3522857) (lf 3522857))) (node (node (lf 11476983971) (lf 954875276826345512) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 9371927884122838220872) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012120989734) (lf 1103503966308384816) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539285) (lf 7453340379872779288612) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 11543085067) (lf 999895880608448560) (lf 9463472261)) (node (lf 7449468971) (lf 1026915280154820652) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 1130480481410842632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114800375) (lf 7453223270889304653832) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 1695919) (lf 1695919)) (node (lf 136351858475160) (lf 139653010145376) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769369) (lf 1103478675661520916) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 828759097855049740) (lf 3514795) (lf 3514795))) (node (node (lf 6107160603) (lf 8412670144302153367576) (lf 6107160603) (lf 6107160603)) (node (lf 46734143692867) (lf 8265060184905422045248) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332690051161) (lf 1130496976098770982) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408183) (lf 909818389160312864) (lf 3408183) (lf 3408183))) (node (node (lf 1026915284114751620) (lf 123152416636968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 8412670172889455689804) (lf 1663051) (lf 1663051)) (node (lf 136354878750920) (lf 134705074077790) (lf 136354878750920) (lf 136354878750920)) (node (lf 3514795) (lf 7674611237864660615206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 13690830859) (lf 936857586492899398) (lf 40134926082057)) (node (lf 35737416605713) (lf 126456051843126) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 1103486371437723656) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 7453277314084833198088) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456905) (lf 136348770959466) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956087) (lf 8486367065097252634678) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410684874907) (lf 1130512368456482842) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 909808493555613716) (lf 3211535) (lf 3211535))) (node (node (lf 120958896734348) (lf 954857684640038952) (lf 120958896734348) (lf 120958896734348)) (node (lf 125908377215173) (lf 9371927879724791709760) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942032) (lf 137999850078246) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 107758045659168) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981531652258) (lf 136350985551916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 9371981929517390020684) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 1130514570298343492) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457387) (lf 855775194571587622) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548871) (lf 3391869) (lf 7453367404769078444074) (lf 548871)) (node (lf 26941055131685) (lf 8265042159511796252716) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769924) (lf 1008926170412744794) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056437) (lf 138002265997386) (lf 2056437) (lf 2056437))) (node (node (lf 9887652990688889487364) (lf 864791188308672523) (lf 8191264200311683235902) (lf 9887652990688889487364)) (node (lf 100067571941522) (lf 13422641224) (lf 100067571941522) (lf 100067571941522)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 7453376393276635529224) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1243039678253408260) (lf 105563317338136) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 175926222913568) (lf 8265096208204882935862) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832804045) (lf 138002668584992) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 7453223280784909303834) (lf 3293473) (lf 3293473))) (node (node (lf 10625756950164884619280) (lf 864791188308672552) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503794375) (lf 9371864833728054919240) (lf 15503794375) (lf 15503794375)) (node (lf 13134604257418382180388) (lf 134702523875376) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490125) (lf 828759099465662500) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 900803497686532120) (lf 7305793455477668479024) (lf 1597603)) (node (lf 846773498580123812) (lf 9371900847131911159852) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448523) (lf 1144037459111002208) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 7453151213295266594824) (lf 958549) (lf 958549))) (node (node (lf 647199) (lf 954873077803057159) (lf 122053173428312) (lf 647199)) (node (lf 12819292339) (lf 136353669906516) (lf 12819292339) (lf 12819292339)) (node (lf 1827015) (lf 1130517865075179532) (lf 1827015) (lf 1827015)) (node (lf 17248821441) (lf 693631315811188748) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619751945) (lf 8412580072309605793816) (lf 18143619751945) (lf 18143619751945)) (node (lf 6644392003) (lf 9371981917422762115126) (lf 6644392003) (lf 6644392003)) (node (lf 17114603743) (lf 1103490771363348516) (lf 17114603743) (lf 17114603743)) (node (lf 3260715) (lf 7674701303260138422298) (lf 3260715) (lf 3260715))) (node (node (lf 15235113123) (lf 1026937269984591912) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 9371954905720602493000) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503777959) (lf 134702926594110) (lf 15503777959) (lf 15503777959)) (node (lf 3359067) (lf 7305793448880598712356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 918828891312324652) (lf 909831590682116158) (lf 10000375941)) (node (lf 11879702699) (lf 9150620983040286703660) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 134699301470216) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089207) (lf 7305658325498614562824) (lf 2089207) (lf 2089207))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 2214731789) (lf 2214731789)) (node (lf 4228210715) (lf 139653278580836) (lf 4228210715) (lf 4228210715)) (node (lf 52233044189259) (lf 1103490770289606676) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211529) (lf 909828289194442764) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 9150566928849641881624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 9150503900445091135552) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 138001058676774) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 909823886718533664) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 139646433312808) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 9371900864724097204300) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535475754) (lf 1130511271360757822) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391845) (lf 7453277330577507614758) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605869320014209030) (lf 14228217940) (lf 936859785516154954) (lf 79791760605869320014209030)) (node (lf 11215908654132681342992) (lf 109964048269376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 1103490769484300296) (lf 6107586627) (lf 6107586627)) (node (lf 208914994790492) (lf 882806691161735176) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1204243) (lf 819738698689347608) (lf 1204243) (lf 1204243)) (node (lf 106115691372703) (lf 7822320307239519846454) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224362949183415074970) (lf 137999044771866) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 828755799856988180) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 1035922479140667432) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 9150593972437638709312) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1103478677137915946) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 936859778536783904) (lf 3162439) (lf 3162439))) (node (node (lf 26940786647049) (lf 7527091331768779194412) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 8265123246295321624660) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 1103503967650562116) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3482023) (lf 909818390100131878) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 7674755355251759988778) (lf 548883)) (node (lf 59926403964941) (lf 7822338316140471222316) (lf 59926403964941) (lf 59926403964941)) (node (lf 990906280989720716) (lf 1035947768177016922) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056439) (lf 134704133767248) (lf 2056439) (lf 2056439))) (node (node (lf 11611021453) (lf 1026920777309929483) (lf 999903577189843006) (lf 11611021453)) (node (lf 1396149973036711974) (lf 119860458373196) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 102762974726248130400518164) (lf 1130496974353940492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445881521099733975230) (lf 7674755336560062316552) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14295441557) (lf 119856968712216) (lf 14295441557) (lf 14295441557)) (node (lf 106115557171377) (lf 9371900852629469298742) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690034767) (lf 16845226016) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 7453250302382673575962) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1144014369366392872) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8486457146985404858440) (lf 1646665) (lf 1646665)) (node (lf 1099004218327990436) (lf 1103489672657010736) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260753) (lf 7674638258362913259556) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 7453376415266868084784) (lf 1409359877)) (node (lf 846773498580074636) (lf 981879283881033772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 1117019159479009382) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 909801896485847048) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 1008916274136809483) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 126458467762266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 134699570544652) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 738667310608580620) (lf 3219847) (lf 3219847))) (node (node (lf 1261056276323049492) (lf 7822320290746845429784) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 15235326147) (lf 8043681241621995257920) (lf 15235326147) (lf 15235326147)) (node (lf 17114587355) (lf 1103496268921569316) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 7674755346455666966554) (lf 3457325) (lf 3457325))) (node (node (lf 55528357437477) (lf 1144030862041055272) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 9371972920119112007752) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 138001998348358) (lf 15504023753) (lf 15504023753)) (node (lf 3539291) (lf 891802892078989348) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 1008900883859898412) (lf 104465953570878) (lf 13221666949)) (node (lf 12819226795) (lf 9372062976718496792620) (lf 12819226795) (lf 12819226795)) (node (lf 14027432137) (lf 1103473177297993736) (lf 14027432137) (lf 14027432137)) (node (lf 2023607) (lf 828755799051681800) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 1144034160575987723) (lf 3288473609) (lf 3288473609)) (node (lf 172627486654490) (lf 16643981418) (lf 172627486654490) (lf 172627486654490)) (node (lf 12765570287955625001034) (lf 1103472078994309146) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217))) (node (node (lf 14832328845) (lf 9150593950447406153752) (lf 14832328845) (lf 14832328845)) (node (lf 112713432342723) (lf 8412670166292385923136) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944728738600517712) (lf 1130511269750145062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 114361557975072) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 109962706092076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 9371927886321861476428) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742797) (lf 1130517868430622782) (lf 7315742797) (lf 7315742797)) (node (lf 3539301) (lf 891813892429758502) (lf 3539301) (lf 3539301)))) (node (node (node (lf 109961364447364) (lf 15033524320) (lf 999913478834339920) (lf 109961364447364)) (node (lf 12953460911) (lf 123158187999296) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 1103496267042521096) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 101164197281800) (lf 2105589) (lf 2105589))) (node (node (lf 3422773267) (lf 83569997578264) (lf 3422773267) (lf 3422773267)) (node (lf 140200551833775) (lf 8486403093894271664182) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241869909) (lf 134701314785312) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 909828289731313684) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 12214255656) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 1035933474525855808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106993846205060452603936802) (lf 1130507971483648042) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3293511) (lf 122052099637280) (lf 3293511) (lf 3293511))) (node (node (lf 3020251171) (lf 9371765739143089799212) (lf 3020251171) (lf 3020251171)) (node (lf 59928551710733) (lf 8412724220483030745172) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248690353) (lf 1130514570432561222) (lf 17248690353) (lf 17248690353)) (node (lf 3162487) (lf 999890383050309670) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 93465871056938) (lf 1204357)) (node (lf 11068532859376786292772) (lf 918828889097732140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 9372063002007264231514) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 138002668830800) (lf 2056403) (lf 2056403))) (node (node (lf 13758472325) (lf 954868683447631936) (lf 936856480538820676) (lf 13758472325)) (node (lf 105015777091763) (lf 13691076684) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098999269653364884) (lf 1130507969470382092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105599) (lf 936823495189987336) (lf 2105599) (lf 2105599))) (node (node (lf 1253523) (lf 10201415704) (lf 1253523) (lf 1253523)) (node (lf 1153027620231151792) (lf 8412724203990356328502) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12913153249393756454942) (lf 1130496975964553252) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 828759098794573850) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 1144019866924613672) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 8265123239698251857992) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 1103492971191943216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 936849888569327652) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 123151745089547) (lf 909823887658270768) (lf 2483134469)) (node (lf 4228259887) (lf 8486511174787770613804) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 138001460928574) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800679) (lf 828752500516749320) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 981896874993221643) (lf 1433739) (lf 1433739)) (node (lf 136902151184537) (lf 125359358771296) (lf 136902151184537) (lf 136902151184537)) (node (lf 48933972287513) (lf 1103472078591655956) (lf 48933972287513) (lf 48933972287513)) (node (lf 3285391) (lf 7010528436916257636364) (lf 3285391) (lf 3285391))) (node (node (lf 12416393353) (lf 9150485864056349065240) (lf 12416393353) (lf 12416393353)) (node (lf 14161633475) (lf 9150485886046581620800) (lf 14161633475) (lf 14161633475)) (node (lf 17114587343) (lf 1130525563267301412) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 101166075904032) (lf 3244337) (lf 3244337))) (node (node (lf 125905692565667) (lf 1117012562409111592) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 1144024264971468872) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040037) (lf 134704134553680) (lf 2040037) (lf 2040037)) (node (lf 3318163) (lf 999889283538681892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1144008871808172043) (lf 107764488273988) (lf 581639)) (node (lf 35737416622125) (lf 116560447045686) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 1103478674856214536) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583256) (lf 765686709349597192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436219409) (lf 1117015862219309152) (lf 5436219409) (lf 5436219409)) (node (lf 1548461) (lf 7822284278442500816950) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 1130500273828397082) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 909804097925365772) (lf 3260685) (lf 3260685))) (node (node (lf 120956615032972) (lf 9372062965723380514840) (lf 120956615032972) (lf 120956615032972)) (node (lf 125908377182403) (lf 8265123235300205346880) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490641) (lf 1130514568285077542) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 936853181466918944) (lf 3440961) (lf 3440961))) (node (node (lf 100067236438178) (lf 123156845821996) (lf 100067236438178) (lf 100067236438178)) (node (lf 927853687049044106) (lf 9371954907919625748556) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 138001460871230) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 999900283486847014) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 15436177510) (lf 122058139615326) (lf 221195)) (node (lf 12953460881) (lf 136352327729216) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1130525561388253192) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 7305766411889671651336) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 7379472332187444281368) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287656606) (lf 7822338321638029361206) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820749) (lf 16443179040) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 855765298966937620) (lf 3162395) (lf 3162395))) (node (node (lf 1826975) (lf 14227767336) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 1144019866924957760) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 1103492970789290026) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443))) (node (node (lf 90068884478223274941366282) (lf 8043645201829859950636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 1026937270387376212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974947) (lf 138001997561926) (lf 974947) (lf 974947)) (node (lf 3424633) (lf 792726998811541546) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 101166479163434) (lf 286725)) (node (lf 94569476931722) (lf 9371810775139363586092) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724033677) (lf 1144030862041235540) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 1103496271471706186) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 16644137080) (lf 7674737351848366751806) (lf 1400971)) (node (lf 417811) (lf 123158724870216) (lf 417811) (lf 417811)) (node (lf 46734814781461) (lf 134699569905676) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438225983) (lf 7453367386077380771848) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 9150359763266782461976) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 9150503894947532996662) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 138001997414432) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 909811792090497050) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 868392) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106338197510) (lf 8412634141893413404744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604257418382426148) (lf 1130525563669954602) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342667) (lf 7305676355290286866468) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 83565568262155) (lf 101166881816624) (lf 1597579)) (node (lf 95119232770189) (lf 8412670155297269645356) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 138003608354910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647185) (lf 1116998270033264704) (lf 999910174259609674) (lf 647185)) (node (lf 12416639143) (lf 125358553464916) (lf 12416639143) (lf 12416639143)) (node (lf 1827027) (lf 1103492968776024076) (lf 1827027) (lf 1827027)) (node (lf 17249018049) (lf 7010456379322219577356) (lf 17249018049) (lf 17249018049))) (node (node (lf 1499295) (lf 7379562404179991855128) (lf 1499295) (lf 1499295)) (node (lf 5033730115) (lf 9150611981338590085174) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 1103486373316771876) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 999900282681540634) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 981896874993221672) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 8412724213885960978504) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007367) (lf 1130525564072607792) (lf 15504007367) (lf 15504007367)) (node (lf 3178841) (lf 7674701308757696561188) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000343173) (lf 11543863340) (lf 96764405940272) (lf 10000343173)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292496) (lf 1103463281693196296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040055) (lf 7674584199774221926408) (lf 2040055) (lf 2040055))) (node (node (lf 927837191354318986) (lf 981901273039798283) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1116998273120780440) (lf 126459138850916) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526426767385) (lf 134702523645972) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 792710506137124876) (lf 3547567) (lf 3547567))) (node (node (lf 10404368998033136959498) (lf 8486457120597125791768) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530236715075) (lf 8412634137495366893632) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690051153) (lf 1103478676869480486) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424567) (lf 101166478606368) (lf 3424567) (lf 3424567))) (node (node (lf 125355399856260) (lf 1117015860944044072) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 8486457149184428113996) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 138003608961118) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539297) (lf 765703202024013862) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79790579942186610048679940) (lf 13691347020) (lf 108863999901766) (lf 79790579942186610048679940)) (node (lf 35737416572945) (lf 12214681654) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107603027) (lf 1130507969201946632) (lf 6107603027) (lf 6107603027)) (node (lf 2089211) (lf 7674638242969750470664) (lf 2089211) (lf 2089211))) (node (node (lf 14026940553) (lf 139646433312779) (lf 14026940553) (lf 14026940553)) (node (lf 8523341879) (lf 864791191127326774) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 1103492969715548186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 7453223277486374420500) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 981879282806915112) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 8412724209487914467392) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668560) (lf 1130525563401519142) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227973) (lf 999906875724562464) (lf 3227973) (lf 3227973))) (node (node (lf 26940786663461) (lf 139649520484396) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 1117004865827848268) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 1103496271069052996) (lf 69826438291503) (lf 69826438291503)) (node (lf 3285391) (lf 7453367402570055188518) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 882798991359115306) (lf 286731)) (node (lf 26941055131661) (lf 900814490588217388) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 9150593986731289870426) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 1130525565817438282) (lf 2007267) (lf 2007267))) (node (node (lf 9887797105876965343236) (lf 900819990360948790) (lf 936853182003937342) (lf 9887797105876965343236)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1103473177566429196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1720444884026638398) (lf 7674737322161552801800) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10268876947) (lf 109961363914776) (lf 10268876947) (lf 10268876947)) (node (lf 106115691421873) (lf 8412670160794827784246) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810645) (lf 16442392608) (lf 1810645) (lf 1810645)) (node (lf 3326241) (lf 738675007189975066) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207516225560) (lf 954863182198259752) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15503777987) (lf 8043735289215570313288) (lf 15503777987) (lf 15503777987)) (node (lf 15369789637) (lf 138001058758704) (lf 15369789637) (lf 15369789637)) (node (lf 3178833) (lf 7231916400593078714404) (lf 3178833) (lf 3178833)))) (node (node (node (lf 873787397950750852) (lf 1008889888743620632) (lf 7453367408067613327408) (lf 873787397950750852)) (node (lf 792728653582860428) (lf 8265123224305089069100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 9372063005305799114848) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 7453178234893030866952) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 954873077803057163) (lf 647215) (lf 647215)) (node (lf 12282388647) (lf 139652204838996) (lf 12282388647) (lf 12282388647)) (node (lf 2023647) (lf 134699570364428) (lf 2023647) (lf 2023647)) (node (lf 3162371) (lf 909804095509102604) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233365) (lf 864774698452910104) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 1144014369366818870) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 1130512369127571492) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 855768597501820954) (lf 3309867) (lf 3309867))) (node (node (lf 8338730055520019054755) (lf 1035944469373550632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 8486529204579442917448) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108012517094375590) (lf 138001461477438) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391835) (lf 7674728330355460833316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 954857688331354156) (lf 936853188446388286) (lf 11074117765)) (node (lf 11879702695) (lf 9371981911925203976236) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 137997836353544) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 7453232278088559411208) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 3422904347) (lf 15435907174) (lf 3422904347) (lf 3422904347)) (node (lf 51133398212635) (lf 134700107235348) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 936849886958714892) (lf 3227913) (lf 3227913))) (node (node (lf 10403094669) (lf 9371927857734559154200) (lf 10403094669) (lf 10403094669)) (node (lf 55531042086981) (lf 9371864829330008408128) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 1103486373450989606) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 104465953177632) (lf 3440955) (lf 3440955))) (node (node (lf 56628003282983) (lf 1144050653250650152) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 8265123241897275113548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535279146) (lf 1130512370872401982) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424613) (lf 792724799788285990) (lf 3424613) (lf 3424613)))) (node (node (node (lf 83572548509828) (lf 14630469639) (lf 111063023157322) (lf 83572548509828)) (node (lf 11215908654132681310224) (lf 112163071557696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1745107) (lf 1130512367248523272) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 891813890416492552) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 864774695634141208) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117047) (lf 8043681236124437119030) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956382669815962) (lf 1130525562596212762) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 7453250299084138692628) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 94565113888808) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 9371954901322555981888) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 111056580591648) (lf 3211591) (lf 3211591))) (node (node (lf 1333091880732508196) (lf 8264961094718503436332) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51132458688581) (lf 8486484175180238897236) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105553) (lf 1130525565414785092) (lf 2105553) (lf 2105553)) (node (lf 3359091) (lf 8191264187117543702566) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 909820589123387434) (lf 548899)) (node (lf 26941055082509) (lf 8043699245025388494892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9150621008329054142554) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1103503968455868496) (lf 2023651) (lf 2023651))) (node (node (lf 13758505101) (lf 1116992772475125814) (lf 7674737355146901635140) (lf 13758505101)) (node (lf 11437512784544503578662) (lf 123158993305676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 1103478675124649996) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061709118423230) (lf 909801897425715208) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14295408773) (lf 123155503644696) (lf 14295408773) (lf 14295408773)) (node (lf 869299194305118384) (lf 8412697182392592056374) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825498701915) (lf 1103473179177041956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 7674611231267590848538) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 954868679756480552) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 954873079279550536) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130511270421233712) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 792723700276658212) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483101701) (lf 327691) (lf 7674737344151785357360) (lf 2483101701)) (node (lf 1433647) (lf 9150566939844758159404) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1144040757645885542) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 936823494652723208) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 1008916277022687304) (lf 1433745) (lf 1433745)) (node (lf 106115288719513) (lf 14630600794) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769429) (lf 137998105427980) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 10330573015638421438472) (lf 8265042148516679974936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13624729795) (lf 8265042170506912530496) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 1130517866685792292) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 909811793030365210) (lf 3522861) (lf 3522861))) (node (node (lf 55528357404677) (lf 1026940568519524392) (lf 55528357404677) (lf 55528357404677)) (node (lf 114912455614601) (lf 1035937872572366920) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040039) (lf 111063023394890) (lf 2040039) (lf 2040039)) (node (lf 3162463) (lf 7674755351953225105444) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221798021) (lf 1026915279751708679) (lf 891820490707484740) (lf 13221798021)) (node (lf 12819226791) (lf 105565330604086) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 1130494775062216712) (lf 15101206733) (lf 15101206733)) (node (lf 2039929) (lf 7231889363602151653384) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 1144034161448697946) (lf 5435957257) (lf 5435957257)) (node (lf 172626681348122) (lf 17046683754) (lf 172626681348122) (lf 172626681348122)) (node (lf 12765570287955625000986) (lf 1130493676758532122) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765))) (node (node (lf 12684796045) (lf 9371972893730832941080) (lf 12684796045) (lf 12684796045)) (node (lf 117111478853827) (lf 954868681233039424) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600517664) (lf 1130512369261789222) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 12348751904) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952419553286) (lf 112161729380396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416439491) (lf 8412724216084984234060) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742765) (lf 134702925807678) (lf 7315742765) (lf 7315742765)) (node (lf 3359079) (lf 909828290939273254) (lf 3359079) (lf 3359079)))) (node (node (node (lf 109961364504713) (lf 15301640203) (lf 114361558220880) (lf 109961364504713)) (node (lf 106114751766673) (lf 125357211287616) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 1130517864806744072) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 999900281473581064) (lf 2105565) (lf 2105565))) (node (node (lf 1220755) (lf 1143997876691861528) (lf 1220755) (lf 1220755)) (node (lf 140200551833759) (lf 900819988146356278) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241869901) (lf 137999849668640) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 101165002588180) (lf 3424537) (lf 3424537))) (node (node (lf 12819095707) (lf 12885426216) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 9150620994035402981440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 1103489672254357546) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 6272640672762163413028) (lf 3342663) (lf 3342663))) (node (node (lf 7181017131) (lf 7379562415175108132908) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 8486511196778003169364) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181573296) (lf 1103496271203270726) (lf 17181573296) (lf 17181573296)) (node (lf 3252619) (lf 91266847801382) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 855785096081817648) (lf 1335429)) (node (lf 11068532857727317475340) (lf 9150503889449974857772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 134705073340504) (lf 2056371) (lf 2056371))) (node (node (lf 13758734477) (lf 981890277923356679) (lf 999906875724726340) (lf 13758734477)) (node (lf 12416639155) (lf 136353133035596) (lf 12416639155) (lf 12416639155)) (node (lf 1098995421161226388) (lf 1103489670241091596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067233) (lf 936823496666382344) (lf 17249067233) (lf 17249067233))) (node (node (lf 12282224793) (lf 136349643374616) (lf 12282224793) (lf 12282224793)) (node (lf 1153027620231119024) (lf 8486511180285328752694) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 105785658228184424664121374) (lf 1103478676735262756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 7453277323980437848090) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 109958276907048) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 8412697192288196706376) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219142) (lf 1130514568956166192) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 101166076330020) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 126450682626059) (lf 8191264192615101841456) (lf 4630618117)) (node (lf 7449485359) (lf 1008900881645305900) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 138003608412254) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 7010501413119470108680) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 981896878281670732) (lf 1695883) (lf 1695883)) (node (lf 105565532897432) (lf 126458870415456) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426865689) (lf 1130493676355878932) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 9371846792941266337816) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235375299) (lf 9371846814931498893376) (lf 15235375299) (lf 15235375299)) (node (lf 17114587295) (lf 134701181157412) (lf 17114587295) (lf 17114587295)) (node (lf 3260721) (lf 855774093314916384) (lf 3260721) (lf 3260721))) (node (node (lf 125905692565637) (lf 1144034160575987752) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 9372062992111659581512) (lf 13490495625) (lf 13490495625)) (node (lf 1876169) (lf 138002669437008) (lf 1876169) (lf 1876169)) (node (lf 3408225) (lf 828755801064947750) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 12214255627) (lf 999906881764573252) (lf 1122313)) (node (lf 35737416622121) (lf 119858981978166) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027399313) (lf 1130500272620437512) (lf 14027399313) (lf 14027399313)) (node (lf 206716307144792) (lf 828759097586614280) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 9731940489) (lf 1144037459110920203) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 8043645207327418089526) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 138001058578458) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 936825694213242892) (lf 3293453) (lf 3293453))) (node (node (lf 120958896783508) (lf 11543085096) (lf 120958896783508) (lf 120958896783508)) (node (lf 117111747322053) (lf 8412697187890150195264) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 1103496269055787046) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 104459510726688) (lf 3506497) (lf 3506497))) (node (node (lf 126455515504802) (lf 125355869110316) (lf 126455515504802) (lf 126455515504802)) (node (lf 981897982156300426) (lf 1026932872340865100) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 1103490773510832196) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359083) (lf 101166210727974) (lf 3359083) (lf 3359083)))) (node (node (node (lf 352267) (lf 868359) (lf 7305793463174249873470) (lf 352267)) (node (lf 864788446912544912) (lf 139650862661696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 134699302109192) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 7453340364479616499720) (lf 1810621) (lf 1810621))) (node (node (lf 1269907) (lf 7822194189957278826520) (lf 1269907) (lf 1269907)) (node (lf 1144019871287591070) (lf 8043699250522946633782) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305051) (lf 16845832224) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7453367392674450538516) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 14630469672) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 9372062987713613070400) (lf 56630151028807) (lf 56630151028807)) (node (lf 1035953273856082082) (lf 1130514568553513002) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 7453232293481722200100) (lf 3195211) (lf 3195211))) (node (node (lf 96218878664867) (lf 8265006130714777223212) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 9150611997831264501844) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 1103503967784779846) (lf 974931) (lf 974931)) (node (lf 3449251) (lf 855785095679164458) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 7453340383171314171946) (lf 548869)) (node (lf 95668988559498) (lf 7527172396562072010796) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510062301325) (lf 9372062998708729348180) (lf 121510062301325) (lf 121510062301325)) (node (lf 13651122103079349665842) (lf 1130517869235929162) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1663115) (lf 17046683659) (lf 7674755366246876266558) (lf 1663115)) (node (lf 12282388643) (lf 125357748158536) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076869) (lf 137998104789004) (lf 51133264076869) (lf 51133264076869)) (node (lf 1720444884563640414) (lf 7674728314962298044424) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1243006692703223812) (lf 9371720692151699734552) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 175926223028272) (lf 9371864823832450269238) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 138002265882656) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 828752501724708890) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 16643981352) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512067) (lf 918844282260521032) (lf 13490512067) (lf 13490512067)) (node (lf 13134604253569890156580) (lf 134701583810602) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391821) (lf 7453250307880231714852) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 774702701744422923) (lf 7453340386469849055280) (lf 1335443)) (node (lf 103915728511141) (lf 954857686116761644) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 9371981940512506298464) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 7453115184498247565320) (lf 991349) (lf 991349))) (node (node (lf 253963) (lf 1144019866924613643) (lf 999913472794493008) (lf 253963)) (node (lf 16577405111) (lf 126458065109076) (lf 16577405111) (lf 16577405111)) (node (lf 1728711) (lf 1130514566540247052) (lf 1728711) (lf 1728711)) (node (lf 2105569) (lf 7453178237092054122508) (lf 2105569) (lf 2105569))) (node (node (lf 100066162573458) (lf 7822284261949826400280) (lf 100066162573458) (lf 100066162573458)) (node (lf 5033746499) (lf 9371972910223507357750) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 1130507971080994852) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195179) (lf 101165405421594) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 1026932871938015272) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1008916274808094792) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 134701986463792) (lf 15504007335) (lf 15504007335)) (node (lf 3227993) (lf 855774095059959844) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074084997) (lf 819749699509993516) (lf 882809992917844030) (lf 11074084997)) (node (lf 7449468967) (lf 9371972904725949218860) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 1130484879457419272) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 738665111585325064) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1144030862041055243) (lf 1187857) (lf 1187857)) (node (lf 136352328261784) (lf 15301689444) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691792317210304249880) (lf 1103486372243030036) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3383707) (lf 855785093665898508) (lf 3383707) (lf 3383707))) (node (node (lf 14698143899) (lf 954846691000483864) (lf 14698143899) (lf 14698143899)) (node (lf 46734412161093) (lf 8486421113790339317824) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051105) (lf 1130500274633703462) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522871) (lf 909820588183601184) (lf 3522871) (lf 3522871))) (node (node (lf 1026915284114751620) (lf 1144037459110920232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 954875278302806092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 16443179118) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162467) (lf 828759099599880230) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79791760533807327459983364) (lf 14227767303) (lf 999907981276201030) (lf 79791760533807327459983364)) (node (lf 91880723694654925561987088) (lf 136351656640566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933443) (lf 1103489669972656136) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 792708307113869320) (lf 2056411) (lf 2056411))) (node (node (lf 14027202705) (lf 774702701744554008) (lf 14027202705) (lf 14027202705)) (node (lf 69823216672799) (lf 9150449851752004452406) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956933029675162) (lf 1130514567479771162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 1008900880973791272) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 8486511185782886891584) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589652176) (lf 134701315375142) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260741) (lf 936857579513495584) (lf 3260741) (lf 3260741))) (node (node (lf 22542605918217) (lf 7084369473998944649260) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140427) (lf 1144026463994724428) (lf 51132727140427) (lf 51132727140427)) (node (lf 13503516619794991923246) (lf 134703328460868) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 7453376409769309945894) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 7453376411968333201450) (lf 548875)) (node (lf 59926672416811) (lf 9150485875051465343020) (lf 59926672416811) (lf 59926672416811)) (node (lf 990906280989769868) (lf 9371954915616207143002) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007251) (lf 134703731294282) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 954863185889493046) (lf 8191291221909447508030) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 139651399532616) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 1130494775330652172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153061709118619870) (lf 891787498916200456) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14295408787) (lf 112160387203096) (lf 14295408787) (lf 14295408787)) (node (lf 106115691389105) (lf 8486457137089800208438) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810637) (lf 134705073340448) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 828753601236353050) (lf 3195173) (lf 3195173))) (node (node (lf 10625756967207516225552) (lf 981884780365135912) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503843527) (lf 8265096218100487585864) (lf 15503843527) (lf 15503843527)) (node (lf 15369789605) (lf 1103486374122078256) (lf 15369789605) (lf 15369789605)) (node (lf 3211601) (lf 7305703376888051138596) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 94560953106439) (lf 7674728336952530599984) (lf 1089541)) (node (lf 846773498580123788) (lf 8412697176895033917484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966989007) (lf 9371981942711529554020) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 101164196823048) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 954873081494143048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819292327) (lf 123159932829786) (lf 12819292327) (lf 12819292327)) (node (lf 2023623) (lf 1103503963892465676) (lf 2023623) (lf 2023623)) (node (lf 3187075) (lf 828752500785184780) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 9150449835259330035736) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 9372062982216054931510) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862815) (lf 1103492970386636836) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326251) (lf 7453367395972985421850) (lf 3326251) (lf 3326251))) (node (node (lf 1351717) (lf 116555346772008) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1026930673317609544) (lf 13490512069) (lf 13490512069)) (node (lf 1892581) (lf 134703329247300) (lf 1892581) (lf 1892581)) (node (lf 3440987) (lf 882795692824231972) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 104465953390654) (lf 13221601413)) (node (lf 12819243183) (lf 1116987273641803820) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 1103472077786349576) (lf 15101206735) (lf 15101206735)) (node (lf 2023655) (lf 7674593206973476683784) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 1026940571136852058) (lf 5435957261) (lf 5435957261)) (node (lf 172627486720042) (lf 136354877866086) (lf 172627486720042) (lf 172627486720042)) (node (lf 52232909840411) (lf 137998642298900) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 101164465717260) (lf 3260681) (lf 3260681))) (node (node (lf 12684845205) (lf 8412724187497681911832) (lf 12684845205) (lf 12684845205)) (node (lf 97926090784102505085681668) (lf 8043735284817523802176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555735073) (lf 1130507971215212582) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473723) (lf 108863999754272) (lf 3473723) (lf 3473723))) (node (node (lf 56628540153895) (lf 100067101294636) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813212455107) (lf 981896876067078220) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355929156955920744490) (lf 909831586185822270) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457381) (lf 855785095410728998) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900803498022609028) (lf 14630469643) (lf 111063023337546) (lf 900803498022609028)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 1103492968507588616) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 909828288926007304) (lf 2056413) (lf 2056413))) (node (node (lf 3422724115) (lf 900803493189976088) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117039) (lf 8265042165009354391606) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810525) (lf 137999044952090) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 765693306419363860) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 1116987273641295912) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 1026926275271098432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 134702523826218) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 999910174259494944) (lf 3227975) (lf 3227975))) (node (node (lf 1333091880732491784) (lf 819749697295401004) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 59928551710789) (lf 9150566961834990714964) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105521) (lf 134703328641092) (lf 2105521) (lf 2105521)) (node (lf 3391859) (lf 909818391576526886) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 936842186887659562) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 8265060173910305767468) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465227) (lf 9371981937213971415130) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1130525566220091472) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 1144014369366392843) (lf 891820484265033796) (lf 112711552868493)) (node (lf 1396180759832092722) (lf 125358016593996) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 121510330671253) (lf 1130500272888872972) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555360443547838) (lf 8191264170624869285896) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 954846693886673028) (lf 125354526933016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9445602264933595545776) (lf 9150566945342316298294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825498701903) (lf 1130494776941264932) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 765696604954247194) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 981890277923356712) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 9150539933640156676168) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365607) (lf 1103490772168654896) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 855785095276511268) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 1138728) (lf 891809489148756016) (lf 4630585349)) (node (lf 3288719403) (lf 9371927868729675431980) (lf 3288719403) (lf 3288719403)) (node (lf 999913480378728646) (lf 1144050653250650218) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8121147495) (lf 74772696530952) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 1117002668079775816) (lf 1695889) (lf 1695889)) (node (lf 136902151184567) (lf 136354072559706) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332377) (lf 1130488178797658132) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 10268876937) (lf 8412616101106624823320) (lf 10268876937) (lf 10268876937)) (node (lf 14161600707) (lf 8412616123096857378880) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 134701180977188) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 8191264180520473935898) (lf 3178801) (lf 3178801))) (node (node (lf 88255274378863047984037892) (lf 1035947767908483112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512009) (lf 9371981927318366765128) (lf 13490512009) (lf 13490512009)) (node (lf 1892553) (lf 134703731900490) (lf 1892553) (lf 1892553)) (node (lf 3211615) (lf 909817292064899108) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 94567328989228) (lf 909834889216999492) (lf 73735)) (node (lf 855780697969082534) (lf 109963377180726) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027432081) (lf 1103475376321282056) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264583256) (lf 7305676339897124077576) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 1026943869671735392) (lf 3288604689) (lf 3288604689)) (node (lf 12953559213) (lf 139654620758136) (lf 12953559213) (lf 12953559213)) (node (lf 12765570287955624935450) (lf 1130494776270176282) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195149) (lf 891789697939456012) (lf 3195149) (lf 3195149))) (node (node (lf 14832279693) (lf 9371981900930087698456) (lf 14832279693) (lf 14832279693)) (node (lf 117111747289283) (lf 9150539929242110165056) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944727638820388896) (lf 909818392046288934) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375425) (lf 12348932128) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952352403462) (lf 116559775957036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 1008918473831350348) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315693645) (lf 138001460691006) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 936849888703545382) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138699) (lf 15301959780) (lf 122058139484248) (lf 1138699)) (node (lf 12953460909) (lf 126456722931776) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 134699301928968) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 101164197462024) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 94568200896536) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 9150485880549023481910) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 138000118136864) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 7453340371076686266388) (lf 3490073) (lf 3490073))) (node (node (lf 14966579355) (lf 13422362664) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 9371981922920320254016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1130511270018580522) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 828753601907441700) (lf 3457353) (lf 3457353))) (node (node (lf 7181033515) (lf 7527136367765052981292) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 9150593983432754987092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974965) (lf 1130517868967493702) (lf 974965) (lf 974965)) (node (lf 3375481) (lf 828759099868315690) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 909828291610361904) (lf 1597573)) (node (lf 11068532859376786243596) (lf 9371864818334892130348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 1026943867457142880) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 138003608223832) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 981890277923356683) (lf 936857580050448454) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 139651667968076) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1130511268005314572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067201) (lf 999873890375893000) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302681) (lf 139648178307096) (lf 1302681) (lf 1302681)) (node (lf 1153027620096901296) (lf 9150593966940080570422) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12913288357932668928030) (lf 1130500274499485732) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408169) (lf 855785094605422618) (lf 3408169) (lf 3408169))) (node (node (lf 12013838499) (lf 1117002666804314152) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 981894677043822664) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219110) (lf 1130517867491098672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 999900283352629284) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 136348770959400) (lf 909823889134665776) (lf 4630683653)) (node (lf 3154468903) (lf 9150593961442522431532) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 16845283438) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 7231862342004387381256) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 1008918476045942860) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 15033253984) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 1103473178103300116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 765688908372852748) (lf 3350935) (lf 3350935))) (node (node (lf 101165338624136) (lf 9150503878454858579992) (lf 101165338624136) (lf 101165338624136)) (node (lf 8338874188302428700867) (lf 7822338327135587500096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161129118) (lf 137999716040740) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 909817289648668704) (lf 3309873) (lf 3309873))) (node (node (lf 94569074278532) (lf 1026943867054456872) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399305) (lf 8043735291414593568844) (lf 14027399305) (lf 14027399305)) (node (lf 16711983305) (lf 16443179096) (lf 16711983305) (lf 16711983305)) (node (lf 3440993) (lf 7231889380094826070054) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134925950981) (lf 12885426187) (lf 107764488454212) (lf 40134925950981)) (node (lf 35737416605737) (lf 123157516910646) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206673) (lf 134702523547656) (lf 15101206673) (lf 15101206673)) (node (lf 16712130745) (lf 7231916385199915925512) (lf 16712130745) (lf 16712130745))) (node (node (lf 11879456909) (lf 1144039658134208523) (lf 11879456909) (lf 11879456909)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 122610245066907) (lf 1130507970409906202) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 76973196640268) (lf 3326221) (lf 3326221))) (node (node (lf 120958896783500) (lf 864785690750451752) (lf 120958896783500) (lf 120958896783500)) (node (lf 125907840344261) (lf 8486484164185122619456) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095056) (lf 1130517866820010022) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522881) (lf 999903577189629984) (lf 3522881) (lf 3522881))) (node (node (lf 126456052375714) (lf 126455380754476) (lf 126456052375714) (lf 126456052375714)) (node (lf 981896882577490058) (lf 9150611993433217990732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 1130512371275055172) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391851) (lf 7453340380972290916390) (lf 3391851) (lf 3391851)))) (node (node (node (lf 614411) (lf 868363) (lf 7453367415764194721854) (lf 614411)) (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 137997836992520) (lf 1744981) (lf 1744981)) (node (lf 1153058959936684220) (lf 7674701293364533772296) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1466515) (lf 8264916047727113371672) (lf 1466515) (lf 1466515)) (node (lf 9371810785588483047582) (lf 8265060179407863906358) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832853205) (lf 138001460477984) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7674755343157132083220) (lf 3244315) (lf 3244315))) (node (node (lf 35736342749209) (lf 15033172008) (lf 35736342749209) (lf 35736342749209)) (node (lf 12027628456416746422278) (lf 7822338331533634011208) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 1103496269324222506) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 747687704002871332) (lf 3244363) (lf 3244363))) (node (node (lf 783720904639398026) (lf 8412580083304722071596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 9371972926716181774420) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 1130525565549002822) (lf 974899) (lf 974899)) (node (lf 3473785) (lf 909828291207708714) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 7305793452179133595690) (lf 155655)) (node (lf 1417261) (lf 7822320301741961707564) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 8486511200076538052698) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 134703731114058) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 17046790270) (lf 909831584239665214) (lf 1155085)) (node (lf 12282388627) (lf 126457259802696) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 1103472078054785036) (lf 51133264076821) (lf 51133264076821)) (node (lf 1720444884563640382) (lf 882780299661443080) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10182981044251920580612) (lf 100065759117336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926223028256) (lf 8043735279319965663286) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843421) (lf 134704133701664) (lf 1843421) (lf 1843421)) (node (lf 3277089) (lf 7010501423015074758682) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808763408) (lf 17046683688) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13893181639) (lf 9150503904843137646664) (lf 13893181639) (lf 13893181639)) (node (lf 107598678076771388835266596) (lf 138000118693930) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 765702102512386084) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 10201686040) (lf 7674701315354766327856) (lf 1597587)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1117015860944126048) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 630578720528236552) (lf 958565) (lf 958565))) (node (node (lf 385055) (lf 918844284475113544) (lf 114356591984720) (lf 385055)) (node (lf 105015642841255) (lf 14227947604) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716423) (lf 1103496267310956556) (lf 16577716423) (lf 16577716423)) (node (lf 2105537) (lf 8191048000041778364428) (lf 2105537) (lf 2105537))) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 5570650179) (lf 9150620988537844842550) (lf 5570650179) (lf 5570650179)) (node (lf 15101321423) (lf 1103489671851704356) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 7453340374375221149722) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 1117004865827602472) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095364) (lf 9150593976835685220424) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 138000521347120) (lf 16577781959) (lf 16577781959)) (node (lf 3277145) (lf 855774096536354852) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 900814488306286603) (lf 891817192172601406) (lf 13221568645)) (node (lf 7449600047) (lf 1035922479409578028) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 1130488177992351752) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 828753600028393480) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 1140957193) (lf 1140957193)) (node (lf 4228276251) (lf 136354743648356) (lf 4228276251) (lf 4228276251)) (node (lf 1794139) (lf 1103489670777962516) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 882806691430170636) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 9150539907251877609496) (lf 14698111123) (lf 14698111123)) (node (lf 55530505183301) (lf 918839884214009920) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018385) (lf 134702523793446) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 93464394285088) (lf 3359035) (lf 3359035))) (node (node (lf 125355869642884) (lf 136347495776296) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 9150539935839179931724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535475786) (lf 16845832302) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375461) (lf 7305703377987562766374) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605864921497911300) (lf 14227767307) (lf 108864000081990) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 139650191573046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933395) (lf 1130511267736879112) (lf 5704933395) (lf 5704933395)) (node (lf 893021) (lf 855785093397463048) (lf 893021) (lf 893021))) (node (node (lf 936845489248239752) (lf 10200875032) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691372719) (lf 7527172402059630149686) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029609626) (lf 1130517866014703642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 7453232284685629177876) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1026915279751708712) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 1008911876761583680) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 137999850258470) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 108857557303328) (lf 3342661) (lf 3342661))) (node (node (lf 26940786663433) (lf 7379517379178834346028) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 9372062994310682837068) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584176538449985582) (lf 138001863344196) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342703) (lf 7674755353052736733222) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 891806190613872682) (lf 286739)) (node (lf 24741897609229) (lf 9371846803936382615596) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 8486529214475047567450) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 138002266177610) (lf 2007219) (lf 2007219))) (node (node (lf 9887797121270329483274) (lf 1008906381418037302) (lf 936853183480332350) (lf 9887797121270329483274)) (node (lf 65425170161703) (lf 116561923440716) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726246480931749908) (lf 1103475376589717516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153061709118619838) (lf 891787500392595464) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10268876933) (lf 116558433779736) (lf 10268876933) (lf 10268876933)) (node (lf 141300197744817) (lf 9150539923744552026166) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 138003608223776) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7453232287984164061210) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919787536) (lf 1116992771199516712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177416278210) (lf 8412670170690432434248) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15369543845) (lf 1130507971886301232) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 7453277329477995986980) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 94560953106443) (lf 882802289893998640) (lf 872488965)) (node (lf 846771849111306380) (lf 8486484153190006341676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 1117018059967381604) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 891787497707929608) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 1008916274136809479) (lf 1187979) (lf 1187979)) (node (lf 16577454263) (lf 125358956118106) (lf 16577454263) (lf 16577454263)) (node (lf 135254830104774) (lf 1130525561656688652) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195139) (lf 7305649320498383061004) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233353) (lf 9371810764144247308312) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 7822320312737077985344) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 1130514568150859812) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 7453376403172240179226) (lf 3391789) (lf 3391789))) (node (node (lf 55528357404707) (lf 1117009263874179112) (lf 55528357404707) (lf 55528357404707)) (node (lf 110514274869385) (lf 9150611991234194735176) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711999717) (lf 134703463465030) (lf 16711999717) (lf 16711999717)) (node (lf 3490139) (lf 7674737337554715590692) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 999903583229689918) (lf 11074183301)) (node (lf 11745452199) (lf 1144008871808679980) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 1130493675550572552) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 747672310840082440) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 119856096428122) (lf 2214731785) (lf 2214731785)) (node (lf 172627486720026) (lf 139653412798566) (lf 172627486720026) (lf 172627486720026)) (node (lf 50033349713947) (lf 137999044313114) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 7453340366678639755276) (lf 3293449) (lf 3293449))) (node (node (lf 12684845197) (lf 8486511163792654336024) (lf 12684845197) (lf 12684845197)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 1103489671985922086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 111063023042592) (lf 3506491) (lf 3506491))) (node (node (lf 88858040197222780681601030) (lf 105564659515436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 9150566957436944203852) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 1130514569895690302) (lf 7315742821) (lf 7315742821)) (node (lf 3506533) (lf 882806693175001126) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576452) (lf 14630871130) (lf 114361558040656) (lf 109960827576452)) (node (lf 11879702701) (lf 119859653066816) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 1130514566271811592) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 936849886690279432) (lf 2056381) (lf 2056381))) (node (node (lf 5570207763) (lf 918817891967893528) (lf 5570207763) (lf 5570207763)) (node (lf 140200686117023) (lf 8412616117599299239990) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321755) (lf 134701180551200) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 7453277320681902964756) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1144008871808172072) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 9371972915721065496640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024067) (lf 138001058709546) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 114355115524128) (lf 3260743) (lf 3260743))) (node (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9371927890719907987540) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712305) (lf 138001863524420) (lf 1712305) (lf 1712305)) (node (lf 3473779) (lf 936839987864404006) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 999892582073565226) (lf 1138821)) (node (lf 59926403915789) (lf 8412634126500250615852) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 1144034160576118874) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 134704133947472) (lf 2056419) (lf 2056419))) (node (node (lf 11610988677) (lf 900825487919087680) (lf 7674755369545411149892) (lf 11610988677)) (node (lf 1396180759832092710) (lf 126457528238156) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1098999269653364932) (lf 134702523580428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249067257) (lf 909801898902110216) (lf 17249067257) (lf 17249067257))) (node (node (lf 12282175635) (lf 126454038577176) (lf 12282175635) (lf 12282175635)) (node (lf 1153027620231151800) (lf 9371927874227233570870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69825364451359) (lf 1103475378200330276) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 8191120065332397817882) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 1008911876090232872) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 9371900862525073948744) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780391) (lf 1130512369932877872) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375445) (lf 909828290805055524) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 123151745089543) (lf 7674755358550294872112) (lf 1409392645)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 137999045009434) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 1144024264971190283) (lf 1302667) (lf 1302667)) (node (lf 136901614297241) (lf 139652607492186) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865737) (lf 137998641659924) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 828755799320117260) (lf 3260675) (lf 3260675))) (node (node (lf 12416393365) (lf 900803495471939608) (lf 12416393365) (lf 12416393365)) (node (lf 15235342531) (lf 8486403099391829803072) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612319) (lf 1103503965503078436) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 936833390794637338) (lf 3211569) (lf 3211569))) (node (node (lf 10773348921001831055364) (lf 119853881704488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 1117002666804592712) (lf 14027399365) (lf 14027399365)) (node (lf 16711999689) (lf 138002266783818) (lf 16711999689) (lf 16711999689)) (node (lf 3277151) (lf 936838888352776228) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 936856486981271620) (lf 319495)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 1130496974085505032) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161204) (lf 7453250292487068925960) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5436088337) (lf 123152416636939) (lf 5436088337) (lf 5436088337)) (node (lf 1581245) (lf 7379562420672666271798) (lf 1581245) (lf 1581245)) (node (lf 12765561280206010400794) (lf 1130496975293464602) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244301) (lf 7674755338759085572108) (lf 3244301) (lf 3244301))) (node (node (lf 103364428988556) (lf 1116976278525526040) (lf 103364428988556) (lf 103364428988556)) (node (lf 125907840311491) (lf 9371900858127027437632) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212113) (lf 1103492970520854566) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408193) (lf 909831583300042784) (lf 3408193) (lf 3408193))) (node (node (lf 127005875298467) (lf 119858310889516) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 9150593979034708475980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 1130525565012131902) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 101166210547750) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106507) (lf 15435874315) (lf 12348932184) (lf 106507)) (node (lf 11879686289) (lf 12885770304) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 137997836812296) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 7231979435594699227144) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 7084324427007554584600) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656622) (lf 9371846809433940754486) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510321741) (lf 138000520839200) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 7674701299961603538964) (lf 3522841) (lf 3522841))) (node (node (lf 1564831) (lf 13690830888) (lf 1564831) (lf 1564831)) (node (lf 8412670172896167501956) (lf 1116998268758081600) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 1130512369530224682) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 7010510435711887654948) (lf 3490121) (lf 3490121))) (node (node (lf 7181000739) (lf 7822284272944942678060) (lf 7181000739) (lf 7181000739)) (node (lf 100344827939107644646129676) (lf 9371954912317672259668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 134703462678598) (lf 958547) (lf 958547)) (node (lf 3408249) (lf 7453277332776530870314) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 101166881636400) (lf 1204363)) (node (lf 97318390292645) (lf 8043735273822407524396) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 16442572888) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 1008911876090232843) (lf 936857581526843462) (lf 139275)) (node (lf 12819308727) (lf 119860995244116) (lf 12819308727) (lf 12819308727)) (node (lf 1098999269653250196) (lf 1103490769752735756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105593) (lf 74774173384712) (lf 2105593) (lf 2105593))) (node (node (lf 1499289) (lf 7084369463003828371480) (lf 1499289) (lf 1499289)) (node (lf 1597507) (lf 9371954895824997842998) (lf 1597507) (lf 1597507)) (node (lf 12913288357382577569822) (lf 134702523777060) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424553) (lf 909828290133966874) (lf 3424553) (lf 3424553))) (node (node (lf 15235063971) (lf 1144024264971190312) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 9150566955237920948296) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208364209366475784230) (lf 134701986283568) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3490133) (lf 101166076510244) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 139646432772107) (lf 936845485422542896) (lf 4630814725)) (node (lf 4228243499) (lf 9371954890327439704108) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 1103458883646619656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13798732086666477748278) (lf 7305649318299359805448) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 1695903) (lf 112159515033676) (lf 1695903) (lf 1695903)) (node (lf 1116998273120780440) (lf 136354475212896) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287234073) (lf 1130496974890811412) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 8191120057635816423436) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 8265096191712208519192) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8043699256020504772672) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1103475378334548006) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 101166210138144) (lf 3359031) (lf 3359031))) (node (node (lf 125355869642914) (lf 1035951066443415592) (lf 125355869642914) (lf 125355869642914)) (node (lf 936859236700815496) (lf 8265096220299510841420) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2040009) (lf 16845832280) (lf 2040009) (lf 2040009)) (node (lf 3490145) (lf 7453250308979743342630) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541666230281) (lf 13690830855) (lf 909835988728627270) (lf 22541666230281)) (node (lf 26941055115281) (lf 125356540198966) (lf 26941055115281) (lf 26941055115281)) (node (lf 8265082710607389065360) (lf 138001058430984) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018041) (lf 7305703361494888349704) (lf 17249018041) (lf 17249018041))) (node (node (lf 14026940557) (lf 1144040757645852683) (lf 14026940557) (lf 14026940557)) (node (lf 8523358271) (lf 8412580088802280210486) (lf 8523358271) (lf 8523358271)) (node (lf 122610245001371) (lf 1130511268944838682) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7453178241490100633620) (lf 3162383) (lf 3162383))) (node (node (lf 990895282450497676) (lf 918828887084204072) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 112713432342661) (lf 9150566950839874437184) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668572) (lf 134701315194918) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 909834881834975264) (lf 3547567) (lf 3547567))) (node (node (lf 126456052433063) (lf 11543593004) (lf 126456052433063) (lf 126456052433063)) (node (lf 981897982089117834) (lf 9371972922318135263308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 1103492972534120516) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441003) (lf 7674701309857208188966) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155211) (lf 1138794) (lf 7674728344649111994430) (lf 1155211)) (node (lf 450611) (lf 116561655005256) (lf 450611) (lf 450611)) (node (lf 48933972369429) (lf 1103463281961631756) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089087) (lf 855758701897170952) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 8412490000317058220056) (lf 12013756563) (lf 12013756563)) (node (lf 1144019320927797406) (lf 8412634131997808754742) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832853197) (lf 134703328296992) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 909808494495481876) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293663) (lf 15301640232) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 8043699260418551283784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162520133) (lf 1130517867088445482) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260747) (lf 828755800930730020) (lf 3260747) (lf 3260747))) (node (node (lf 783720904639398026) (lf 8486367059599694495788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 9371981933915436531796) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 138001997742150) (lf 811091) (lf 811091)) (node (lf 3506553) (lf 101166478983210) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p39639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac19e811721fd20be17c8d3d1ace064c8dc807f03ea081c3378257045209441028025234233b403c91ab105e46728d5c251237201fc8c4841322ca030c0bd8e22a33b08dc02b8663015a460437183010d6a0bdc38a828b039d0be60bb82f8999b467438842f99a220be46668c7d238204e48d54ccda37207d41118d872376094c6b382271b4e08d433182f905ee0c0466651c1a372012c8c4806aa37f099488581cea37b200c38851bba37207d4113866f0cd6198c17d91a7063946e6337866d237205cc0ae51b983ea46d41268663232e0bea8dbc8050df546d6337822d0462020c12891b2a31307d43378663015e02c405982fb04e6462411682312367066c102518983ea02c433180b305f609cc6d3830122e202d405782070cde19ac332809501be036c1ed8e191a220c7463e8e0f23120a7402a807d1ace08dc0f3917aa1cf0f843328663221e0ffc1fe8dff1bde386402c841706420e4c3bf8e23086214f429f90e6a363200c3b4477f882e01640b680ad0dc61ad43b6837c8d732014370400982861bec37f86b10d721b843bf80ad00120f120fac1f51b8d46be3808188a323464437351698cde19ac3319168a35b061c056917d0e0146ae337866b0cc60bdc17f824d063946a6058827a83eb07d48d3c1770cc6469614f82fea34305cc8ab41f583ea462c6c3866f0cda198c05980bd0466094c1268d671b4e08241058d3d1966012c14f82f7060234446668c7d00d606f409d802522ae056a666d1a1024e04a466691a381e604928d0c1e701aa46240c387070d721cec135519f8cde19b40ad519d90061b1a8cdc7030b5f201437641f5a33a371c1868da702ee07d42d78663037e34f40f18d6723360a7417f519d82ee198c17d919b83ea16bc129824d1ace369c0f181bf1a79466640b87eaa32f0c346e3518b8106462a8cac3fd07b543d604290f4a323073c8c6c6bb0e3120be06a8d10905b010403547dd903207de40587dc83eb25ac418918b1b0e07d40fb882d105e071c337866d0cd605dc8c18d1102ba056c02480f3231a464418e829f232704dc092519182ee198c12680dd05fe030c04e828b055a104c2238d671c32073c06b918f8e3202b435d86e6a31b198c17c82f6a30719948c1518b84a208020e3d1891a2106fe0df801b038d46260b1866502ca33b48c3c081230546160cb81cea30703ec0a4518184ca45fe056873522fb200c36f517b8cca036413287350d5a1b7c0568415082e30f28bcc53d22ef14fc0c651658cca108c20f8c3d9bfe443c70745af8b5e0be48b88c3d0cc60b6c8bb8253049a359c6d3916512da42d44b7516583ce31f48b285bb00dd45de17c866322eb05dc17f51738276056a8b8c66322df02c405982fea2db094c472c19903b116be33182f905ee16bc8b6801b22ca077463e8d671b8e0ae41868e211b4e344409781e711c945b62de866305f20bdc8b78dc705720c3471081bd1b4e34440cc916d00e2359c0f38c7ca2df198c17b8d3d1b8e0ae41868e211b4e34448b681e900e231f28b6c8e500e204bc63e516b8332076a8b4c0b301c2459e18e82faa2cb185c3048045008e16428b1c633228e1a1a8b0c01d005206f28afc04721b5457606d806ea2b718e48acc6870d8b20543628807900e19a28abc66522ab02040a450b58c6642d217cc29f1b8d0bde17c80bd05ed454e34c868e8e8b18bc1ad8509092d1b0e3618744a2a318bc33041a583460694311511f85ae143488f514fa27a451e40a86c5228d45360498410a29718d432a51498c661a2235fc7f90d7e1d6418251478fea19528a2c4370be5450e142802a8eb7191431586a3056a1982360c5530f7e1b043ad8306a28343e4015513f8d8a1d5289ec63b0d1144ee0c18306a2731b143aa8306a26f1d5439fc8170e7d44d62a8879910161eea899c62f08d6142c0888498a2631afc3ac512f8a1619f2896c38b067944ae22a85f28f371fec3cd51298cc6190434746f58d821bd2893c7af0f821d3a3d4c8170f51449635f87430529448e13c82710185448601280270af5447e049815ca197185c30590caa23b0b5c33e41fd84a207f288dc24f03fd44662a891178ff21fec3de51158c760b8414951138032009c1b7511181c201aa871c33321c5443e042842f06660f7a886c26722171c44884c8030e69441e331869d220b0b5433e51038c9a0e3a880c42f0b470e3c2d185a70c4543fe05d802aa1fb189c2c490fb8cd21f2c3fd880ca1f306740cf8622a1ef021463c90f588620f7a879c50508191ece40187b2a1e3141420850ef877a01ba876c62b0c821982875c0e100dd43a61dd806ea1cf0df421f876921cb200c3c550e3810a10bc1eb45598ab2155c33e50e198de133463c50d5810a0cb486a50df88560eac86ec32b071d436e07183b900dd4366216853ca1af038c1dc806ca1ab0fec21483d6a1a719a4182880910161d5a868c6190c1a433e28682d90cf9433630c860d21970b5c864c50d0cf9431e27983c30ba2134433487a9218b205c40350c38c4a195c2c190c18fee1f2640587c8a17f086433487310fd2203a85ec6190c1a42ee282867ca17313cc1e184d6a16f112422c80c2a16b195c34387f52167205c40a50b18c4a12f432d46598c4a18dc32c50af88de11c401550ad84fe0b7416650ab8342093c0f041eb839a07aa32ac6250ca9) (ReplayFast.packedGroup 6 0x31c01781f901124a2e39587b90db54a2693682a319b54a1e06e822704f54a163fc8758a33f040c8cf52838342093c1025281872e337a93fc24b03b149f632b927b8cd21fdc4058808a4f301040b052778fc61b92936ca6324da198c1718ad2a4eb02c48eb5117a22e154a939c663061a0bda936d26d14c549c63198656a4df159429e51ada35a35123d5c80b0f5549b6936927124de1d02938c27f0c760a52937c80b0e924942936c66315a544e62d98aca8e8f44e43a347f98ff61fe2935c6e7015949a68c18cdca4cf115c2b2526590161d241675263a306336a3ccc80b0f3149861028d70a2131c8c8848264a4bf198c52782df140149761868cdaa4b70c1489fd13f0e8d496622985f2a4af373c2108dd8a4a70204929525582e60bfa929c2030402009405e9156a30705c48c1525184fe0b8c1674815902e20548a4524f8dda201436440a5814a256a926ccd70b8a3392052c25722ce02946a481e303ce348462f924d22d302c48b4524d84ae19ac8f085f2a1c34384623524b8282145c6755249846a08dc6a040a584ae02948d6524781ea4682359c2b705ed0be60bb86b2814b48f405282f902c6460a4b5c4290be50be690382f88d670a7c09242f982720a7c8b8806a814b48f40528163046e015c8c586650cc60be4518896b149e079c65f81410a2e315c623819722ae07e40128019004e03a407a8727038243dc62287f30b1e31bc3598c67064600f400a42f983ea462c91e92470b8a058c0e486170c22460c924816d02ca343c62584a903ce0be2924c1c90cca185c3088c4719ca079c88782f98b560be2923c16319ea05948c18cd6a21b16ac887910ca47b095c91e524583f202b435c8724a44b200c3914cb7996e4894648524381b601aa920c0e3077a01ca91fc4250842106c209922b23a2329470283b322bb01048ae523d83ea17748d646b58cca35ec8878d768d5b015c11d80ad0dc61ad438a86df0d5a1cd491e519d810609441008205040e06448ce523d8cc6461414582f724770c0413552398cca0f6c91583e1005e022a91bc1970b3207520e9c057230a074c2cc8d76a3571fcc38a4cbf83c6079c6274cb78426082c68c45dd8cc605dc14f82f722e20bfc18082510bba03540659229235632122eed183239e19bc33685dd19ea32dc0938139026e315c65f818723da48d638292338fe61b2a2eed1830cde19b42ee8cb7a46a04922eec127027204dc2ee86ad0d8e1c040c38c4b23da32da2eec0570476198c36f8711015a1084212922303ce47d42ee85e11391488e3328c6f221e31aa8f6c05703ce488a8d6c1f50476459c3319231246647b40bb9183053e335417b8cf30602059491b8125024e04e46298055235948de8c1866f0cda48d6079815aa3db01d403c807b19aa35040b991eca467035467952318cca10842128d59221e354a917c8170e8d473606880cb239a4654620522d817e0bfa915c665010a443c1ed8ca107fa37d2914c0d501a2312a913c72523b2099a912c2091911488e0188062a44335642cc8df0a3b7476c04646d5900a1b528bfd17f04cd487e3328cd519ca16648878ce0a18b181433490c50fd51b163628688a43b37d42548e14a333160c30291990f8d1ac60bb84a91b0613340b6807d00ae460c35880ad018a03640688d7f18ae486e1d9920a8d6301f402b86e10dc61ac435a86fb0e2a07440078142a43301ec02b819723ea07e490bc713242b2014392521380ae47d2886cd5918de47d4068910ca4230594056808b241f1b7c40186d2a41b032c1098266a41719bc336920700da482609a815aa40f19bc33680410086057a902c02f0d76019c0e886c700261ab43b4837ea32b10a48ca51d1884210946f846bd8ee602b435e86e88d771c4438c86ad0d761b1c3b891d0a4071ad4900c6e3015947fe05686df0dc61ab435a86c70eda47468e88066a3fb1fcc3b651fb8e321ee43b851f980ae01646a951f7832208128fac19703a147ce6cb91f18b3247c28cac07f0cca46528f8c325070547be2cc837ea3db455c12891eb804a08128f4c665084210948f3cd9b221e365a8f2c5c5064a13341e551838102460a8f1d10f1bf9478602290eea3bf036420d91d2a3bb022413291db8daa47664028736a3af010c03551d5810a10a406151d3815a1b9c134873d8d761cf28e8c00506fd473e03c807b19ad473606c80d118e5472e02581bca393176c4ee51c7808247162da806ea387049c03551c180c645f6056917d0d8d46e6129829d03b1459e0bb91668dff1f8c37f51678cde094c335866305f60bfc14e831c855b0ab417f4dc78cde19ac33180b122cd0be6331896b12de176c4b441f58cde07d48dc807f05f2071c1298dc7045206841024dc7838e46246e351bb87560dc28c4c663061a0a7417b41c785f234f48dc91891ace071c0f28c7d1b8e46ae020882f827201aa0e3c1c7105d465e1458301237d442e8858264905f0be469e8d670326015c8dc807f231207d4331882f1b4e09341108d8700f608f48d5919705fe0a2c0e787150fe61b8c06184130159465e0fa91b90442361c11e807b00ae198c0bd8e2322ca02b437186b50e2a46141459196a35707d48dc882f1b4e088417c86170c3606ac688807f2312033c06b8c7d1c3201040bb91aaa32f465c17b51ab849a198c30c861705fe030c214842b21b6)) (q (ReplayFast.packedGroup 6 0x23968c1805d254e473c0b180bd00aa19bc335926122ce17cc18c92c511ca081c114822d033246540ed85a91a32474c18192d69a3347446ff841d1c1d23968c1805d254e473c0b180551a3204bc96b8d8124be082447252d782f2375a68cc05d254e4b5c68c525f8cc60c0c164925f23a6280c2ef8ceca5af015401981e900c61b2c3f9873904ce4b641048d709a330174953918325ae346469252d780ba02f496b53078dbe02b2472c05d02f234e44728dc2a58f46546e75261a59e460c02e92a7239e058c05e805522ce4b1493081e9258e0c0c8e9820725ae346666982c91a314b5e0cc81db0b5a06fa963d2c71a49498605686df10061cd4953926125b206640ec82a31b554b1e6d588e585462392962d2e3047235c2930c0ad22fe1b7c401873525b235c41048d24a3c7473c66b8197231d45960568303258901760bb805d19e733cc12282471a9933ce6b382431bb10176983817702f2460c0b180bd016e015402e8d6719da34446ec8e2322ca01e405686df10061b1c6798d87040a066c69e92f5025e3882679d183059233b202ed30702ee05e48c1805d1ac6375c6758cf325f134068f18e0a99e7460c675807902c602fc05e80b700aa199410280290322066c1ef8d391c1607940198421231e02b42c985990dbe37f440192fc80bb4c1c0bb816300aa19bc33286630cd6109c96b831900ba4c2c03c80ad0dc61fcc3b68d0124c233cc6a68d591a8a1a0c9875261817a498496381e703ca3472930c66b0cde05dc18c80bd016e19943318191032649841028d1d0d0633d46bd930f860613345b052c7884e058c02a8079015a1b8c3f987150dbe200c39a866b0cde05dc18c81cf05164c4c341930f258e341426692cca62702f405b8d711b1e0804988c20704cd4c3e34192c706064c3c96652c780f2109c332866316c24b1c987c4cd1b354c2e335866f02ee0c64213918302c6198c66a8cdd199e336434181e706062294963405d82ee4b5c213918302c601ec02e8cd519ba333c66c81e706064b1a96bc427260e460c0b180bf016e0154332930b2532335498791cf19ae493405685c5221e0f7c371921f19c20c7c19687f319be1db496b530fa306058c05f80bd016e015410292b3254a00a40c88c8119a601dc01781e5015a463c36f85930b32200c67092fd8d8e4bf2985c427260e058c02a8079015a1b8c3f9876d00ba340437287e30f6e1b7c40186d302ee02f405b930f0d064c2c2668d7b04024acc10392e919494c3e03c80bd016e35c410092b3040e4ba464c530b82c6147a8f7c6650cc635c46bd8683099a3052680c0bf017a02dc02a866507820f7c014831f065a08146ba8d41261a1ad202ec427260e058c02a8079015a1b8c3f987150eda1b84402877b0df61b7c40186d302ee02fc05b86652616443c1ed83df07c20c7c8f7832d086e46546808c9d00ba48e264ec0791aa2323401a808a80bb01e402a859923ea0dfc02e839724223272680c05519e6340c680930d8b324b5a8f7c0b7017e19940bb842702c6015403c80ad0dc2201437d877b26160f7c18f910f0dc61fcc3b6930d19e63424681839b23dd4c3605b8665017e05dc213816300aa01e405686e1100a1bec3bd930b07b60f8488786df10061e2c1648dd11b96152c1cd843ea61701e421381630592373c26693038b8a4c0a984c2c919f94c1e0bb9183017a033c06880c7199e33f467b8c8525664c161648cf4a31f463c0e8530387964c060088142a5971994210842525954bfe2e28d70a58f091402a80d1258d4bf61c7839100cd1fb640587ed0c094bee0cd8230a5f30b246c152cd85ba4b3297bc6650cc62b6c1718b60a5eb01540f2803300c54bce13a8318a5e348cc39c52ef84024bb610392e8a5d745f40345261817a02dc0c8819724c14ba60178088a5cf361c9528d3ca5cb022464652e3847e08d46c752e1847e4b7e1208dd8a5bb108471152db848e361a96cc30304d5239605e88e4a5af0e5c1bf52d58b26076a969c54b08894b4604d822ea59f109c8b252cd8cca198c16f8b16a59734148878d02a5931f8c3838186a58f02b4962c6df10061cd413552c38602081c13d46b98642105c00a80ad0d721aba960c7b90e554afe0978dbe9a3b34746b591b3810646ca939c29f24e54af695e8ceca54b066c95252bd8592361a3b1c7f30ec54aee0df81c32573066c11652b781e60be23b9c7530ee54ad60b28cf2a56701fc1108200a563483c05652af8096088c0cd81bca55b1b8405650e5815a111487286dea557493c08252a98592363a953c08325050c269428308a54b020c10f8202a54748d40c352a184ea08b28dcc19923714a7e02a80c70112019494ed2330dad4a6e12682faa4e318949385299a30632d294bd15701ea058294ac25d06114a4e337866d2263013c02581608e3f44c438f52918cde08c4117928d84920812936c2df0609497640c874990161d228cfc5ad038532d6936898324ba336465a8c4703ce336c1518cd4996b4a3492e919f196a19ac021806b01c617ca946c11f24d949768cf8cb524ba010c0709289826a01aa92ecc47251a4974944528f8f2a1d4c36e528da512198c126817705f54a268cf8cb524da260c33686090c36184430c8cdd25120ac466a81e5048603cc09b8cd3009e045424b858f037e070c1038227043e06446408cd7239e) (q (ReplayFast.packedGroup 6 0x3448f280ad010e1b7c11688030da61d84046834f196e15f40e050e79bc202143328cb301820f7c014823321ce0924101923901a2034c999d333232a367291cc2070cca3784887808507be0cb4967816d00f2015405686df10061b1c96a8683268610dc8ca807900aa02b436f88030da6021433283db07c2023c91c8c8d0b3217a29a1c66b0be54b5602a8d671bfe369c6f781e7006a0e5c03350e79bc202143328cb301820f7c18f82332596361c3bf90e7018e4792659cde1010a4b3c0b6807900aa19949a08cb3254e4b2c96d80ad268643542148d7525aa0f7a9a1d2a71afe0e6c967807902da015496d80ad0dc61fcc3b686df10061e2c9958593010a19940ed802907ba0f842205341810a017406280d1018e034c8f280c3085236749598ca899670b6c67986651bc2443c04292cf02da01e402a866b015a1b7c40186d31966439c1008205040e00a40cd83df07ba10a41f092fd8be64acc97e9325805e023297ecca9191a3284644839b0b3207948ff50e7a59e01e40b682db19e6015405686e30fe61db436f88030da619946f08085259635042cc932b1afe4794214802f2636022a659c08500f201743328d8704020814103802903360f7469e83e121ce00cc0468cb29bc31334967816d00f2383c97e8de11af64d046e78253049a4c949a55341899a378499fc2c91af53786967807902da4bf41198055099a09246cd80d1015a1b7c40186c701724a0c6ac81e71c1e09446e78683268217a42c9922121be378401a8067074638222f4c0ad0dce1ee43f285e8a64b033c68252fd899a383c97e8d7b04824d04967816d00f2015499f80ad01a24c9299fc4cd1c1e4bf46bd824100ba198c37187f30e2a0b249a18dcea5fb133470792cf02da01e49a2933f25f94d1606880c71b364acc6525341899a383c967816d00f238140699341268a35ec1648dcf04a609349a5cd591b364d260f386aca68b19ac12485f2a683133470280d31c1e4b3c0b6807900ba0154331934525fa35ec12080ad0dc61fcc38a934105924d1e1568dcea683090402e86631ab20b246e782ff05f60a2c9a052fd80aa020c94182051ab200a40c8819b048a34bc05681e500661b7c8c788030b264bf49105345899a38140698e0f259e05b403c805d00aa198c21a8379267e35ec12080ad0dc61fcc38a82c925be4d0e17f82fb05164d046ac829d1b6d4d0602a918503ce36dc1868d9aa67f02ec2668e0f259e05b403c805d00aa4a0c1028d59004a06440cd82451a5e02b40f280330dbe1b8c40187f30d8e1c5403181cf024e4cf61458124a67748cc393533982ca343a99bc41500aa0c941cd837ea66b02441184dc3861a370a98ac055250608146b1819b04864c5469c520380aa108c9018d92a66703440638c949b2701543b6871506fe0e5c6a88d93032e079c0e848e5899a05b403c805523ca35ac35a8d411aea031c017842303ce0e5c47280aca663200c3c58440a65f0e5c8ff53278cde020c10082050186066c993532d88324cae02a839b07014ca610480a4a3234644056532781be08c23bfc07901a60e6c3bf5315815a079401988e58dc648cc033405da306239406380d300ba3204673919526294c962f78d9aa61332bc8ca8e14a5bb32cc8ca8e18a58f375c6e88c99099a4b1a8f2cd83192235fc26691951af5017647280d1019e017467b91e5231233ea8f2c8e5019e0174953930919e9472e11391ca91cb460c33291e511ca3384887931491cb05e402e92a725ba4b840fa824111ca4c668c48d6ea5bb01748f292dd2632460c95391cf02c6015405681770dc220143bd86fb239e058c332814300224c8c1648dcb1bb2443c9878dcea6471b943f187b71ae233d46c18d870d06146c2a48d808dd31ba40565321a54e4c72970d2e1254e4b6c6b8531982f24c6298ec6b50842361a96bd2db25ad4c6602e91e5254e4b2c0bb82c925bd4b7633292cf1bfa4b748e84c3d8cca30f296fc6651b96375c88784cd1b9d4b2e35a84cd1b0547968c1805d254e473c0b18055259647946768cd7263a090405652d7a5be35c28f2d3192596460c02e92a7239e058c02a817725ae35c46ec8241015a1b84402877b264247946e75321a306017495391cf2596058c02a93191bb235c412080ad017e02f405b8665263f0f7c96a832d1b91147e341851ea63301748c192a7239e4b2c0b1805525b602b498c931da59601748c180bf017a02dc332931507be4b541968cdea6334c648c1805d254e473c965816300aa4b6c05686e50fc61edc1648d871afe33d498e81791b061a0c2a5851aa63b4c648c1805d254e473c965816300aa4b6c05686df10061e2c05f80b70cca35fc67a839b02f2360c266854b1af610fc98dc3e107b54c662f788e4a62f0c0413d531580ba4a9c8c19313a5324934676530f8b8a0f2a985c2dd030d4b6e11f92daa5ab1b8c3f9876d063e00a402a839725aa0dfa982c66f0cda0572965c05d254e460c2128ced1b0e07d41648dd8a1cb152c8725281a312370a930d2330f1d239602e88e524c2459c6c75261a306239466c805d254e0b246b551ff80aa47fa65ac6bd070123964728d1100aa460c02e88e522ce4a9c9628cfd239e058c05f80b70cca32d467a85c5259602b437187f30eda0b24672910f07be338492fc31f065a4a041be4cb5a60a32d28e8d10f1c15) (ReplayFast.packedGroup 6 0xf6c1ef83e100520cb464e8e21250608141018249040e37bc61e8d531b2e377420d81e7006a48ac8ed92b29bdf19948878425082e37bc96e92d5006a4a740464e21878204fc337866d0d6a105c6bf8d51a32a057264ec665086202141ef832d063e00a488782db00aa3274941820519e6092405686df0dc6200c3f986c70eda4b546a892c71aa5354602a837d07060e5c2cc8d50993b1994218808507be0c7c1e080550d6a4bb43b687f30dc64b6c056477f842a32743bf824702d6085403c8055015a1b8c3f9876d1c424a9c6bd8de125fb4a9c19292ed80aa0df41ce8d80a5cf0e6c1be4e218efe091c0b582151b863224710821502d601e497392e98952354a973c24700aa02b425492c6a5cb4c4410152c781061b8c3f987150dbe200c39a86c7048e017402a8d9703ce4acc1038203004a06440cd81cf1a560a2c97a812702494ace12382669c43091c03c816b00aa02b437187f30e2a1db41bc8e211ab248846cd81e703a2004c1c14e2180f2015405686e30fe61db419285951c420df268ac0830dbe200c3638055040a066c68a803303d2019c710c39d1ac116561928055015a1b8c3f9876d0b293226041807900aa02b410a805d04924a943568201040a081c0c88c891c424a0633686650cc619ac219853d0186492e07285649c431b7c40186d300f234ac65080330111322603c8055015a1b7c40186d3191200cc9728deb80aa16640f2918e99131b7c40186d300f24ba46444dc3848e01e40b58055015a1b8c3f9876d1af635046e18de1895235da6e1c05523e11dfe10a8e0f0efe32762548d188eff361c041928305b633cc0b5807900aa02b437187f30eda1dfc61dc4a91bfd1dfe192877f13930e74710477f80aa0df2373c6e30fe61c5436f88030d8e361c04192831ace0b6c679805d00aa4b9c12481e503264bd410281cf024e009499e45978472090c6a242158cca1dfc10a910f1bfa272461d82c91bae4ce471186e70482109403c8055032e165c2cc8c9d231d30ee06380d3261127263bf8e230cca08548878dfd084a021403c8d832506358c12285991876133c6eb816b139130ee3bf8d83042a03449a082491b45272604292831ac630ec332910f1bfa27248ff8c9d83ce368a61dc665221e37f41cb839b1bd6435470a49c98cca443c6fe808500ba092498a92390736385210ac77f042a03446d180d30bde3852356c249256508563bf8e231c16108410a8dd7099e360c2e286ad0dcf358c94091668d5b1dfc71184cf1b0601e409f86630b2e368c0f389c924961ab22cbc05d0cc609346e182fa899f01e402e80550cc6020c94182511ac6081417f82450322066c1458d3903ca073c38c87b90dce4ce405642158efe085495392f8842b1dfc97c877f1ac6388c210807902d6015412380ad0996133c64e8da303ce08522cac599070508560418247015a1b8c3f98715187645fc10382030322066c8c781cf1a72165c2ca828d042a431264ec0830dbe200c369877f00f20924959820125da32ba3bfc05d1bc21dfc64e82c925fa033c06380d3258e094c6c99166a5fb1dfc6f08c9d059223941208085259e05b403c80550cca02b436f86e310061fcc369878b0eda4cb48b38d8f25be4c346e892fd258d480e1059202a65b4b3c3bf8de1193a0b2499688e4a61b021402a930ca65b0174125923900f205b4120932d1ba246246dd532d8496015405686df10061c04332910f00ba4cbc02a931b815a1b7c401878b0dc61fcc3b68085261b19941cd844107c20df418f83dca5fb082c2149203a6364c9264ec77f1bc23274164920301a2031c06992c7049a4cca901cde10efe327416488e5010a199406083df065a0c7c119910f259e05b403c8055015a1b8c3f9876d25fa09349a492030b3246b297ec8e500aa4b7c6a6930d1b9132766f0805d193a033c06880d32666364e91c8d08993b1dfc97e88e5048219946f0910f010a4b3c0b6807900aa02b436f86e310061fcc3698715269a4d249969345232a435421483db07be0f8418f8d930b323272996d2cf00f205b4472824100aa02b437187f30eda4d3c2cc932ca69f35348d6d1ad1a914d264728dcb1aa64d246cb534da59e01e40b6877f25fa23941208055015a1b8c3f987150cca3784887805d24724d3c03c816d04820154056934d21cd4d466e582fb061a36c29a7d3451be94d3636f88030e0201749a6932fa65e152c68150e780ba198c6a690e705f54d3637187f30eda1664995534b85160bfa91cc08524714d16120805d00aa198c6ae8dd1032e166417f828b03a94cbe3318dcb05f60c040c68d02a5fb0b243bf52cb865a03742085239885232ce07280c28eff01743318cb30efe4a9c6b88dd984a60ab23bfccb311ca378404292cf02da01e4332877f1bb20304119825104920f7c96f8d4d1b1e0cb42cc80d103ce4cbc6e44dd98efe32cc4728de100ba198c9a08dd919e608ec12282fb1a8a439e1868d489bb31994042820500520f741f083df0852066c1008207221e4b3c0b6807900aa19ac05686df10061b4c97e48e583ea37623bfccb31ae232dc6c38d41048a32cc6b892cb1bc2021433280c1049a0f7c18f832d0efe239265bd1a71add32ce6f08085259e05b403c80550cde199465980c104660f6c1ef83e10052007418f832d21ce4a9c12592cb1aea35ac3bf8035072e)))) (q (q (ReplayFast.packedGroup 6 0x4b546ae8e050b5616646088c150b8a0b7c6e18b5d04ea08020eac16b00f201541ea81d519e602b437287e30f6e3224164805d193a38546c180e5196932760b582150a3d07560b583d500f2015405d80c119e602b436f88030da60754684842b059235fc9778ca883ab05ac03c8055015a1b943f187b7042a185c30883790b56492c0b5807900aa02b437187f30e2a030405d82150cca198c6448599182a0b2417186831b0647dc0ea4c8982d601e402a8c8501590f5661e8c891a9a0f5402e86650cc6360429e853f1b260e6c6dd8c9c9b03085403c84330862372c4728dcf0b320c9499b92e71a5f1dac695c8050ef532266448c3d882e106c20a8c3c99130f5421b805d0cda1994331866b191249ba65ac0830492030a650c08507b5327602a839b0efd32260b583d500f20154219843119e602b437187f30eda32246a98c9d1ab1322603c816b00aa02b437088050ef61b7c40186d3086210cc06080bb042a32241cd8e211be232d41e483c50b8a00146504c8980f205ac02a80ad0dc220143bd86df10061b1c2198431042a34ac6f88cb519120f12695c2c900f205ac02a80ad0dc61fcc3b686e71b86166495291ff266e079469743d5842a01e402a866507aa36c46c08dd71b9605b48878dcf19e6239405686e1100a1bec3bd8d2b25cd36c63328419082a34026c0cdff07aa0174679931100f205ac02a80ad1b620b24332910f0dca1f8c3db86e1100a1dec0b5821500f201743738e1d0d06146c2a393091b014c461648d7726130924984530d80aa02b436f88030d8e019c001918ea613020c100930184ee030a6ffc3d5042a01e402a86650cc602ec06084131bfe375c61c8dcb02da443c6e78cf311ca02b436f86e11006201436987250ef64b9c0028013064e0ca49808d710596171460b81f907921a042ec83e521894c0635682011932081c1f4808ca5cf4c3c1e28d7107d21ab464c4e1d9c16360c1e286ad07d232ba6ffc3d500aa0854209807902d633cc0568c851a121b943f187b71bfe0e940b584130a3e3872925cd630a3e359a6ffcdb10cca443c37287e30f6e1b84402877b190a05ac20980c10176085403c851f262a382c9878d829b631b8440286fb02d634ae10a80792601342610a86650cc637f46a98dff0d060b246bb92a51a5607944dd4ca19aee1ab41008ca1040e023265ac3e919421ab41648d769913015400282c900ce35dc0f292a51a55321616486e68eff0de41be8381063e0c9495992211c1d0f561cd841700f201541ea8dd71a9a05b44728cf30b3232d21eac41700f201540b58cf3015a1b8c3f9876d0dc2201437d816b0736105c10a807900aa4c041be421580ba08543bf83d5018a033c06880c701a633f467b8c85049a01fc68485dd885a030a1eac3d51912459c92543d587aa0854973924b191212a46a98d031b2e05942ee8db09913492c10a805d191204fc337866d25ba093407292ed818601fc0ae52e78efe239296ec6650cc614f4336866b0ac9492e1ea82150efe364e2548dca87ab1dfc03c805507aa364c4729167084a363c6ea8cfd04760e740b2812f1bdf02b436f86e310061fcc363876d00ca00141be4d9387aa32243bf807900aa23942128d61191a37ba1eac3790cca0854331805d191214f43bf807900aa0f548ed824b11ca34646c98241256a02b49259346a56b198c0b282ad19f9492e192824b00ba0154336866b0dc61fcc3b683830b26076c010924b258d364e9538663055a35c2659c24d1b250f563bf8c8911ca109403c805d07aa32cc02a8d611bdf1db43f986e3028202b26b0c42506f201546b0831f064a4acc9108def07014ace33290e7810a0f7a659c233048209146a08d5d010632ca6b0c42500aa0df41c1839d0b3235821eac77f191223942128665042a198c02e853d0a7e01e402a839b21ce0f54959859925ba090495a80aca567015464482150cca198c02e853d0a7e1dfc472839b25654b761bc86652442166404283df1a8200a494652b3884a36ec1c043d5884a0de433286df0dc6200c3f9878b0eda10fc1be838107c20c7c1ea9220a1cf0e6c3bf8c8911ca109433282150cc6017429e853f00aa0c941be8dbb8ed2200c3c5844499130854335842d0be6017433180c10efe08542199351042a10b433585f300ba198c060877f042a10b46448dd105f60c346dd4c89842a10b43358c890be532761cd805521cd322664e8215086203043bf805d0cc64d1c20980790efe2394644824100aa050405686e30fe61db41cd90e7864a0df264ec77f042a239464482410862104c060807900ba01543318141015a1b8c3f9876d0e2a439c0cb8599266e07549a58dce99130854216866b191217ca646c23b048a3512644c77f19124a9c98c8d7099131dfc20980c100f2017433181412566327464486ad1ae20bec1868d6e99131dfc47284131922322464652b38efe08544728431082635ec6ac8c89848a322264ec02f064a0fa404586d70fe61db464e477f8efe033c06880c719ee0b2495952d5885a10cc6fa52c78496030a959ccf50d5a3212654cca90d5a35fa3bfc2c90efd379e1ce83971bcd48ae1d0843ea3b7021433283df065a0f6c125923901860374878418f80d248d40c74e21886637fa6f7c39d1c1137762168e18993b0154973477f82d6085403c86650efe0f04042910f0862) (q (ReplayFast.packedGroup 6 0x46fa0e9c32903aa085403c80550cca0f940e992a7258a02b437088050df61dec28f8c15059223946e5910f2606373a60ac51f0efa0f9403c8055065207540e992a7258a02b437088050ef61b7c40186d3042a199460a8dd111ca0f246e78085232a10a49018c98982b0b2428fc1d3254e35bc0e992a71ae2075410a866f0cd60a8c966831925ed074e3be83e50652085403c80550cca33cc05686e10dc620143f9877b0e2a074c28f82c91ba2372c6a688e5221e079c6e791f5261e164c19190df1b91147e0e9877d07ca01e402a8cf3015a1b7c40186c70652147c6e88dcb1a9a35c40f38c1521be372401a80670746375260ac0830b26305228fc1d307ca01e402a8cf3015a1b943f187b7042a30f46b392e90a3d30f61f2807900aa33cc05686df10061cd419482150cca198c0f389bb05be09aa0e9c3e500f2015467980ad0dc61fcc38a832903a60b246a688e503ce16648fa41d399e60f94194807900aa074c6a68d7111ca079c0418599182b463c0c88203040e45fa0e9c3e500f2015467980ad0dc61fcc3b6832903a6359c6a088cf1ac1147e28f8d62919f030468a41d3842a184430b83790b560f9403c805519e602b437187f30e2a1b7c40187350652079c0e9808322fe09ac10392cd04060a2c0c881ce83a70de433286631b0e074c2cc82e318290f960b5816519f90ca63be81d5042a01743328d9d0652369c1f28d97119e10ac4698d6b0b8a2aca469c251264d0f968b38d451b4e19bc33286170c220de42cc85ab182226d40f283e503de17140f98d9b145e465411643e59ad6094468e432983aa01e402a8d8f02d6369c12380ad0dca1f8c3db83291b2e363c6d3816b042a12a428f8da2865307546c7816b00f201546d38247015a1b8c3f9876d0efa08541f292a7065235aa1f2cda71b3a0f942168d60919f19948f3477d886e1b9e0ea93428d03079c8d643e586f2184430b85ab0cca198c6c78d451b4e368c1eac6830b323052194c1d52551071e6798c8d038d0c9e06080bb040a08040c88207237d0ab603386c710061da41be41d5842a0174332866303aa092c1568413187a0ca499092cf05922394210832701ca030c46985df119d0ca661e841304960de420e8423064e48e468c43278cca198c70a8e0523b614f2156c1d50496017434081d50496017433182ad06520c9c0ea824b254e085402e86e707aa0f94164877c87ab374447280e524720f54061477d8cca198c6c38d711afe1a0c07288d301851b9e37382c91ba210ac6e546e79afe10ac6bb432986520c9c0ea824b254e085403c805d00aa342496b80ad0dc220143bd8c850efa01e402a81d5254e4b5c3734d09864e0754953807900aa342496b80ad1aa237442168dd69aa31b84402877b064e0754953821500f236c497c842d086237741e48e049a130c9c0ea824b254e085403c805d00aa4b5c05686e1100a1dec6a88c859ae2374447292390792373a61cc2c91afd0c9e0ea824b00ba0c9c340c16b25690c9e193832983aa0174331824b05590c9e0ea824b042a01743328329064e0f944728dd71b96443c94083d587aa373a1f2d2a725f20b246f0432780f201540ea832925c202b437088050ef64a9c10a86650cc60f9461c8d7111ca372c88783271b9d0ca619481d5254e085403c805d00aa1994331868125ae02b437088050ef61df46b888e51bae0f2429e91db1b9d1df60ea92a700ba199433192f90a7a476c1648d928d030ca40ea824b254e085403c80550cca4b5c05686e1100a1dec1f28d7111ca0f246e78085263d0f9637287e30f6e07549538215190a1a0c28d82c90a9633d2194c1d50496017433182ad06510f26192930e86531df4194816b16ba10cc6e543298efa075495392d7042a01e402a86650cc602b437088050ef6342461c8d711b96239488784331b9e375c193c5c525ce305c1e4832706520b2c34083e507ce4312684c1d5254e4b5c03c8055015a1b943f187b70efa0854642851f0592360c2198d768efb075410a807900aa0e6c6c0816b16ba23942188dcf064a4b9c3be87f30eda34226c0c1d5254e4b5c10a807900aa02b46c086e1100a1dec6dd8dd711ca10c46e7832525cd36ee0ea92a725ae01e402a80ad1b020b246d8d2a71b0610c46c9c6e30fe61db495392fd1af536061cd81d500f2015405686e30fe61db46a88d099a1236aa6a8c07900aa1b9e05682c90dca1f8c3db82150a3e1b9a684c24b0546077c2c9838096bb05ac0b68dd683ab01740ea8b5d1a1209340fa92cf084a108490e92391a3212a47054d09882610dc20b92dd1b61133e2678d829a070174331824d05f60c3467d4b5d83aa0174331824d05f60c345ae816519f52d760ea81f5049a017433182fb061a2d746a44c079812176c6034b5d80ba198c0ea824d05f60c34180807900aa091405686df100633ec38092bf030d1dfe11e918487ab199404192ff119d07561ea81d50bde37420eac3d500ba07543bf8b5d193b12a4644c13f0cde19b468c8d511be92d7602e813f06f2109468c8e192472092495e477f882619949678e23084a10848e8931083ab07541ea8b5d02d601e402a805d19e602b437187f30eda1dfc6b086df10061c0433286630a7a14fc2548d031bf2272609781888eff015461d89c90efd2d7610a86650c2e184433180bb018210b421984311bba) (ReplayFast.packedGroup 6 0x486c0e3405d80ba02ac98941c79bae33f433686650cd615846e8854b181102ae0e380e10cde19b490380aa838f002c1648c628293002c62580d718e502866c386170c2235dc2d5877b23dd01766bd8d870842350402b800b18ae038466b805d239e19bc3368cf5014202b40648c91008202ae944815a8143361c2108d4100ae1b8c3f9876d014212a46bb83250ef60e0a050cd870842360c266932280bb017411f823d1a99017635a8d708017198c02e800b1bb2460c14680850292071c05080a7001602ac02e86650cc6335466c82ad19ae094417d82ff040a0c041458029064e0f7a156c1490156336466a81e70cca0a348878ce10782071c05480a1014e002c94c80550c2e18440fa85ab243e07cc4b491f5236a1aec8ca839b19cd0a368c1828c851f1f8c378428d8292071c05080a7001602ac02e80550cc6335466c81e70d7a020c8c58251040a081c17d82ff0322465a0e3c00b051a071c147805d0cc637620e3c00b00ba033c0698cb3038d0a3e8c1828d02921994887800b0156015430b861119aa338466c81e7046e07d42d584250b32478c41d919c851b002c02e86631bb20a348c180cf0156333a146d1830292002c16d80ab19b2339466a828d08422392146c1e70156339403e800b233a1af20a4c00b01560174331824d05f60c34931400b815649a40a480ab051e002c953828d055a059c8c18cce855b199488780ab07b602ac02a918319b2473c67680d1084a02b437187f30eda0ab492f92b2855b19ac4b5400b8cca0a3c88781490156015400580a10152133c21892b3063e0cb48c18cdf19b2338466a8de7006a079c156400b8cca0a3c88780ab00160f6e8c18ce08017052414791830b2e0f04055805519da336466a921f084a03440f383db25660cb466f8397261a1aec00581d087b702ac21484310dce339a147c3db051e05246799183015633b435e8cd919ca338466a807d0842119c25484ce88cf034402a80ad0dbe1b8c37288030fe61f8c36387350e2a1edc0f380d1010602ac2548ceb0d06119c01292e488cf020c055805508ce4bd40318cd3005a00d40cd802b0656337a233c0ab00ba12a46758055024e049414581cf0a3a33a400184bf00cd0a3e14783dba54e460c35e434f8606061a147c14919e6460c1bc8d19015633b46728cd5051e059c667428f80fa02ac66c80d10b290a3697192c51ad50526055926900ba19b4332851f02924a9c12586b10df61af421b808507b60f7c96592c68293147c055805d0cca0a341478085221e0f7c670802702910a3e28f918300ba4c2435e428d99e6147c055805d00aa19943be83c1010a0f6c1ef83e10052009c18f832d22ae337c6768cd5243e00d41cb842507061da43b58771100620143dc87610d5e1c641a7834d251a02ac94c85cf0ad630dc02a91cf19ae065c8fa9237002a0794147828d08ce46623beccf323060de468c80ab00aa33b466a8ce50d7a166419292a50706334c3b8819303ca1ee438c81d08d6319bc33686650d611af605593128a3f147c35e80c1254e460c37dc0ab253201746738ced2472493235ec0ab0a3e1bec35e918319ce10ac67046fb818202ec055929900ba19942168ddd0862339c70281490b8a00941028d7e8d7b147c06080ab00ba1bec91c86bc8df702ac2678cf32306104c06080bb01564a646768cd519ca493403e92a50d5a08146698c810322031c6f5451f81561bec28f84cf119e4a9c96d877c919f02ac37d851f099e33cc3be451f818202ec055929900ba388494084310a3e17146f8477da306034c20980c1017602ac94c80550cca3384676910f249a339495286ad040201f46698c81040e02b401983e9241e023237dd1830df51dee6c385991a811bee069841301564a6402a8ced048e1bec95391cf249a10c4267931a8df702ac67682470736034c209929919aa166437d924d08621b9a37dc0ab00aa4a943568cd31902079490246e7815633b466a859906f2184430b85ab048e034c20980550cc6133c675868311be02b437187f30eda4caa35ed18319cd1ad61218d408d6302040a480f5018603740b04681a3621b1a28fc0ab00ba19946708d7723d60522267c16f230633aa194c0ad26621b7a0eac05500fa1af499b40ab8156033c0688cf703aa02ac0678d02842b353447286650c2e18442d58dcb0b3230420eac0ab01a2033c67b80ab01a2031c06985ef1b3a37441648ca8838f03440678cf68157085402e81d5038e104c055832903ea459c0e986e7084a48c4469931d03ce133a194c3290592071c3be866524ae2394887842519110f9696692f68653071c3be81d5042a4b3c0e98329084a108464e86651a010ca633786650cd623946c380832506359c18c8d1103ce0c0c4ca41d3a3d2369a0e3c1d5042a0ca40e981f522ce071c1f28681099f015402d86650c2e184433189bb136e176c0f985c5221a26d21f2c1d503a6459c0e381f506521df410a805d0cca185c308866307ca133c4698d4103ce26ec4db85db136a16ac1bc86b10d69133e3be832903a60f940ea9167038e07d403c8055085a147c056816d099d147e02e866303a6030417f828b05f60c043be832907ca10ac0ea9167038e32dc19388cf1aa50c9e02a81e7064d0f966bf825100ba198c17f828b05f60c0402a8d7f01064a0c8c582051aba081c0c881e7046e))) (q (ReplayFast.packedGroup 6 0x4e4022806b00e2038c1da8f31082e3cba132c23904c91cd61648719864e3c7a132c0d50606099238ad1d90e491bee83e8ef5209204ec03890d7075e421420b90808d6b1ad478d46f185763d3a1a7c0d5069d1b9e02080db23851ac606886b10dcb0344031803520fa01a403f8207013a100c84283a5210d1b8e7df86df85923c3a35ec2c91f7d1ad61648ff68d63489c0fc46ad8a7a11cc274431b8d321a4a189c31b0cea0c4a2cbc7530f05147e02291108a37010c94443e5815649cc02e43df90061be2156c0770196084c01c8088838f1c040c340ab8016317a02ed18300b90286021866f0cda49e202ec05d254e4c4c00580ab18c60284071920b00160ef463140ab80ba4c1405592070cde19b4904924281434d0c2f780a11b9e01749538d7111ca17140058c6301c233f4336866b1ba24c14020806f077637542b284091b92153c1f18bd48143028402e92a7267d0286050805d0156071c16480e1254e33d406b80c91afe3244216807f02f24b1a0e3c5ef00ba4a9c8e780ab02d60b2495392d70496361c6bf8421038e35dc28f85a903b5071e0708059064a02b437187f30eda0df49538391072601bc0238d7481574a9c0e340a180ba4a9c00586110c3202846318dcf1ae2038447285c5015612ba146c0ad0dca1f8c3db851881430174953933f00ba0ab4953866f0cda02840ae80e1008243ba050cc3925f219ac33685610cca198c26682c91b0e0a3467a405d8142335402b8ce500fa017466e859719b2333c0b380d519da108405686df10061cd49a192d90016311c07181e323c2334a10ac04721ad0286050805d1b9e01e467e816524ae36ac6c78cfd01aa353402b8237015a1b84402872511ca002c631934301c60ef41ef806f1ae2005c10a43df846e002c631866f0cda065c2e281f90412082c6928c99008a45cc921421581c619bc1de91e100de006c02082310405074e022806e814301742cb80a103a635646cd8d0500ae0c0c06a83e502f2382a0e9c0a102f219ac337805d0632002c1ef8c5b1a8a33dc0e98da71b46015c10a40a180ba165c0b580790016199433180a118de35646cd8e0f1a0a015c18180d5267e0f947059305010e146c29e91770e0e1f8c372923f0159146e20986ac87cb34140b58079259e02b436f88030e0206342a48e0881430174050851b07be4c141f28cfb0016312c193c041064d0f962cb816b00f21994331830301aa0f946b392310d6214f48bb87070fc61b9405684a923f11ac6335859487cb0354181816b00f21994331805707ca108405686df10061c048bc86ad80ae020c060842d0402081c11191df2302078c69943e580ae0354181816b00f2199433183e50a7a45dc38387e30dca02b420e8c3a87cb015c04180c11bba0804103822322f6078c69e43df8cd619bc02e83190cca4c1435683df06060f946b392311ac6133444d821487bf01041ef8d0e87cb036c02086b102d601e406a80570b2e108405686e30fe61db4335866f0632085435a83e526851ad6210805723e237f2358c04107be388a356c00b0cca198c63e8c4b21c231e4181868316c1146e335866f0632165c0058c5b1a8a33dc0e98da700ae08546d1851b0016316c02083271b15146e02b816b00f2325406480ad0dc61fcc3b684a923e508562cb816b00f2199433184cd0d0608545b081391296060c0c0851b015a49dc3db40a18cd6017412a80a1038e4c1403f80db0186165621685f281430b2405043e5876601ba050c66b0cde017418c83e50141119e37280ac87cb01740e3930505920f921efc4cd07bd0f960208087086e47941efc215064f04e492142158cde186c308866b05620c541f240a18cd619b42b086651ad633d46c18d7f060613342a58b5880bb017405b80bd02c6028466e8ce519aa01f402b8243262633b495286ad040208142108cd31902081c00d8039042a05040648cce842b002c62383ef07d2337c86d8ce68143017410a80a100160c9c63143db835600aa10ac66f0cda085402e80a1038e0c9e05893050082119a156c00b0cde19b4164821518ad0a36341854b1819028602e80a10016318c337866d1b56056c09d9274814317bc05042158d5a0572050c61100ba185c2d580a11c1e4884702866d0cc619ac0bc8d050ac2382c2a586831849071e00582c918ad028602e8cf31a3247e403c80bd016e19bc30d86110cd605e419382c901424a94102821505620c5c1f284cd1a72385468786ad038e32ba050c0a11b05071e1f480cd0072484202ec1c70016311c02e80830492081410a8cda838f071c308800b18c601740418249040a0094356866f0cda186c1ed41c780f2017404182490402081c35692a502d60a341ef82ad038d147e070801b08cf0ed403741c78016071c63743df81ca10ac06142ad80ba020c1248205051a006c07080c3070e01ba0e3c00b18fa10846298057038d08560708214851b05ac03c86111a3247e402e8083049208140128201040e1ab4952866f0cda186c14683d5055a0f6e07082150562049409a815e87ab03942ee43278c22185c2d5800b0cca198c6298c7d18d643841ea8c78855b002c0e38c6e851b184430c84ae842b006c41741c78016314c6398c4f1882090c01c83e9019a0506958808c80bb0174989816b16ba373c6b888e5095217140a082148157002c631837925be) (q (ReplayFast.packedGroup 6 0x1dec1528139187a1db240bc23703c6205a61ec0f302720454285846b02ba43e416c87e6902f032c01c8213102d1c5e35e82370dca065c38b92150e6e30f47938f031d4a0c0c064820b04d130f635e80ad0516065c11b86e50e2e1c9c8d581cf03ce078c96086db188230f461d4c41859239ea61ec7830196082c09c82c91f420114044807100760eec83e478385923b3a38bc1f90e2e082c75247698e261c6636a80888e2f07e4164820b1d9d1b9635a87190d7a02b43728f11200a395c0b58f450ee20a2c802830303ce08dc38b81cf00061cea38bd0050606034496487168dcb1af411b871900ae02b4145807b032e1da473d8dcd1e4e3d5c0f380d102ca11a43bf8ef50e261c5c8c692150e0e1b3c93581f900921ac406886e500d2062406f843b21091da63b481e7059238aa3b4c28b0efe1c5c38382c91c563c0c068830302ce1e0a35ac6b520491c663b4871904ca04e461dc2c9209130e68fd837e986f00bc04446bd9e1e1af47ee46e580aa1b92004c07d0011063e02a818e8d9708d4365481780ee47720a0c0770281204e02b918e9023032490841d5883a075235dc0590d75203e1999100901b034c915480b88324b4a404c07d261d0f2603e83c8900b016491b480380ee4a7a3fdc0e110591fce03b93248fdf08f490c47e9801643823f3c04f03791f960598dc68fc7199487b406780aa019a031c05500c5019602a806480d3015403445858c4e16122c3c6270b0d073e02b81ce811b01dc04641f980f607e20a1c07902850dfe02c837e811301dc04443c780fa0f1a1bec05906f90e0e02c8382870301641c041d180ae07421e2c07d0789022e03b808a811f01dc04744918c521242247c629091d1236314848c879701f41e546578c4a195a32dc6250cb5122e314848a8b13189c2c445818c4e16022c1c6270b050c6e331831a8faf1fec3eb47438ff61d0a379c7fb0de51f2e3fd87ca8f83202c3f7478590161e12397c80b0e5d1e963f987a48e1f1fcc38746ef8fe61bba31fc8030c7d15c640185708ef3200c98346ab90061aaa3afc8030ef11d763af875c8ea31d7c3a847338ebe1cca390c75f0e411bde3af86f68f7f1f043df47af8f821eba3cfc7c10f3d1e263e087888eef1f043bb47e18fd21f823ecc7e90fb11e1e3f487868eeb1fa43ba47cd8fd21f3235bc8170d6d1f6e40b87da8fa7205c3e947538ea61f9a3cac7530f291d9e3a987668f731ee43f247a78fc61e9a383c7e30e0d1abe40286ae8e1b20143864669902619a23f8c8110cd11fbe40486688fd7203c33447c5901a19a231fc7f10c7d18163f786048d6f1fac30245718f8a15c200ac6b700291abe35780148d571aac00a473b819e015439d4c1580aa0594068812903ce00c439d477f80ae1dfa608c64322a13026331915296bb020c88d41fd810607f24dac05321d10f5e04283d6813b01fc04e43d9810a0f621eec08507b90816041820483ff020c0ff420181060802101c08304051a5633186948d27198c349468f8cc61a3a346c6630d191a463318690893318bc24c44e58cca1392273c66509cd13a633284e889c7199427145918c5a164224fc62f093d126e317849a892f18bc24b449d8c5e1272330c62b0cc113ae33284ea899f05ac26749958016488a4b4c137256d252e02290ea91bf038c8f048d3801631f2467c00b18f1226e0058c769077002c639482f801631ba3dbc00b18d51cae0058c668e4b002c62d47238016315a38ac00b18a51c460058c4e8df7002c62546f980163112376c00b18811b860058c468adf002c63141598d3619f2056c1591fba4094793900500ae08dc03c81971eae059406a856f1d9e082c0fc87250e5620143dc86e10db602b4044802d005e00ec01b86fb1cf515be8128f571e4e059480280791b9a1c5473d84691dea15bc09b90488d9744240fc456f81e601240f38197046e015c09280b102f242242b786b1825e421a2b7c0d50d621b2c3f9870503121524843446983ce03540b2819700f208dc02b80eb025200c48f686c70d921b2c40188050fe61aac37c87110e461bb43828015028647d48c281f9020e06242b78469059618f410684f521891c5613286df82724122132c041248505660ac86df0d6a08e43db8f0f1c563a947888f0303ce01dc105819703f21c5413247b782d61af402b82c91cae3aec7a280d103ce00bc18187710e774a8c03146df8d6a056436f8f111f7e395c0b581e70e763d120c7c54f074a063a39dc73b0ee304bc809473b860603440c380d104721c1c3f1873b25b11cc63f487308dbf05643db86df059238ac78187711dbe04dc78f47b78dbe015c0cb82c91c563c0c0f387711dbe03cc09281791e6a02c407980490606059c068807b047201fc0aa87b7100a1c940fc8207013a04548b2846b19c610647988403092d1ede3818783830e1df60978f328ee3079c0688239025247b436587f30e724b6239ac0d123d91b8e16a822882b31ad411c86e30e6a3c4403c8f4501aa0c0c3b48ebb0ef61dc47fe415782b219ec0ab477b805a01147c281e3042647723b8c1390eda03cc93a81248edb3aec7a280d51e2201e402b8eeb006e01ac03880e3076a0eec808900d2012105c1f992108ed30c9c7fe473580ae08e403d81970e6a0b247528f030196082c0b381f90e4a20143708737015a09940f18f1f1e12) (ReplayFast.packedGroup 6 0x83481b846503ca3e3c39a89691dde03ac3558779207a109c212903b095240c239ac04b006a40ac201858f076e0dc4365c02903851aae375810488cb179c067816500f208f40cb805705b61b2c03186c70d920f7c8de87790b5e1dfc909827f0c7a0a544b487411dde1eac0758107207a1aac0a18465084e13c426846cb81be08f40cb8057005a00d48158403013a081c0fc87ef0e4e48542c99233255a437c034837b2061179e09489691ddd0836067816512d23bbc018820d00ca1b3438390390a23153c0c4420d874a40e20c7c42b08bd063619380ad031a3efc72b818f12d23baa0c7cf1101d600c47a2812925561cd20c6c327105e02b465b8057032e06340c781e303ce31b47158c6b041a0d060aa8153193908367148c7d046a38ac71480eb01aa390402580df00f60a7c28881f9040e0274202815b05ae0af42dc81be831f32dc19380ad05b61b2c671818d0d9632dc05685e712d2336c06a80df032e08d462b804b0682081c04e84050806056c64682d70d8e06fc8de81cf051616e415e418d996e065c02b8327015a0634062818f03ce38ac7488e31041a25a4714420d82ca31f411a807b1965063e65b8327015a1b2c0c78e2b19ce065c11a82db19bd063e0c686cb196e02b42f3820d12d2049c6428165018a02c4059823519ba3bfc0c783a5060223bc0344c85816202cc11a8c150e6a0c04477cc850d8d08364b4820c8e1300a41b8420d99ba336c0b280c500ae08d403d809311de08340c48439087a4baa106c0c50e11063665b819700ae08d403d8327031a049c10681e71c563a44635816501b232ce659877924d61c0496081f904ba061a106ccb7064e02b416d86cb041a338a674c3a50a9e01a43668707031108360c686cb024e32dc05685e7041a01240258c56841b25a406a8127032e315c1068207013a1434633840899bb38042348efc831b32dc0cb8057046a01ec1938cdd03ce38ac7488c6b02ca0364659877924d61c0496081f904ba06342a78e9299bb32dc19380ad05b61b2c66e8ce39c56338c673c9691dbd338e0cb823519bf04a439a86c7237a073c909863d04fe0b3c892874a99bb1b2c05685e712d223c466dc129025e3bfa66cc00506f91b2e3658f0299a7010406d90ee802b122401e8014996f07c47874caf81ae32ba639cc6b03e231cc65b820911be3e5a667c489020d32de06a834098e7065c0208cb7040e02742868409136a065c6398cb781aa08322f3c0ad03e231ac4b485e6995f153c654c779235d30f609d806a8bcf32a40938caf1952049c06a8165032e015c11a807b027238a414f80eb187a390402585e71d2214440fc8207013a14342018e831c523a4c24f8489135914460b28729242a1bfc38392ad028606242888e951d2e10942548e888bcf035411a807b196e07e4103809d0a1a056c16b82f70cfe3a5c20d926b0f72179a65bd215255a32ce20d8e96995f02c405980d502ca0a7c17a8301030e1c2605880b3046a1c24380873d24763212654c8f104ca38a463ec12b1d2500561908107051e0052635c1f1032e08d436581e303ce31ac7558e311e7a3d3c10580cb008a07e496086db18fa04ec03883bb011200ec7af4c6b83ce31aa64ec5eb0cf93256031802f1d9132160cb91bd039e0a2c17a46cb9e9e02b43658c85192a25a47704c998596431264ac12d1ed532160568c8512d23d3a642c6cb03e232147704c91a1f20712646c0d10e6a018c01a8efa9913163c2044c5798ae08247718c8581d61cd401892aa98af03440cb823518ae07e4771872724661cd2639c2091f2d1b2e36580cb1d5631ae71883271e9d1bc6324868c8d9707c40cb823500f631ac7558e31041607e4365872725820c048d586db039e0a2c63e8c730de132060bb91a298fb3aac7708c77806e0222639c13b1e9d31ae0f881971c62036c020820d040e082404e8f3d0a1a074c0df835d11be102261ec197046a082461e4c6386560eb41b94341832e083611a8c3c83e302b47a0820d18ee392c7e981f1025231aa0f8cfd318e631dc7258fd303d23dec06a82350096318c12e8c6b00aa059403d80eb0062061c0f887050e021aac91986ef063e01940838391068211f47f1858f06e5318e7e98c6b1ef6318c7f44c798f521342631c0eb0096059463c922503f2064463e83910746318a63ec03101d6019436485af0386041c2c784891fc531e601886c70dd61c0403281070962062263bcfd318ee31ac0958fe898ef0c9c639c96901aa3ad41058ee701d600dc04486d7188f1bbc082420d9e8202b46238e4b041a3f4a637c16500621cea106c20d18d725a47734c678b1e06fa631c3a5073a3f8c7f38fe50b1e100c195837098bf037c201809c98b70cac1b94c57832a00cc0fc933b00c5083602a80d502ca355411a807b025203ac01880630d8e1b2436686cf07be1de42d787070e7a050c083818908c613c428884d10f52201c1068266988f311c7e98c53815a25a40ab4c4f80720654625c089251607e2623c26502723f4a622c235032a30f691381f8902f19a43ae83068edb0cc419786228e2f1a5c876470f8d361b9632485290d191ad63878726815b1ad437286bd00ba02b438b90050eda3ff23bdc7f10f7e15423b6cebb1e8a0c0c788816b0eda395c0f3802f0ee21cea3b6cebb1e8a0c0c78888171f0a032c03c8d79046e))))) (q (q (q (ReplayFast.packedGroup 6 0x30ea00ac4390322310400a809f85923b3c0648f56802b065c04f80c500ae010403782c91dea3d5c84380eb01ae42148af83b320fa00548404191811e07040c88cdb1ff906460e08ffd038210e4108808f032207947c282a508d2013c09b80f3022a142c0ae8225062206fc16285bd0b1e24dc80483a3202511a67c28157054b037464441919e2240140b58243054a3aec01780630d8e1b248de86d50112081c35e8eeb026e11a414588f1039e3e140c887e688d303cc0928f45017a02c498b84688d7b018c36485af0e690a968028f110d7a1b7c775813711d60b7416f88e911e60a94162869f0d1d23c60c992f5199a073a36fc2430062018c36391bd0dbe0b740e781910326472c7c246df98de3d1235ec3011e8a31bc4788eea842307040478e5704223ff2187c6a7062d08463948ce702ad070621c808f0dbe1af40e08cdb1e3d07060e0816519b63d3a0e0c23d032e01ec02b830f0422079466d8ec91f2e00bc68080e51e9e41a467e87ef20aa081c029858f038200a464a9201102248cc1f0806507220dc2681c3ad071d3406126807b1a0649ac23392c10e0e07e4103827b06023402681c5ef20d2325620d906c84230c3c108472788321de2108c197047a1c9c0fc8cdb05b6325436687070d921b5412b8ec91e9e00bc23482110312022c27b8db321a534060c38f4e861f08f402b807b061e1b1c3bc824d00fe03742098cdf82ee030a187c0dd049a002c97a8cdf06160c3c1868db51f2e089c02590c90139337e06e823d032e01ec02b928704f6081c2f781f91f66337c7da46bd8d7a3c9c68186df0d7a023c21c8d011e4e34140f28f091d4a08f40cb87ef040e06fc2c78f2d0bde33f47984d059d4a00bc03186c7237a1dfc16e873b1e0534067938d011a07059c7814d0181ba3c9c7818d0103ca32247844d019e3e340436386cd237a1c1c985877e9a03018c01888f11dbd319e324869b0a521a4235ec6df0872023c35e80dd01ca0b24767908519fa41f40cb823d0fde081c4778c671f4133f601783a107e6019461ed29d01151af635e8c3c99f70e940328cf38da21e542224c3d8dbe10e461e81e5047a065c0478cfb05923e84767802f1eae1fbc1038211037e163c83e8cfd0e0a48cc03283a119e533f66e68257030e062486985ef0a9a421267dc2c91f423226113804b013a14340df85ef191133de0bc812499eb17b433e4cf38bde4212393c23d00f6015c3939215246646ac956806300d2484c2098035005e0e441bd85931da243747694c3d8dbe0b2482482c9187a3bd4478c13711e133ae89b8304987b03ac01892ab00c51b7e21c808f0dbe30f471580e119ba3c7a673c0e10f0530f661e80e119c530f661e8ce399b639b266fd21508364ab261ecc3d010e146c0ab4cdd82720be400c806a987b30f47648cdb82ee0934186829f05e930f60bb824d047a065c03d805700fe1ca406184131e9e0594935846725821c1c0c392c303f11e0e0218c3c8dbf10e411e808f0dbe38ac3c18ea511de3c2428f81391e3d1e0e3948f1e8dbf10e40478783188208f447782c91f421b7c28f4c6b89de1f123c1cc410f06023c16487292091315e20d8328989f04ec3fd46bd82d605947ab44399f7e31ac0478f0f1f7e315c7258c4f1d6a3d040b280c7005e015403c88ef1ef61af40728fe719b6019436386c90d9a1de436a8707011610e40c44cdb818e00bc02a839107420e6c7f18fe500a6163c1958cdb06e21b4c1f0808a8d7b023c7878c571c96313c75a86bd1e8233740b2824d018e00bc02a80791fda09ec10380890da61de421384251fd612a47f24cdd861a3f4a66dc0790ef2106c7f64cb784824802659c0c108bd321634e868e989f315c7258f0f00f235647df8d57011e03747a08165019e1af41268c851ef6012c6274c85849a01540ca8fd3061a321413d4c8d85923f72642c2070bde3fb47f382410836491263ec17b05e931ce284867c98af023c62b8f411fa631cc7bd81390a3d31ce75a80c91f7e23bc635c2411fd9315e04787291fa517c62f8867c98a709340bd83d4989f089c943809d06160c3c86446b5832a07e435a81b4989711ac3a249b58a9e10fa394c1390ff502b616c822e811f02b4047901c8db7164c1c746b98312022c36a8702811f02b40478ffc88d300bc39d420d89f219a20c6c6ef0dad023e0568f1f011e049c0c68197046e11a410581f92582032c03d8057015a31ac0b2820d24d61fbc016803b1cda415410a9069082e417c1d78070811f02b478f818d032e08dc234820b03f24b0436d87290e0e032c03d8057015a31ac0b2820d031249ac3f7808f007614fc20983e108724154736906901c60ee422f4469815a3c7c0568ec918d6063405686b9105e39b4234882d825e41aa234c16508d2079c6da882d068241a2416c0d519d241aa234cdb308d23bc235cc6b9105a010406d80ad189600f403783bb20a91ae6416804101b631ac0b280d5031a065c03d823700ae02b46398c4b03c603ac0378f97077a26d41da906920aa1ae482f482d81b604d44164c4b815a3bc2477c20f189d1fbe01780c7189502b60568c5283e3035401b81f08e6b03ac08246ab9dd604ac80945e787e6022a232c0e321dd083606a81f18416312a0c6cf0f03e23efa056c0ad064e06347e48f1b1fee398402b823d00f23d240b280cf0bce) (q (ReplayFast.packedGroup 6 0x118c259848d0f3e21fc2e887f087e30fc4445c2d7062d0fc6042805d0c4a44cc03f80831e12222c16c822d1e5a095c78788991d8a41246d4867d09da143486983f110c5222e784913311163cb444c8f1b111a12cc4474899913212cc4504f2d80fe0204283815c91173c24899867b11163c6c44c84b3096e22846c088969e3718dc13f807f01060b747fd8ec5052a1d0c3ac83050416210a445c67b2266223425984b7111e36044454f0f9e1e12cc44c82dd11193c3e45082dd111d3c2604180811dff3c847ff82c92099228e00f80b7024a3c0c05c8eff0cea0b6416b82f511453c0e03f8081026e055a451c0831dea224c451885705ba3fec0f988e09dff007c05b812500fe02040ab815d026e19cc77a88829dfb19cc33a815c9df701fc04081569deb190c3304ef185aa09d418e4d5d8966118c6ae87c49ddf368c2454eeb8c4a3422773c6430d461982771c24f0342076a770c24b22d53b7e026809c9db3174c2ed915a9daf174c0f98807245e0b32769c6710cd606a60d381a90c453b4616c8db28797107419283831a5e0f2a681c32b1a053aae2cc83809d2f0f6487384ff1a493a5603e841f0ef13a4e74985470a9e3d8a749d09b0a963d82748ce912146152c7b54e918a8e153c7b64e8981ba088404e4e838c721a1a73dd059074241ba730d015049240fa72bc19b03fd392e022806c902b20543fa4e41a182195a19bc475094e0cdc3114e318ad6161a715c3470786425a714c325083a0e743fdc7fb06f923c615d8660852f105c1cd88f107010a4614885fd052d389601783e90115388e02781149c4317141e34e1d849a09ea70cc7bf0fe1333e01e8cce9c2b020c12880c29c1f094c0ec4e0b8dde041a704c3a309120194927810681ff03fc8aa47198e321b22702c0530055380634d868c9bff15dc32786229bfb08d40ca820903f1371e2178dc69bf305cc12882f49beb0b8c8a74df18a1a026c0b04deb849a0bfa6f3c31d18a615926f0c1cd1f9937762b485829bb31f4c3e34dd78f7e207a6eac5070abd3746281867c9b9f140c24b4dcd88da1d126e5c46d092d36ee3158dba9b930ae43304dc786660e3a6e1c7cb0fbd0dde04d823086db0db400e83769b771a7c33e4db381be02726d8c04d07fe0cb41b74da788a615926d1c79f0fe1367627e846d0931366e3fb8d549a1f173c6874d978f321f242c085ff0915364e236849c9b1f0b7c1684d8b8ba6201c3ed85ca9b0f11ac24d4d818d4a499a6bfc7eb0fc217326bdc46b093135e61b285909aef14842724d758d4a19f26b8c7ad1adf1fe432b4d6b8a1e13926b3c7bb0aa1358e235850b092d135628984d49a0b34143de4d618f3e1ffc32a4d5d8f361232301c60305a535662e985cc9aab18cc32a4d5384a20bea6a8c7f70ca93536353867c9a8b044c24e4d418aea15cc0154d3d886e154269cc4b3091a040c0b04d3388da138a692c47309c9347613793009a33114c2b04ce389e2338a68ad285060d344608884989a1f01f403d8ce69a1349ec32a4d058ff21952680c42d08ba030a673c56b0b99338e23184d699b7094492a4c9580fa10843bc4c8d803206f2644c50d223e0b5c9764c4f8cf61022622c4ff09d1310665090e7065a43c261dc04f038523ce36a876a86ff0dfc478c68100cd032e31681c2811b032c1f7803b011923a62838160905b00d41cb837f0ff71a04032477d8efa40d41d190288efb0e5c1ce902e8ee33b642cc8ed28e5314bc36fc47309c5158e324868e8abb158c339855c8d7b038402390e88d630c0c0b3873a8d5711cc27d852109c50c4609e81248323033401d83f30119023e1048c44802b023c00a81910622395c3b88f4486233d147fe8ce70d55089603c8057048605ac8c84191811e064411280cf1e9e3c0c1648cdb1ead08960c88015024e023c1128e2b1e0603243fd8ea4844b064400a808f06221ac41128e6d0322031436f8014844b339c71880c91c4a05546738c6d105e0892358c6bd024e1fec0ab431183220054093808f0d62035c18887fb1d211ac60c88015024e023c71887fb0621064600a81910d621df478146e78066019a358c08f002a064435886e712d220b47a746b185921ac47ab46e78e52336c16486e68e533bc40948f4e8dcf3bd40948f568323023c0c88e2b0d7b338c6204191811e005435e81908dbf049c8eb46bd847a1af4093851f1e123c7c39486de8d7b049c28f823d0d7a1b9c47446bd824e147c07087fb0592337435e48ef8c961a32474cec911de3e5a39ac5290ab51b7e4778ea48d7b3b3c4778fa08323005478781911c963d040948fd31dce25a464645bd866e0cd431142a58a0a10220c8c08f01c23c3c7e982c919ba3f7200ac191002a0a9472b80cf1e890a9600a8191011e3d140648ebb0e523ff2112c1530be100560c88015011e034c06785ef1ed107063b6836e813f10ac1c7401583220054715809f1e06035c7988041018a43ba04fcea501923c0a00ac191011e0054112809f0382339c1524469822a10e6285815c842311ac24b409f844a08440248c4f018a43bc04f4225844a055a188c3110192035c76b43119d5603347b442a59d9203247a7422599c601fc12680c500821ca40378cdf0896027e7a780d720d100560c88015013d070671280c91c61005600a8191011e0704108ce3101ae17bc74841c1989e) (ReplayFast.packedGroup 6 0x3bc2670c5cf1c61335e170913c8fe7036c8e347e5818e1fca3f1c0dd0fc9002e00587e299ab01e4332807d19ca443c670807b19ae4a9c66a8ced0c2e184493452638d3a498a080c175020148762d2921ca4f31a8477a4fdd8bb23f7293bc699207549ce15c8ee6a2531a5c894526f8b32000a35dc1e90d7549a62cc85ab10ed499e2368dcea4c70bac86d525f8362175c6ee52578496077a6f7c7c90e391fee0128019038500366f78001001a1fea642c649190949560cc81dca49f00341be524d81a2000a35dc12900621ac2001c0030d75492e32484730a6212ba921c5311a4912363cc848c8e330d2c71844dd805e1c62080c10109b948fe1d2854f088925664ac8061139548ee27d923988da13920a0c0cd0836050291bc5790055451e3199146a3db1a9c2f94b5d83422d7238cc0c70e32018a86bc173053e03ec66d915508e6435c32484ae9ef33de40f391ec91df0bec47782f4a46310c426f853ca45703ec17c52278a0e0b646ba519381e60a6c8c9522382ee0bf2910c2d7243f1a7418b521d8c26182c30b861d034a092c0ed47138e1a1c4a90dc047077601b290cc5d50b0140f631a8569207a195a909c569232f465c32b50ed8b3243b2908c50d02c1483e27884630915482e3fb91ff89e2118c8ff5147a28e1a12409c1931025482635f865a9c3338642aa42a185420a643115205837a1642901c50d081d47fe3cc848aa3f71a6433e51f982d206228fbc3fb21aa47d66ce836ea3e70b7c8e551f18cee05828f7c405193947b60f28f8ca3d701ec0cb86aea3d300dc064808aa3cf142c6bd51e58dde1bf20c6c037019206328f1c7fd0cb547863ae8304a3bf0b648bf51dd8dd21e5422151db8326073a8ecc1f32159414e8ec8e6b0746414a8ecc39d072a39a28ebc39b20dd47461d29060a39f1a942b251cb902a49c28e1c3951cbd204e0f18812a37f11ac6e751afa6521c8a8d6c4f11ec13d467a8839b1e9946760f28f98a333142410851978d6e1fd28c8c56b0b9e160a408c0791021463e2b48580a31b46340f281e91fde17bc7e5518d9efa3edc0f385ef1f25461601791c0a3030e5c82b517f8c5a19f28bdc6330d0945e604d8410a2ef196c3fa90b322e70b7c8a45165864a0f128adc4ff188a053c206437f8d4e44720c6c08b031a041a009d14f1cd5000e009800306fd454e170904ea2a30f841ba4f698bae3da28a7c39b0742414a7e3c6c723620df2479c8f3011520b6190882c9ef33de40f48fc6a26f078c0f28e64a24b4bc4133511b85c244f4886c30522131d744104df185b237c2883c5010cf944160f381e51f11032e33c80caa2031b343b7839b06fa00140324813846e204a35dc6bb03a143de2808160a1e30c841ca837ca1df064c876c24503a143ae02080db00d943a687f838ea1c31a6434650dd865a0f5a86dc64b0d1d137626e9154a1af14c48aa4781878e17943dc8780a13711d419d8622a12f137c871472989fe0f3c394425f80b2166403e85c5032e097c0e890890e35097e12f81f90e5a42263a985e484bf097c7c7cf8f0bc9421e0c190819a2a196a83ec0f522a9228e34d88a2a0db1fac3f085c6a09304fc167503d8fee1f242c0503b8c8e1a3281cc5d907e940de23590358ca2188a806c5d5201940c63549104a057010c0385029869240962b58580a023141c2b0500d868e1602804c5c70fba1a12802c3491b2d120e2ff84830b0d3ff63c487ce9fef1fac3c383f89fdb19442574feb89de144c2684fe985b2026c1164fe78bae06c412e821c908b3eec7e985c51fb5210e421884511053f963238c089fc713d4314827f05c63b5a7dac7cb0e953db61098eb6908b21147734f69836216227b1c0850102357628084e690d338642a948439ed221a44214d4d8a0a3db2434cf2d109621a2644c79f0915212e28582d7109522fe286840c90d302ec05c80b700fe020416b815d02ae32242768501020621a2428c5d9117d213616b843980fe020421c48459ec6220c6ae8f1b1089212e3178d4c908b211431b82d71e5a3ed4428884b09ea12cc32a87f70f3201fc040815d02ae14040818f6110993f762e888549f9301fc00b80830042070c1174fbf80fe020c1164f1b85aa3c6a7dac07f0102142c0af811105813cb616b8f2c9f6718dc32b4f978a0635ea7c7c7b924d535767b18d5d11053e1631282e321693dee41a81b110e93db6042807f08a610327b5c56b0b053da605c80b7010a198c17f805c917f174c45f4d5d85ae02ec05c80b700fe02041608f2d02ae05746448103022213b428088698c4a21c4431886910de17646ae4f6385720b5c2344f6188c612322e5c1f30b953d3e042808109fa3d3a7afc4f70f893d5e1e185cc88d301fc00f8017010211a40ab4f4f88da13a27a4c07f010608ba7a2c02f00c53d0634f8ef49e7b0b5403f80170106008488380cb819608ba79ac7e10e993cce3f587cd0b013cc61178f2f802e00840e14f1b80fe020c95044eb810a0204239853109d53c3e42185d310fd3c0e31b8f029e13449440d4f03852a195477ec6c31001228e294855e9143144c2694899810a0204447c47309d122360178065253a1fca1f8c01f016e049403f80811e06228c4468efd07e12236451801f016e049489980bb017201fc04082f505ae3224796815702ba040c27685010c4a21a4431887110de))) (q (ReplayFast.packedGroup 6 0x144c4fc4ba7974e24e29efc4b3096e12ec49953dd8c6e18d458653dba21e12ba951c50d01324a8a5d3c4b509722e9a9eccbf7097a2e5a9ebcb1d09622bd25accb59169d4f5631a8acea7a709741825231a4622a2c55f84b1155148c69e99231097a29fa9e9ca83096e2a825acc4bd165d254658484b715d9251e2788b589273254449c84b1128d4cbe55e8ac1157e4cbc8a353d189ea4af29e7c45508194f3631986370c6a2ca2902c029003a15cc90253cb897a242a9e4cad30a262aca9e3c4c315054f1665093c388624b4a9e0c5d915314efe27b84ef15214ef62358d449ebb4ef4846854f1eb94ef62a485471eb142467ad908b0a9642429ddc01b01394c06980840ea77313cc50a53b7900e1ea485c53b58c5a47ea9d9c36527630cb41ec4be597ca17442e98a1c97cb293c2ec8be4a07310f481c493b898212f4899893a9c3312fc70c53af898212f4899893697c72f8c2e885d314352f8e52685d917c54eb60888160a75728c42ec8bcca21b44343435359a4e24a843fa90b309924d629d4d0f903794e9e09f84d6948f40f452353a5865a0f729d1c6351dd54e862ea87f0a73f040c6bd539d8bae40f2605cc0b09e613bc5eb4c0b981613dc5e7539b962a2d7c1708c18a733193c2bc8622a72f2a4c2798aaca72b018409953938c4a49ea9c8c6a720214e3e21e8550a71b4e345a084f316b14e3627784f7167d4e2e2e98a2ca713430432a538789fa11b424b8d9d065a4e160288370a70718cc31a8be093fb173c4fe5381984213dc5ef537f89fa11b49bec053009e12729bdc2e121a52fae12e90d297872fac2798bc28fbb176c99287dd1d054de65f784f317912f062e885cf17814ad695a81fea6ef32841ee8429254a0cea9baca1f09de288235fc6bf0cad4dce31a927ca6e344646aa536f867e4db62e78e4120494dae2eb87c0a65b0d249965369869240a4644cc890f9d4d9e22a914d8a1a45329b2d0fb20494d8e27884f915214ad62ba92b4a6c317541a58eeea6bf13c427c8bd0a6bb1f2c3ac535b80a60dca3efc7df26494d662ed86390d094d5e2318eeea6ab0d2c6cb53538362430a996d32d0f3a122a9a8c1ad21854d3e2288ceca69b13c427a8aac979713c427c84f517954d2e27884f518194d262598b1893fb174c4fe4d198a0a34629a3c01b24fd4d1627c83f6a68313e43f5533f8ad218d4861533d8b9e174c4ed533b89662aea99cc1b112f138660c18e18a66f1d7494a53339b8e12ba777c6291ddd4cc656a85db15994c5698a8a7aa39347244f1532f9582176c55d532986764ca2996c7cd20494cae31a8656a6534c7c1ec52898c4a49f238cc0e104f50fde1a585d10c521fc43e292890f121f2c1fb820f0e314c9e3f587e126494c862e79320867700a400e833aa63f030405a931ea64b15b42ed85c6a647174c2e889d297b71f143e592189483039413d4a199482175c2ea8a18948329042ec8bdaa643174c2e88a16a63f09ec4b5531da58216aa19dc33b065a481298dc5910b760dba98cc25704514c5e2e885cf16854c562ed8a7497a717442e78bd29b37365c6cd531388520f626d1c5d5207935fe2e88d7e8923368c24852dba5b62b4a988c333085e0f62987c981130e260c2ed8e82a61b173c3e0530b962e196460c519788c6465a984c56b0b9e4c1e87d8582a0db15ac2e7906ca60b14241fd8429092e11bc23690e69a8b198c6a25303810a42bc24b8499065a04340154935897a130449a5301a1ce111c2084d059a0a154a6a2c6490c450d9e28483671a894bfe3128627158d4ac616e92b0a5fb009401382050182439a96ec0bd017e4b7297cc027003a0452975c62d01360b6428692eb0cfa4a2e2f6928a86bb0d746764ce78b9e339a184c3090ca934e62598d390cb54bde1628d1ea5df18ec1708686a5db17e432a52eb8c5a026c16c850d258d34e628687f70f3234e2974cd1d0be54b9e34e868ca5cb193425752e38c9a16aa8cbc56d0c6a465a970c4b71741449e8938ce2a5bf1e7c3e752dd840a00a487352aba556206a96dc2e114c54b6630a84ae9adf1fdc32b47df8c6635bc3ef52d78fee196a84dd09b21cd35fe2b68d7e9fd7118c7f54d7194de29b45388a7914f6118c7f586331ae14b5623b8622a5a7190487052cf85b6472a966cd970fed4b2e28991caa593014c0e152c7993a104273dce7b1ce14b1600e81c2a5871a942b052c18c0e19f295fc38924954af62598490a56f09cc1184815902a195295ac19b0b21204e2cc80d910250d7e1af8410a563345432c52ab8ff249c2954c6250c522aa2952c27523d94a8e1b48410a5431f0494fc7f724e14a6625884b3175d4a3631990c2a517163c1185269a4ba1a1a686d2690a8e153c68652898b9e15ac6bf52838c66342293dd27b0cb54a06319863714cd49a6685854b1c3548fe15e8dbca46312c42598a8aa3d712cc25a891a8f0310843c0425f846a097a843c4c1210d37d631d8df4a38f05e41884ce981a633a28bcc0d3247d440606991009393033c4e4429781a60a5a0f8c23503e1075606981d48e33173c38c50b580ae47aa814c5cf205140de31790369d57109475545e7819a179a26ac4ef09a933f60668cfc98df04a4637480b81ae202a404c42110110f2620e83c8900b09044024803805e200a778c625216938c60ba923099db14348bc4ce58d4e) (q (ReplayFast.packedGroup 6 0xa5a74ed0a91f72410485190a11fe23a748528421000716640f18002962f026c0f78b1716c3523c2878b609fef1744314843d1fed529e3fb87ff0e921efc2a894a7087a42b458254a7a15a2bda5b0d3d916c22b02985c4f509ee2f225f3c65b15a92d8656a865b0ffe1efc54e84f70aa210f45464b17a7b22d8408f8b16800703440014b17977a4f6458b87f728ce4c2c61a8bbb180a2f9c6158b018ba22c02a52c683208e412c80d8fcd1cce3d2c06b823b0b32078c00154a38d06204c03c8f1c90271a0c7ca90472096406c4098fcca94307a40f18e46a93f42b4533549d85be421a981c50b2605526e0a2815aa933194423b82870c45266628590af0056043424c4991932226625afcbbd16be2da2a4bc79f0ffe2b048588a8ca9272a745608a8d25562aaa9ecd49729264f6208dc2c502360af2a44cabf156a144ca444c138d163a0c6098513184550ce54e8aab068a2a32905c65b156e482c5554bd197a2196c5dd8c19180a2f9ca008c2a97a31fdc3ff87990f7e2f449078b9717924e3c5fb4bd1981a2f44a198550a7af0b7c8265269813622fa56dcb2715b52d6616f926905a12c3e9eb8b0e96732d6459c8b5509622da25accb59096e12cc5995497977630142588c2aa92712dc2598ba8964f454c59388190e92524c8568b0e964f4bbca458639164d524e3a48799241e42b458a548b85be1a1a8a9c2df22c52c5e3a48799162e483c8568b10962f42b458b4b5f96be522a56dd49316be2b6656c8d550fee1e649078f8515b52d865bd8b7516ae2d84905914aa0e3413480f83031ea5413e16f82cc9cb73f148828e5aa0430a243b64225a2a608924c8d0ad13213c8e0288114844b39cc8278fd91e4640847ce80d1220a064c11242979f3a39cc7ec906520e200cc882829695b33e1456c4b5f96be144c5b45493977a524aa4acb1516062c3c57a94011639524e8bd948b16d103de07b80f90c4552468aa8156a91f1404271548d88ea0cf288ac27f039a4452a45cb4916be2d54a008b38a9135224a45917b15162aa454d94011569522e5468ab7153a50045555489957e451c560548785be3a0a800d04f1e460b2480052ab887a4aaaa42ca7114d229bc5358a6d0a265002a41c63516e952064e181cd184535d62838d74a8ff11ec27253d58cae49c49ea547d85c6294a78ccff520360b2478c52ab868a12c484c517ba55645ea970d2e117dd51ee048822ca6f30b64048827304594d7e9af9378a8f318cc313936d090a4a82496cb39097224b21e6d0f318820f3487a5477a2662412a3aca890986506a4a2ca8d098644cc48e48f9928a12dc25d88f8928b281c26188fa926f251425b84bb126d25165c984c3128951ce5a684b7166137361a49364889f3734227547199ee12baa37c56b2019519655994651531113e283835b089e1d14237840921ea1572a36ca9d09e62adaa34c1ef28d1000e1cd8002a8d70e6c0065469878217322e3c56b0b8d519e9e6865495f713c427c8afaa3c309748f0546589e63422a31c24d05f940f619f903ca8bf0d2ca2f47358a5249da372c6a10dc91a6e34d8734866f0cdc19e5429a672275210ed4290439442688486869b931a846e44bed97da13c42798bc697db2fb427c8bcea8c3143c961545f86922e1aa2ec3471ed1516e1a5834916fd51662858498a8af189495054558ada1722a29c6a7063151462e992a0a25b0d5489653b78d4e448c18e523789e64eda2bbc577246d513e31b9352a88f189ca23544d8f2a1c2aa25c919289344cc55353538ad6173c9a948158c6620528f1d1e30b05511e2eb9282a183173c86054458e5e1d5aa21c5d70b9e2932a20c4c10cb550fe96f920ea87b1d7c36951e38f9a478aa1dc5390d1950e634c90da9ed73dac32d4a258bae173c51250c18caa3dae8608f6a98f331e43e3534ba6962fdaa1bc099242150d627a84ef17dd4cb6030932d1ed11ef63e587bc87ef0f0c1fb5433887a2e82a18c4f526e950be2ed89fea85b15ac2e4542b856e1982a14c7330fa1509e27a84ef153d50960d888e6a84712c41a4920e8def1bdc3e15421839a1672a0fc13702b5507600d80250229506e899891887eb0f0c1fa5419869229f2996c7cf0eee0ea2990c4b1265928669908a18a613189c984540380360094a01541782b60574a0ac0490229504e25f8b94a82302fc22f540f89722a0aa06c2db2251502e3129282a66f060c99b8668a81310c46505359a6b21f7aa03c3c1067e1022a02c5af0ed521a60c188688f0f12c43c35403822a056aa00c345087a12c49ffd135241d1eb63d6879b241d4ff6026815e9c3310f470c53fb8a1e4b4a9fcc5011b754fde1a28eeea7eb098412c8466a7e7097488d53f18a1a36ea9f7c4f709ea2a3a9f6c7c110321a129f5c7c110321a2a9f4c43107b14f9e09f815a9acf4eac9414bcb97aa4a825decbcb17791e1e2318345087a1e1c90783c30f324f246b34b0188c60f0c2588787868a10f424583f50f0e1e724f6c50f24ed27a64f485d90ba227b24f4cb010ba627a29e0cd61241d446688c8654978b2f142ec85d114492f165e285d314214c8e99193c113bd42e623190b8a7cb006c014836e977b4f9427b84ef17794f965df84f317d147fe8ff93aaa7c717ec77753aba75617442e98a129143118c4504bd597aa17442e98a1497ab2f542ec8a3aa7c3) (ReplayFast.packedGroup 6 0x2d862e98eee865f000c2c78207034618b42f986730cea01341b7805d065e19443b6432f840e3b7c026836f005202cc0ff832f0162444c14d90a327b2047c7918b60a147407c7cd82091ffd42860f98ad0a0f345ec8f98296a0cb07cc61a481f8c4a196c3fb86bfa65e4c2c3e0400d85be1afa001d15d0006013400680dd013a0ffc13d824b07ca092412680c1017a0d5c1b2850d034618b42c5858f0bda19f40a781530aca207a527cc5f035600ac32892d4903f0ffc28686ad09ce01348ae807f20ca00ac0d58285057a293c09e881ea0cb048415e8a4f0232207e792881e949f29445278a29146a292c4f8827f201318948cb4a07941212cc503400d800600346d883ff1dbe02d49d95003809a01fc51c4a499492451a782d1f315b537869e68d0898bf0a146f0400d8006068c2f986750d4a003251cc121228640da35ad1c913bd068e0268c5e801b000c006858f0b1645742be81a3080635e435a811f05ee0af47828b3927b2293493891f30fea178439f854712ca28e488a89ea9e0b0bdc40f89e298470b7c77846b5858a3c947ff8e71203e3e6c8359077048200cc0f485c50d69207e83b904d05be207a526ca0d147a12c45134a49a3e6207a112d01b1cce411c06c805528d5068e001800d0b1e162c026807f1dbe36cc05980b1016a17cc681866b0ce629241ac8225133214f4012915502b6124c78281df034640da524cedf016602c417d80b5009a36cc8ae836f222600a419781db1492523c8aa941724622dcc0b54a49a2ba143c35683e718463c921f3d00307ce207c8f98a4d0bb6292240fd42f14010f9e8a38a4d1436292440f8a3d17c615b431c83e72011400e51f8a5114962f9498593a29f3f045c15e4f05a5b206aa006c58f0b16000c0268201016602742018d790be619d435282010182340c2c7862d040202cc1288233018202f41018b5d009a0274201850d004a45747cf8ff722aa505c093941f127205ac9ec85e1001a151c7828e5b12c93fde239948e9f3f017429e8473095606a2792c8f903a93b4e51e85131465396ea508e5a8007163c0014de1850e00aa67ac42d08bd2fd62168bf4926333d449884c1171933d625d84b31265097e7908fff20d6407c8318fd720ea41dc0b6825e99d33c9480182c920a1308e0a58bbb827a2dce08f82bc903f1a14345863905be2dca1f3c81f0f7e42cc27b8551087a0f9c5ca8629100d2d2e5a5948316f5069e54e930b11de2aaca4b81a712b317ec24548ef986a2eec7fb8c04834f19543ff8a8d0f7e4e3a001c09b000636c4196850b27660f74218846d09ca052c24c400385b245743168003034e35d4256c2c501550896285846d09d2052c6ce41a7834e089400182d922ba142c31682c5086b02ac67a41fb830613dc7dc41a785b208a411283590006013403f862d0b16069c0fd8998834f0b6428580910136069c2f58c9d08be017405f842d11dd069e16c82290be625643358205034e3b8c285809122ba01fc81b846b05ee0b0c7698d7b0296308c256816b086a24e406185e102c61064a518fdb1f3e39d48118f5503c604bc6744c238a1e129c0b58ff114e247cc16f8b1d184637844e14ff19fe20b7c832906f85c62b92832d17b275e12f42ed8b369fe3412c2a78f4a92b3081433581a71dc6026c8ae903708d60bdc1618ed30c6212ac7f884ad058624e4560893b0a922eec4ac8e2c9fe341c45a54fb9887a155249ccfd920ca3ee483c42258006013404d82d922ba18b41b7802912722c5c1148225040a35d4128805c962f17b41f2867c844b24e4026809b06de00a404882d904522c5c102866b0bd602f40608251009a026c1b7832f0656444c19f82d9044a2d840a586ad17eb3fb40924b6182b64554162948f0a1e48c48388e9c844b026c16c8b61029613a45de822496c3056c5b091549273013404d836f0052024416c915d0ce619b427685010a0e054458b825704de17bc0ed893897a30b144c38ba79fae3e6c0f28e7092730cbc195833f044a24e42878fed095e0bdc161863102d6178459c81d50a8e1afc170895092730cac85086510eda0a6c154816b167247cc0eacba71272504c5fa416ba0de41ac7eb904d20c639c483b8f21048a16640b581d4844b4f645e8850f1fda0b0c837906b1ea6152c1124b17845217cc6598204800744cc16c8003045209bc12b915d0c5a17bc2f683e51aea19f40aa850109da013404d836f065602448ae807f1fe2143c21a8b1701853fc619f8ff1023e42868208b3915b62d7a820d1f3223652527f8d3d917a12d965b385db16c9000e026809b00060304102802922660dba74ec29722f629e25a5cb7b16962dac5bc862509ee17446844c0d85be1a2492e82d0800744cc0014b278ba22d0258bc11b027908966148bd907863032001cee3044207bc026809b01220b6419f915d0c5a0dbc889802906560cbc10280bd0466094402e8d7508be2c5c001948f095608943b64adba28e472c171881395c6176c5704297a62a29da112c11f0511000e8aa853d044a2ce414b811f057a000c56d429796723a72112c127044a0a5c08f82bd001a3c743418f24801b178420c807902da204c7ed90671cea408c02b839901a200322f0d0730d06412a14bc11f164e0af4001c683084e3e54823904b20363f340018e66844b047c15e829720f217841124fb98b32)))) (q (q (ReplayFast.packedGroup 6 0x40b400185ad044a204c2c890330c26187489f85eb1ea144fe2f98675227d454e0bd853d01820bea89fc6130c3a44fc1c784af228705e429e513f816a02fc04e8019009245540ad51058c26187425750338c261874339850d1ea240b606e910504f5145e20c86831e9641147e690471cce035c28b4f518be6037c67a809f095d3c762048dc721ea12ba615d0a917ca4e4c56a4c1385be0c1a5f3cae31de2304c410875d17a327849e9898495c74f645f388010eba0c144f2c98704ba278a409c225000648122e5c50124e23c143fb850f0e92523c27283c1027e172c92888128b9749c43fb81f71f0a27a457185cb13c92de61e8840894072de45018b7b16ea174c9d1452fa8a224da181c54b0a5e0c0c83f8e7d072e420a297ce63205a0e5c81943359ea238b2112c0030b5a4574316820705b2026c11283350d4a35d430b86650b220f741118227105e017439185f30e4a234c17b9167046a027c2e2828b0e2a1edc0cb8805242e07e219ac3350aea089404b809b00fe2f4459c852f18564f642ba86130c3a16b488282050b1a18cc16c822904ae00325e8c3350aea089404b809b00fe2f44615cc0500552f4619a858d0136089419a85750c26187404b82d90b5a44fc114826f243a01fc5e88c2b1e3a2d7a615cbbd290a47cc015812124460af4615915297a3457403f802b02322f4289fc205220b02f4060853d071e12ba602c50118090cd6918833491df143c8f9452f80fe075408c802a866b000c2c88223044e06e411280970122026c2d6807f0c5a0cd429788eea1ff413483a868320ed301623d8147180a41be9f484e89ff747cc851452f8a0219942398623180a19442978c1891df025c04d8bbd11de3feca42500388ee00aa7fdc07f1e3b00ac774c1211e3930d617b82bd20e123be5de808711dd0cd600185910372089404b8334980b1404a4784e507b2051c87f44a7828e00aa19ac07f01fa00aa112c2d9000618b42b982251aea186435285070aca157c8ca84a9067908969188ee90ae6000c2c882270122026c316822506660cd40c785f30cd6188c60284a7291d30165de8c35180a52143288f1d85ee0af49eb4c35977a196c3fa90b3292652148f986310ca20bdc15e948b18571a0c82642258c5a000c2d685730b22088c1138ee92006024403f82250cca11e4311833d07a6194460cc2f724aa09540618533182f05142724225a006026c16c915d182e11d45de8027067a328406080bf082610a44b582fb22aa505c33581270c46089460294850ca20af416f8f1d05963fea602cbbd105b2a3460c8a9d180a30ac5808c34844b17f45de865b0fea42cc8379485044a47ca28bc5991059089632882bd2916178478c8e5b04761a0c1128517155941be328827f14cd305e04382d90136305c801c091013619cc801948d031e17ca774c5730006164411380270052026c16c85ad0c5a18841448ee91b8e400c8378fed09be047ca0b50a3852e451a0d3d1f3158250cc0d3506f9b8e32842188feca00719cc2808fb992d63282774c2d90c3635d413e86210122026c043833d031e17cc3398ee90952523a774d231182f2ef44779485182e3ba409f815b02063d0c5de927123e61fdc72d879915423d845564ee99dd23d0e9988ad09dd349c48f987f70d06499272dd3c90a2638662ed8ab0982b3bcc7908e71203e3f5c7a990711829305e611948891df2b0454e9433241623ba574cae915da12cc57a499d933a270c21e89a6800716b40014b778c9e317c3114a4f85be41ba3c0d0b10ffe1efc7dc8a9c865f42cca45416b8b8a1e02001c003040e068c026915d0c5a162c2c7832f01ba17b404e827b0a1a0ffc1b2835701820924125824d07ca19f40a78565071e081c0d1804d22ba01fc918816b057a0b1414d811707b517de9ec90a9149e17dc2fd8b77180a118c60c4b778cb634243fb85d30f32300c9078c1696570b740f98b2a8d773dfc7fa8e511e861aec774432f8006081c0d1832f15cb1a944c8c5070ac92626555920f156d0cbe2c7858b0006081c8ae832f1b620cb41ff8edf016602d485292b320060af40ef8e39130e26244c381ef1322261256cc4f71c31264693887f70e9225cc856897092730b7c9e9913f05a10cbe2c78003040e457419782f7057a24e41b28edf0166077c71c89871322262656c82e305be26224c8c00312720d941038edf0166080249cc32f057a0bdc2c78003067e24e44c88ad91397272c16f914315ca2da47f18b76939748c4782850f0d063fdc4e54ad99ff63e54104901a93230af42c793d9214524e619782bd0b1e000c10381a3009a0cfc8ae8ee31c72080c014836f0a1a261410382030052009415e915d1dc638e40f78991246224e44478ff70296471a49cc2f71396080405e80c1071e14f449c8683084e52947ca49cba2a62b624c8d3d91322272c3a587f928cd38e672d8e39220a3dd2197c32f00fe0134001820706ca3b7c2c58359214a017451c4b5d88da523a197c003065e163c918820716ba0a8c851514385be2d525b0c2df16c9293e8548a4f186a2d846024a4f8c4a196c52787f6a15350d49a54a4f8f32122c3e085d318050cbe197807f009a000c2c5858f040e429404e835703464d0c31682072316293a852c0b301620bea197c04d065e0d5c8524ed985be3b62852c07f0ca2047c1628c5f0561) (q (ReplayFast.packedGroup 6 0x68c35d8ede823713b495486a7060245742c885730aea2f9c08d831d243a04f42978ef31e423f5c7388f5317763e6a5f3c6a704ea08a4496c3190e6f0944102411b87ba13b48ae807f0406046c18686a70be6037c22f80c1017e469208dd2a90d4e0c0418c85ef243a24b408d852fa7b23c9429781d482371cdc5f38bed2552301c5f2927b0235301e95488a1157e428415748a195d249c43fb87ab0c6634245e293ab05922282519cbe51bc10abe50d8a33144e3b4c1574ae997aa4a0a496c2b3060224b49188ae917cd2fb67958e7f1fc23d6c5dd8ef897cf3c5472c8fc31e8e3bb45ddc1e518dd2ba6954932324f62b6e85089e0925b1cdc9ec811d2246104c4968f811c763e8c7bb8f071e763e847d3805522f2033c11e8165192a1e2a496c92d05c62c3a496c2e307cd1cde7c38f0b05923e92074c6a705ae4574316867d0c2e02ac38885911b620174186872501d225a40ad418ba31646ba074cdb100ba46844a891130136080c8d7401580061a9c16b915d0c5a012c95780150a0e35d42c786fb01561c8c2d680e902961b840b2818b1c4600940de82750e4a0a8691e831883171bec29f804b0d4e0c0409382b3031649542b287030e2a069c8ca9215047a065c4698207105e09a62e281f8802b163c00186a705ae4574316801502aa052c33e80ab04d203cc711426985ae507a00ac0030d4e0b5c8ae862d002a03a4336850d125a024413a8ce50632163413482a1058109a61348ce5056645d237cc79928662622134c0c108be4a92074d2af00961a9c16b83010c5a19f4332872b01561c8c37c803d15b606f4103809b04ea4ddc392805d105e08d48dc83230e2a056c91491a104d203a485a873695b70b5c0ad8951805200943329155234202fc49bd2b300b9005600186a705ae43344968ce50d4e24b413a8319002a0a7c160433986720f5a496c04b013a36cc35dc0dd23d9005602586a700fe0acc00a809d037211d48014015816602c406e82ff0631000e0018d630029136e2858dca87cf254425e8ae885f72d7c5de939b05c22c742899494855f500450642259ce2407c0f38fd6802b005400182250d4a141c157856508a64aa42d682fb0a1e0f9c26d8be515aa19a69af92e10f821fdc32b85fb270618d48638c3289b7000c11280150d4a141c157915d0aca069c17d83e70092114c95484db17c62fb45dd8669125a2d5226dc225002a0abc8ae82fb0a1e472c16d86a50a0e16b403f8565089a11742f781a70036012402582030a56030c12a81dd0546047c35d88f903e624da1f3c6a50a0e18b433285231aea053c2b28453034e007402583d90b22187427442fb8d4a3752157d2a9002a141c11280030b5a18b415785910c2e15cc6ba814f05f60f9c26d8adb17a32f8c5f68a790cd319a43ae8ae385be2f4256dc6a51ff628c6287855e902728c42ed8a2e89b7114c62790f525850f9e26d92c321ea10241f344db88a60f9e56a8be526be4aa493d42fb8c3a141c6bb42af802a1a942838225009615940d3c4531b65005691880150a0219944098225000616b431681a7009606f495782fb01260f9c1e782af0bda09ec33e824d029e11cc87c8651057a3bfa157c04b037a4abc26d8473055d279693887f5100242cc3ae8a0292730b1487f42af83321404332807f21f213940a280c304aa0abc60c44db8cca136c28bc4ab21f10f9e23983e685f7012c0de809d016a0f6423985010cca43e425584e2834f000c2d68225002a1404409807f0b2218742ba81a705f60264015814709ca3ba4287812115b629e21f3c5010cca13a4204814f19390bee0d386130c3a0bec999948e85f7140428793e909d20f9c09f82fb1d391326219838e85f747cc85089391309069e10186130c3a01fc0d38093013200ac0a382fb04f609347cf8efe85f729ec0908c34834f069c6e383d9086212ba0d3c50109c6143c56a8b4b010e069a12fd0190d06405a08dd06514a1005667480930a1a3c740258813044a000c2d6862d037a279400a8b391ae20f04204844702360b6c53c82971de1046e2f78199255e457403f805d193a09540a781530186046c60a401593ca012c0de8199004a4abc049915d05f617bc04f83fd088e145c918804b037a066401292af02ee455416d84c9002a0bdc8a9829f20ea107c12f4015802a4cc45f345c39cb62afa264c62524e2472c77888010eba0c1c26480150bb6170c94185451575170e2e991c8899349c4400875d060e3bc48e586250b864a0c2648545180d170e93888010eba1fd48598ef10b86277c501d3d3261d145e2f7804b037a0664957807f04aa030c08d923120e10bee28684091b8e439c87a80c1017e09ec17d91550be619d428b941693cb012c0de8199004a4abc049807f27b242a45018ae305b627942f7844704aa030c08d907093cb42a49ec8a0315c6143420490e7018202fc13d91550be619d4a0b811f05b60af44f24f1985ba2cb24f2c9e51e3133a678e804b1026089400185ad22ba36cc04e80b3016202d406e90a5256a0e3c29e85f30ce619d48b581bd004a4554a018c2b0a2f049c08f82bd200233a428b85e098574f64615502d977a52127a8d3e113f53c760018591102608942d690331ea2000c2c888130b5a3c7404f8447228644127cfcf9f05893c76309861d1e393d4600185ad044a204c2c886130c3a) (ReplayFast.packedGroup 6 0x16b44f092a9155229e455f84f5159a3b64568493989ea2aa2477c2df27a522667fa8f6d1efd1e1e822905b0d064172188cec519fa399a0a0d30b17ee13e45ec411b810a1e1a01cc0e90652000c316865b0fee1e6408d803902821994477840f081a0d5c1b4858b22be32747fb8899111e14cc2fb8147029a0af418848ef8b5a196c3fb803903ee0f04674481f89ea26c22fbc6651cfd0cd66ac8ff91d86083c7c941418652000c0a0840f067e17dc51a41418652000c19d8989260100e640f88ef12723fdc49c881f023603a42d683350652000c6e383cf0072104422a81409ab3356410482131d793566758820b1f0d050632d87f70e9205047b184731a4a3fb409f814505ee4954061825503de363a0a0d1050b2100e608d89390b5a371c19d8f630cca207c0748335000618b41b483fb0b16163c01c8e7f05ee0af416f8c8c807319941f08e7f14920bdc15e8d590bc20b7c524865b10021d741839163060a3b148238169047600e402c81409ab30bdc15e82df1f2924e640f811b01d216b419480031ab2103c19f8d71127227926b8c65b0fea42cc3fb8799149235c45178813290d35c690785131441272e16f82ce92730b6c4e5811f1271356608d83350652000c19d90e7017e25ac33a815d1a13455407a92108d6b0b7c35a9162903f046c07485ad0652000c40f8d091fee143c8514d0981d216b4851850f0b5a371c00180e90652046c40f865b0fee11cc692813f1fda356240fc65b0fee1e646b883c1081e0cfc536920f14dd062e392805d03161c4208dc0e90b5a046c6848e3b17ca30d440f4e3b9a1203a408d8ed301d216b4684811b186a3a72684c0e90236196c3fb81f70b5a0f0419d8ce927d234246b3c2df22c6279435a4a359452483c51a4989867e26226acc74924a2294a13dc0af017209ea35fc62d0bde17b433e8665256632841ab8410866b16b435f832900060cd471d4ce9959e2b4c4f1856d03e63562595c2b1023e0b1219ac0e902920cec95990e7010a0cd435f824904ae0ca4001862d0bde196c20892a30fee20042c5858f0e921d741828ce9165639fc92b4b2ba1ce02145958e3102ae03cc01581ab050a30ce16e8a669657396c01581ab050a0b74a4f8b2b13e10cd66198665066a1afa619cc330d7f359c07481491aee16b4312811b0cb61fdc7698be51fee143c35f4ed3a3e630d62878ff6866b30cc0748329000618b42d685ef081a1044951833b0b161af453d8dc7010a30d419a8e7f98be2d9272dc14728fd0926124820096cb11cc81a43359e0a0af492b85e1066a152c5b28f8515b90cd619a8f4d1eaa3cfc2cc8b36986703a40a48329000630cc71dc5ef0819387633e929702b9378635684e69acf03a42d68b4b1ace046a6bbc33b07b1052606081489acf3a742878d099a1211cca4793111fd9342623985ca82372ef408d4ce99aaa20043ae926c979707cc16646bb8c4a4f6435d8bca985702c4a08411b985640b416f811a991b406c76282131f2931be12e81ec989f02f48d44c35a14a387260acb7305890ca628580e90a0e143428084ed185640b416f8328829302d413d40e9800618b416b86a701d2141c6ba815d02c2052492392f281d31a9c16b80030c5a03a4285867d182a1a9c285814898670cec87340a5a316029410587228bcf00ec2f3492d83161c920a4c62d05ae19f430b87e3125a1642074c6a705ae000c316814901d219f44968c1584ea301e8da831897db066c101492d85ae05740b089510fcd03a60a486a705ae000c0748275037224b411640e9a46203a258ac17101f60492519c0b30182117c2f9425f82e64552074c50d0a0213b40a486a705ae4aa44088b151c4616b4074831705b6097a074d2a90a1a140427682b301d228cc41640e9a552143427680e8962b052440885010006055c450c17122a920460128c8c82931a9c16b80030c5a052433e86170b221f8e0ae81610102254407a924700a201743c3c32d005514be28791ca8293143428084ed00060b5c00586a702920c5c16d8329a4624aa412fc25f02374aa408d92a90a5e0ca20a4d23102911aee2598bc525410526001814905ae002c280850d255213b412fcbe524f620b20a4c14900060b5c00585010a1a4ddc276825f157e2f54954928284bf4aa412f832997c62aa454d8ab50f0e2a2a12fc2b30d4e14bc16d88a1063209e413885ef04be01cc10090150652396480c8f471d7a404c20a8f1500aa00bc12383e9102114be8e585131acd097e138830d0bde080412f432982ea461a12fd0911142097a157c01b00524c6a0a4c00305ae002c28692a909da16b4074c11b09da140428680e925524c8c941411b95d22afa074d2a9023603a455a411b8236144c171949482370b8c58a401583ca1cea005c2750461000e00186a705ae457431680150a1619f430b8665001616446bc804d26ee017408d871105ae0c34392818b045209448d3411b99ca1f8c04e400b80061a9c31682d7002a142c33e915d0156002c18687250df6046c37081652479046e30c850b0296163c24e400b8d4e18b416b850b0cfa4abc391807b0cca15bc02e823f078246549bb899510760f8404d836500b2105c19d872b00160e4c0b78149065103a65f182af0a261b142fe86391dae30c200ac00305ae005407485010a0e14340aa8151023601341b7802917ce))) (q (ReplayFast.packedGroup 6 0x1fba085c0030072042c19b81b90a1a0b6431682af045a081405e85eb0072000c085858f066d0abe001803902161afc19b41418b1e1e12085c62d000600e416c82fb02160abc118822d03363b8c0a08207040a02cc0e9812724623d0c3c342fb800600e416c82af046208b40cd86730a0e24ea157c03905b2000c15782fb0bc21f7217dc14101d227944a582af0006141c28084ed024e2dcc08f882d16be0bdc17d831120a10abe2c7803900060b642c582af0bed1be678c8b7a866f143416c862d04621f742f687e30cf905060a0850d00720b64001862d066e06e437c822d040a02f43c085eb882217ac70e47818282163c19b46f982820cdc35fc50d0bc300e400186be866f143401c82d901d2000c31682310fba09dc1b4806f16e610d2085c6a51aea23a40ae8e1d0cca042c12f8303817e328402e41418072000c16c85e10f5a06e40dd80e90c5a16342c786bf045a081405980bd03a605043528e1c82830b64116820504a20304059808303de24ec22f866b16e6047c37c84730282223ca47814705120cdc0154141a46205042878a028283371c918865b21fe05045a58ac1151a529c18187808df348c432d87f70e922ef437c815d11425212501cffb2925228609f8d8e8d7f0b64316894b0bda2c5c35f80bf1c391eb63ee822f010608c4316858b0bda0abc948867c8f0f410c74f8ff31dba079c26e45e1914203a4283850109da19cc093803905b2000c4f281b90f5a521449d894b0b1e047c074800305ee308c188c2570bde410428785e10d060c443c349e580720b6400189898bee25162ba82ae8f5b4f643d6493b845a28cc10248a181d22dca3eec22f04621644137857504091eb637c92d68cd32a849078aac8bef08bc118826f040917d6088855f02ae040424c45c38f5a3faa01cc5ad00710ca60f98d8e8073170c35283291b4e00e456a85c30d4a0ca419a80e90fba00e62e186a50652369c01c85f5128a03a42fa85c30d4a00e419493290d562f9451886250cd117d62e186a50652369c2e18329000618b42fa893b0bee11b46ce8dcb029a0d64837923a8bef03a419480390b8617d435285f7114125be0f98218927735d43f186191b9d22864b786b50c4a29d4537935928e917d62e186a506520cd42fa48138a4234922fac5c30d4a00e419480e90bee17d235dd363153e13cc54745f785be14be297855e8beb1894a39896f0d6a4a8427884f31679170e2e18039065248c41b282108b8700e42e193d915aa24ec56045c380720ca42e185f51b9648c22fac5c301d200e419480030bee29e44f085f5246117de2e180e900720ca49188f4f08da36741ac836b02221aec5ae84e90a1e204c0a685f6902715d44cc45f79b3a0444162862d1e9e199464e917b239617dc16d8ff116c11aee1b5835908da3d3c33293e90b16139451c8b148b8703a401c83290d7608442e146bb81d200e435d85c30cde19d42c5832908d644cc6bd810d06d60d640748813131217cc615845f015e22824c4cc4f04f6228651c8124902705242f980bf21be2fd235dc0e900720ca400185c302ba0dac1ac80811332009445045c396722ef435d85c28f0b18b496340398b5a00e4352832901d2000c3c2845321e64c7c620852125851e1601c878517ca1a94074932915aa1aac312946d24f51f765f187dc8f0b03a401c86a526521e145f186ab0fbb29e416f8ab5159a2a6c56883c30fb91e1607480390d4a4ca43c288130d563554400875d0fea42cc50186250d6a4a0c53784f314d5204e31986251492143c5ae881312df18944ff89f9140227d42e893588f0b00e435280e90f0a4ca435540a58e4a0294376495da6c629b2409c2df22c64c8c8e494648f0b03a43c292a917a11e1601c80e90d4a4ca435586330c4a4c8c941946526c62f0c9ac8a9e8eab04446ce45cb8d4a0cd219dc20906090cd6290855e807316b4074833500720ca400185cb06762b545f28625153a49ec27b8ac08b970cd401c833f06ca2b542e58a9d158218942ec84f724f5172e5288a1d147e25bc507865b087a1ff43ba83a900c251da19ac5ad00720ca40748003066a0d9419dc40f0822021419d842908aa4c04236849d06ce0434316802b0aea16442fb85ef17da306219ac0e9066a29e416f8ae30eaa42cc5668ad126623a0a19ac813066a0b7c4f2433586520cd401c80e90f0a11b424e8113021a3d3c332895d067600ac2e58575147125765ae850f1d39204e1948335007203a43c2846d093a044c0868f4f0c5a29242878b5d067600ac2ba85f71ace172a3c2c813146a18949c687849027204c7a88a48866b00e4074832900060cd44f08a790b8617d616f846d0bea2d74274850f027e2b8c3ab87550e9242cc16785fd0d1117d62c5858f1e9e0dac1ac862d276605244c445c397c6302c16f8ae30eae1d543e090b30bea1a1c2e18688866b00e419f80e9066a25745ae850f20f125764ae8813146b3554400875d0fea42cc501c2df1405204e3128a4905be458c409851327722ba24aecd550ffa1dd4312938d12ba1e1694186b58bb2174c5a3433581d2355401c833f00060f049d980c1029208042c78785066a1ad23c2c7fd0eea1fdc3c2895c93130b7c89985f7058a0bdc646478594e21e145358a6909ee40e24aec9f513e625744fd843d0752018489988f6807300e456a803901d2) (q (ReplayFast.packedGroup 6 0x18b46938de919fe319411381c302d236440cc873b03ce353a11ac62d16f6349c67f8c651bb64abc11381c3019e35cc6c88199073a08d46a78f511bd92dee180862d0cf218bc1ba836d00520e440e18b7b061a435c11443f98baa0fe47fe858896f731346778b7b1a4541062b2855f207312a481c8d009ea3079c7a84d0d858e3434317811f14b1343668686070c5618bc3068aa9095e18dc28786570fea42cc39f9041208a2aac1719148a08b19c4303868ea08318bc3158aa90c6e0b6c13f8294a06b153c6774d0da06a18bc2548aa11a1a18ac31783b1246134060bc862d0c16181c33c86710c56170468085ef0b560a8c1298319057940d6163810308fe19c433b855f02f2159409e862d0c1619e4315811f09520af41f890390b8217bc18c92e304a63402784cf0900c911fe1639035091211fc1dd81391b5940d616390452082156c163854f027240d46dc5047a3621e8a822c13919f1410633b86710aca40d61de847f820619dc33c915d02c10b1e23f82c6940706c44ea455b8c5e2a8223fc12d0256040c33b867908fe0582243c2c519f111fe1328c48858f0b1c315891a858f18b4315862f121e47ac48a891308fe121c25b9035121624742ad86330a1e148448885b5122e49c48e58a030fee1eac16384d2a07319dc6c0455b8cee181c338860d095e0ec42ad46818d02344281ac6771145384e36a91e89a1b343468385490a9e384a819c3ff06e940b61d68c64a04b15a4799502181a626227fdc0231ff5406e2e79364986318ac6b98d4f1bbe376c6f685c50b3230c23eec6370fb9406629c90e0a02f18ac3179230a0272fec94c8c1ea00312dc800500397464a645c75001897a2fc25f9c62d0c5e316a4a1cbf30982250a4a7c4b30976253a7fdc6770c5a18bc00b8085081a0dd2620c03d18813fe631e94209fe70b74856830503de4c627f8c62f05b244ba7f0c1b12321365e6cb8d50854f188c2d581a5054d3e9e721839d1f5d1c2600d8708854f094c15381d89f4b14241b284969f43192429d86909b370d1427c85d51b350ce62398338978707345e14f9f8cde08a40c54f87833230ea7c2c62f0cca13f433e4f81806e032404485d923d13dde33d822c88e301042384f6d926e0cb402e4c7989e2118c2b5834b24320f0c63c4f63a05212dc9c44f5b9f2e140c02884969eab0b8c13f82cc854b114c1524b758cf219dc0ad4ae196ea0b8c5704f51884a49ba7a3c16701ae1ba25a5c63d039a2d2a7a1d0ad05ba496a4f2c3950642065c21289e49e77297c0d889cc9e1700cc7854f2b80660192792c39d1f193c7601183709e330b5c0ae4f158862137c86e4f0b83d2018a784c6cd0f4e1312783c02f00c93c1621493b09dff0f042714ef98d523bb628185649dd309fc16741c580a600ac1ac81c49d4301ec03c8ea09dbb00a401390209db31d9c36e4ed38d421592766c17921b1144606b8510849f3d7484841a18342093c0ec4ec5808604524dac39913693b0e19693e89d7b13f49214eb181a244940334e9d882a11020e2c053038939fe28184572585396e31a85db0d0938ee33293f891fb10c41eb48fb9c7623f425988fa947b289c51e84b5120538ee26084bb144120763ec881c962f15ac3e687e1162e160a704c2d504ea514a6ebd0f527b5373e2988ff69b9708dc9264d758c763c2489e4d718b52340a6b3c03101d6033c0a182fb00c9356621190f08bbb038c0bd85dc9a2b020c12780c29a231074192837c99fb03ac0b2814299d315240b489c898ef00c47044c4186420e5461cc4890699306627e923896f7059c5bd4bf781a2019a5fac5d51dd52f9613f904897b313dc3e04bd1884a064c4f24bc583e617325e1c27f05252dee0678187246a01925b9c50b22392d86284849696bf12f488b914a969709fc16e8292968f173c3e481f71bba2c5e52881ad03de08a2587c41722012ba604d92028b8f173c2e34ae38a163442528c5cf2859292633193b4946b173c8124a31819231da409c4fb1025191632286a12855280e313921293cb166461c90ec93130e8401a80649277189c9b548e98aa2375c34444918c521242450c6270f81223e139826d018520b627987c49057140c4514829808601b23f7c6470d1d1176633845d0f0d1f7668a86568f5b0f3c271478785de0bb406147858a2644f23c0c091256d1afe02380708bd701340288156881f01fc042840e8bc3020404284e888e3036c04e4435a77e4e5a1f3c4f126ad0cde19b84bd098220a219bc82b098622ca17dd1b70d91042e16b88e881d31fdc8ff8bc4807305d4061400d87ce2c3a001c03905b203a4001800d0a16042c1b2841105f611543ee81d301560b641b2850b0f090c46236847122a90bee28593ad0589042e01c800305b2042c3ee81b9001a10e40dd82af8a1642bc24b414187ba0172085c03905b20034001850b06b218b42c7928b046219f435e866507ba0f92006c5ad00720b64074800302160b14006850d055e06ec03880ab05b214340a042af8c5a08c413b807308690036085803905b2000c00687ad047b05840ae80f51c450036074810b058a00e416c8207000619cc280850705f606ec0dc80711276087c77082af04ae08f459c93d903aa18cc00642af87ba32840138e23055d0bee16c8988855f02fca48423d9ffe41ac7eb8ecd1ce241dc11e81970b8a) (ReplayFast.packedGroup 6 0x88647d8a3c843f140460b41f98d323e820d0c50d0811023e06a808e832f44046de40cb832e09d406590d9023e43ca0cbc27704ea146c0cb8139198609d413b851b032e04e40d041978c560b140fc4119882e153c1cc8444819709d43158c15032e04643178275019650540fcd105034308d46de40cb99f2033c0658197044235b40ca8055024e17bc6dc8dc5083607e43638f2b13120e441cd81a11b5907e6120807b040e48943bc81f902c605a42e28f311b8210c46da41a197e636ba0cbc2750342325c0cb8c7f046a32aa0cbc137032d06860d0826f043e034c0d08679019600cc3158275040e049c162819701121b5c8fe923300ce07946a38ee10b5237142c98daf08360e0210fc62b04ea087c09382c50bde36e210fc1a1040e200c10f41a18cf2032c0d6822f0c5a18ac10383910bde17042c98441194e385c2438d5b03420a8c6dc4487818e00cc0f2876921dd1106315862d07221704065827501a60e941cd8441090e1f9409382c51b791f96315862d0b824bd46af85a91bed121e1d283a1072218b431782070d921b543f283e106da3792220c593032e32c464f81270b52322c0f292f5199a43ba137c2071005087e2f78ca6832f18ac1628c96832318ac97b416b87c635f42e2878d1a560f1a065c26f04ea032c06780c719de4a1c64140cb8c5a18ac2f7816b01960e442e08191044e349c6988bf316e906460c88d31074a34d20c8c3910cee081c10f90d71bc610446b98ded073609046ed90b50b524c443698d4f1bbe48940cb8268819705ac2f781190c5a18bc1378275040e06446988de31a0e4a1c10f8053224a329c0659151111906460b5811904ea081c0c88cb9088233fc8978c9a8883087c065862d0c5618bc13a820700a60dd41f084411906121c44644418c5a014c0e18199043e046413a91250c5a18bc065837507c219dc33c862b04ea081c0ae8803191e322c220878f2356325c63182bd1962327c14588048883202c2208cad082605d47984cb9990e380c401419182d618b431782271a4e01340c8832d2065064611382211a2e01ec13a8cef1c06015469684151d3a01940188cb9029633440b281910dd2090469d4191882a064274ec4150da206463ca91791a6905ae2f7826f04ea081c19f8035222e05ac1138d310742380c03292330da21e3c0c88d7d1a59064613a82271c0634c43ca880b1a6e10c40c88ced1941064626f819119a1380e315913e8323059403286cd0e0e144469a416b840e09d413785ef222e00d419f81190cee10440b58ca7190e0e8410f9125019601943688795101606446564d7d87c63a720c8ccb108364fa422083e3194505ae08c862d0c5609d4103819107220e841cb85c11a62385c6f98593043e35f4120931102d6380a0c8c0350c5644bc69881910dae48cc032913f824e4bda897c803224b18bc09381291c46441288bc0350c5633bc68392870742320c0c886d724660194243c127090d05ae19183ef02d53cc6316867904ee347465a807f1e61046607982750c56445c16281191b79445e08c8275022e4426315923e823309d411a8119220b18ac1628cc299f7034c67d5101846a330a65ecd5f046a32f2664c235199143fe63a8235188543ce31582bd18b943b638391f8a1bb4a3c2204ee19dc63b8411750d98c560b1462e40cb805200740654bf3809a2fca86bc6770c5a18bc1b68053081a0cb41b950b5886e104464d8ddb26221f941f48ddea1530b7c48f440581be101467a50a38a7a02dc061509181c620a283cd25f12e941de0709075808e01ba837c0e100e541b62e89236a0d7173c2eb885491ab005c01081c320c923362838d8090c721bc43184ef1a9a21c2464cd4d117a235427788cc917b14241b2840e82b3141c0ac48bb919222f427788ba919313cc27b88c890c721bc2798862a0cb01fc04180ac9bc30d8410840b78cca02ec05b80850102378282ec62720d91a6e283869aa0b730ec0ab40b9817202dc42182f4a0a30b642fb5049864a10741c150458052009c14450418a160b5c5245039a71228d20acc66302b1301e16c809b04ea1a9c60390ce87ab0b6404d8147028a00ac1ea92fb1fd10f56136888f079e138c1ea840ca05b0f3c29184e29ffb14c43784f5185be44246094d0d869628d2680d29d0fc92dd61cd8d2888ff0084041801700fe032c42143f19a6217bc68d42c789520efa11ac2c7020619dc338847f027a08d42b2855f023e0fc481c4235858e047c686823516ea18ac3179231035a0b1c081847f027a181c33c86710c1a0af41f88d0107620474257842d111e0c64114823101be3852680c2c7020611fc315813d057a343411a92a516eb18b43158b7509662dee5638985036227825bac62d0d9725f455c81b113b108d66868489058e040c23f813d024e18b4315862f023e0fc411a81bf189a33bc6938031019e1b2c9188391075a0edc0328d291a621b1c368854f082e46c43ca8abf15720e046d189b48d9719dc33885650abe0edc2548d00846b0b1c081847f027a19dc33883f1208208d21c2c0530d960dca11ac2c7020611fc09e8d0d024e0e14244862b057a040c33b862d0cf218bc0b08b751be2025c11a803118ca31343658374870b18ac3179231058e040c23f813d057a0c046868489024e19dc33c902d00620584316862f1be2025c254838506ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143470e443b95a64b3c21d8a890b762b142a989831596117455e887d1c0b12cc260944a90fb452c3fb87c924be38244ef455395a647cc53b443b8722194c00185c08613117455e887b10fa164c2da85b30b5a2a245688983158a12f46aa87f70ffa1ffc3e487750f7e42ec54c843b0cce13d42778aa7156644cc48c806109b60cfc7028f69075206b44ef854d06120dda21dc4bd1aaa1ffc3df8815228e091c9b8843b0aa642247a3437785b20dda6f3d273123106ae0eb81aa91171aa428382d71bce222a269c4631ec2134c08193e6a27313e49aa50bd89f24fda6cdc3890c9a11ac2574bf58ad23fe23aad08114ed11765fa845d0eaa4b4c568445d88ba2b443aacd9b2371117622e8919217a2a643aa91af1a662a2222ec45d17ea1a94276855e9a6716e42d98ac521f62b2a22ecd3314ee117456891391a6629dc22e8ad1217a2a648d78a8921f63e3e2dc8ac49a673e3c69950fb8c4e15a42ea90fb201934ce56591ff15a2141c56585b9217a2a648d78a8917ea2b1431385690baa40343e687eb09e613e45598aa7270e34ca8ffcad3217a2a648d78a890ca6130c6aa87f700061f2456291c98ad240327c7c593235e3e3c8e451f99c762aca7c7cad305be2a2443d887d0c66130c40a91630caa109c400875d210249b40c0817d04763e3a8e4c5b315a142f65fa8d189b3746bc5448bf50a06141427d8aa715322acc25b8345241e1e7c3ff914b159649dc6aa8ad288bb46bc544845d15a646e433d85030a0a13ec5538a99096e366c5629377217946e65fa86a50abd117622e8bf5235e346454c8a8924ee2b2c31a850309f62a9c55984b7068a4f0222ecbf510fe4b0c226845ca35f115c5fa855ca353497c4c1475589e613e45598755154d35f63178d7ca17b2b4c5fa86a51aaa1fdc3cc91a9153214142298409217a0cfc271920f156546a68d4920f0d562aca184c25704ea0c228d4c34506962a24776c5bb158934663528d189b930bc486d4bf5a3523bb422b84531532372456885210a522acc56984f30c66000c5fa8ac4a3533bb422b8a891b922b4426184b728953bb66e48ad10c4a1a9443f85f323522a242dd8ac51dda2a9c29085290a4e14ac5598ad31a3a13c44ef85d7254146a68d48dc915a212dc7768aa6a353149c2958dc915a21a948d488010eba17cc12b887f224629dc294926d15a53bb63528eec86130c2453b4dc98d4a49e42df86430b72372455385031b4e0cc26e4c5b9158a260c2df8a890a422acc29585270d4a21fc23184f10692372448c80610972122c3ce87cd0eea3da41d489df086e4ba26e4c50f0c8614a456989830b662b2c2dc8ac50ad214ac29386a510fe19146e48a6314ee335c9f9881913be1f2468e8d6d0be6114c54c51ab896e366a8d4cd550a522b4a683cd072139469e9bf8c90862b0b543538314833f067c2c68c3aa30b01dc02a80c7230946962e785d71401466e0b481671029465e3138629171d464e2bc8204a2f316ec001517580f649128a9d0450b7945460799470a20f199488351499f760b247e641e184a607828a1c5691ad90cc62358d7b092e01441b8802706620cb419584af02f204dc17c81252326017481b513f867e358a897c63725111fb613f87eca24b1f5c7fc4ed980760d3476c808aa22f0b7ca058d55102a20042a29100a20b13046aa51018eba304a877c5db28a9439615b8ef4a1af448c3538ca6a17713dc9c750b582561442854c12b199d359e0948d669b9b173c6e6443b897a10ec28a9370990710846415047810e082c44c5033950a3e9653e8f55869629fa79ac21304163dca3d2c2b3062d028e26287a30f4a46c4382837d0152028c0c44f31884615241be904709892cee16e82e316753cae1d8818e8a33107c2a4851887db0f8c1f6877a9e170e8c674923518293c1609585112336333a63bc0eb18ed3b860ae804902b53a762e48f3505993a3634f8c109c430b547c24e178c923022702d3890b11380e2598eea9bc70114038421d843a160a6e8c17b1fc937062848dba9b6b1a9485d4d7d8d4a37425e6c5d50b9e2f326b9caaf12f6275c92f8ab09adb0d2c90c4d4f8e1e353a6b5c2d902b5353e3198ab69a631044206832d21cd253e21483fd1941250e4a7894291171aa4445431584ea0c52683c93107423a3267fc00319e71a647fe4cd188d63e92666c1f31ea9330e92882e3027e35ac40a4cb985c24f4a658c33f269d31fe30f861305611be606a8c7e8a6714cc17186f8994f0b5c18c4c9b82e6055a645c3fd1b660074989472781ae1c9a641c3231c4114762a5851c8d030e942a38cf3149d019e340806698ff08ec900422f8a8e08ba594c16916512fde0f38bf6982f10fc1f090e3098e146260ac0cf025e0192134c24104d12fce0d4820497e3034478543c786460f1a5bac4170f1e47f48784b6f8b7a0e3a594c41921c92b8607080c295bf059c11c8778847f01ec11f920095bb1db47024a4f81a6019a51ec0d908890e06212838093134d1c037493f87f63c122cac69901861654870493192623a1c1cd909892630e4c1cb8e9883ab075449893df098612f449f49218bae175450e48fb897613045f8488d95c20b745944805964a0b745b747e585be0b8c56f476985be2b8237cc53305ba24ba299d0a91241121e52786f888830b8c56e426f8a66087a117c41919f5) (q (ReplayFast.packedGroup 6 0x189480d4de7802e3c726b3c2df1acd375628991769b2f01fc1154d67860e34ce94292709a0f014c2c78c62832706540c98fc29a0b031c7a24c8585ba3ba2402d0b31d051f963f2880497e71854307861b0c422fca360c1650d8130de2ea9138980b05946b34b79806a3c2a08cc0d7023125be2e9896e95130094544478185ae1e0253bc50714ed2d9620e916496bf1aa46ea49898d4e38822abc0e1131110162ab8404814b46d40524b0189f640b2569c0c71e0d1b8e13a86e295a3192480c4acb80ee3a82562c46b1eb52af603f8ffa956705c48c34aa78b9e51e2478c69f11e10fde27883f6953313d49904a89803230123f1c66f0fc517d628385f494ef19d419a4a6385da32124efc4ff16f1272e3328b6480170b5400549838a02526a498c53f286124662788b0090fb0a149cc487b837e070c0cd8f768fbb0eac0c74755809e4502360c0c903111a2609d90908bd3082c61b4553809a0cb41ff83708a8705cc70a416f82de1a0c2f4445d88ba24c41ce8399072a3a1222ec45d0a860e8c1cf8e8a8a87424c1d28e8088bb341c84a4013802641821f6c113021a15da1eac25303bd0c2619591ba850313dc1a584b31b2d090631284b308c606163f883e70f5e0fb4268417f86122b4422e8abd04822a9c259818505b605fc1ea87548483061416d830915a2117455e83d514ee44cc8438918830b061456986490d3205fc1848ad10c4a117455e8fe50d222b2c28785310c6a2acc2778b5f151234142598aa7189649f454c85d51dd906161ea8a7705be0f5453b830915a219fc0c2817f210106161848ad102fe0f5453b845d157a130448c811f14c64b6c3ee417f86122b441ea86c10a861a242a18ad306122b443608d550fee1d24844845d157a21f455384f50aa62b141ea8a7702fe061443d85150a262acc239850109ca24ec09f82df1396363c8b18281048245d22a1cd3313062a2422e8abd10fa2a9c27a8553158a1b041848ad10a860cfc1a58a9908a233b46f389de9a671a643318553158a0f5453b845d157a060c48c85d50bae2a644ef8df10136433c16c810f019633fe95d82308a8713d42a1498388ba2af443e8aa709ea154c56286c106122b4467f8983153217548024cff8aa62b1443e8aa706920c2456886c108ba2af44ef85d710fd260e1a486990cc613d416c8df10136433c08180cb257a08c43ce879f035a1f343ff92ed0b0921fe27a93e31c0521f61ea8a7708ba2af40c1941a8e8713dc2ea87c08aa71d0c3d587990d820f5453b845d157a060c48c830910fa44cc55385ad1596154c3ff88010f7e1d7443f86990c9216ec5448cff1566118c9078f61067e0d140818a991be2277c603850f0d220b6c9e98982980f154426884370782068243fc30922f11d0e36087f70aa616b456546c187aa29dc22e8abd030624641848f4715a1154e184914b15a1150e966865a88770cc460843098d3e0c242df8a8886130c2454c845d157a13dc69943098e862a9c2868d7b0e862a9c22e8abd0aa613bc559843b061211b4286814d09d24c1422e8abd07aa29dc2368ae31232060c43f8f6e8613117455e83d514ee13bc559846d15c624640c1887f0a8616cc7fe8acb1ee22b4c31c83088aa71b042dc8ac50c4e1fac3e687c10e862a9c6038ad30cc616cc7f885531595301e3ab845d157a0f5453b82df226644ec48c46c18e862a9c22e85b9158a21fc55e83d514ee199c2eb89df05b243447f88e3b15c6198c559891915a6060c16f85130d811d0e2df8a890b722b14286887f0c56117455e84f506921d0c2eb89df05b2026c8678e3b0cc62acc569920f0b86144c3cc83c10f7634f420647438b722b142df8a890692117455e84f50c4e21fc3f58eef0f9a17fc2c042938e860a4a43fc45d157a16fc54484bf0962512a40ac63d1785154e8d489de87ab205428782d70d4e154c22e8abd10fe301c7028ad11f1e2b4c2898ab30cca11cc7fb850109ca45fc562914713be46bc2ea8a9901360f441ea800b009e37c28d7c5532815451e8bf8ac5288e2b4a7c7ce0515a2301c40a850f05ae154c43f91b9235e49dc8a34e05902a0b5c2a9887f130638148dc8f8f13bd381622e8abd15a6144c8fc48158aa6301c40a89df1c0a2b444c18f8f9f1e16fc54485d7036243f419f83491ac62a9a702cc07102a277c16b85530c4a38148f98ac50bae4a0c7758ad30c6e498c53151f38ca6000c8d785ad228f4e8c5654e05980e20544ef85531bcf16d42dd8acb158a18d48a34c0788ba2af46f38a890b7e3814568481590fe46e42a9881515a218ac2df8a89180e34cc54c4815902a0b6c70451b985ae192480c8e0905da1e1c3c091b326f146be4ef93230bae14345248ac4a28f175c7754815902a2b4a88ac53521c142ee13a92bb0015401680292d69bcf117455e84bd097e379c56850898a1e2b4c31983089f0b0b5c3538f84a01b0b646dd47a585ae1e927a3c4b3289121f622e8abd09ea5122344ca7722ee2b4a2a9c6a705ae10ee22e8abd09ea13bc5538f8515650c26569830908762b442a986890eb60b7c53b468995a60b8c531455395a60c24565843b15a216e45628569130616fc544869f0c561a2440c881b0f921d0c92f900d13be2a642a9887d123249cc8728a77222a298a43ec45d024e433c02e856f1c62481c03845538d3e18ac0bd82d90136) (ReplayFast.packedGroup 6 0x2bae27b893a94132bb46aa87f70c662bac5048513127644645c689e697532cc49188b3114aa14bc6aa87f521660b8c5418785150214046aa87f521660b8c541878515021fdc3a4847319852e3621b92a4962f173c58b4b8b8582222a598c33514aa1d1c297493583de1b8a3a3c2e315ad0cd652a83350a5e1d1c49a8b332266248c26091051bea1fd42898e73166124d6899890b293a2a0a3a3ca55059624d419a852f0d4a09fc285855f0a1e35d2297c2cb15190cd652a8637059624d419a852f0e8e2ce45998df50caa143c28987f716621d242808be51a491d1e5d88b8d1752472c28785490a261d1c5c5813f0a0234925d8cba909662a0a297c2cb126a295419a85070d4a14ba5d4c27f1e050cd631b82cb17622e5c19a93d91752196427a87f71dd61d2449d85d51dd2283c5c4813f1b4f0b645d0c09b0a1a057219ac6a50a0e0cd42ea8da717110cd62838ed7066a2e8276bc4f1225d39ce17190b3245e44f42878ee9027e30625d7c6a9194d2cee354831c91173cb44458b5e95af39cc8e5415f8a1a057a49ac93516762b5a49ac2dd05be2bda165c2cb0a161a645d78663126a27b4320843a9d1b06a41014c998c4e3cca5d7c93505962ebc3208e8d053e30225d7c2cb126a3a342358ae305752e8e13c912a96e71a6459ac62f16e524d649a8699059618bc3318b7293e7198c34c8ff0926b3b5c4858c9913e624d2506c1f314a1282657684ef15d527ce34c8ffd2021132e2658ce6926b326409386990596198c7f89081217227cc49a85d7141a130450449f3966a175c4f98a0d228e282259acb35175e2e8c8a3c183256142e6840912f1515420633182cb0d323fc48408699150a175c4f989e7141a282486d82db210d42068408a8b09822a0a840d3931515415e3e387db14a124d65d78935174541560f98ce69d9714e40614ec79d9641541f483e31d8d415682a83f31d913b2e765906907de415a05cc2eb01721e1a24fc50b0932127c2378371009a058283cc25f1f424552836c25f194d404654184ef15013dae54184f714f93bf67b5817e9daf44cc1654e0185b24b426bfd0f92591326641582ca8beb142c2fa8ae30222361c2b2855f009a100c080908099132b4477e4c798362497c12e87d10e4207aa623c2db1c2d0b2e16585311b9e49dc5dbcdc724952ece2ea85cf17092eae3258e008a4b14943248e00974b3bbc2fd8eea973b13e41a582810bf217ec6449218973730dc6a84b8f8976458a4f6c2d727e10b2e53f89ed0c560b2c34c91970cc6433c5428a8109e227442d985d7150e1f143e5907893db29fc54082cb17362e3c8cb9231150a27b42eb89d093db2a2c278846307ce201c3e287f1067e1ea43fc87bf22962a0c54389ed180d2e6e1658b998d32198c867860701962e561bb8fe91727066c5c8c20504a21a3a0afc2d901362ba40af83c1274d2e3e5bf82ca970f143c8084b7f8a0a228a2b0c50f0ac11cd639a919092df311c37e457f8fda15fc90742cb859629f243fd25f0362097439ac96f0fa10b2e53f82cb232e2a1439a901b17391cd61a585d509f2459c81285b317650b2e8cb82cb16fa2dfc2788b83114e2e1c2e092771fca0b6c0bd8b850b9e201c91791470bfa18dc1668ed715ce07bc50282f115a20b6468e947b018518168d9822c85970b2c5cd8b8b173e1754a2d870f173212cc43f42cba32e13cc5c785d505962e4c5ca83c30fe21ebc9b98b9124ee143c26885fb25110b2e16592770a1e175463c92770a1e13cc5db82410e6a2e92165d1970d32118c1a585d509e62eac1e1856b18f228d428787c70f9a1a343d487db0c6242e42e682cb0c092eae8128bb2971f13cc8cb8b8f175e118c5d685d1078641b4863850f24ee2eac31a856d193235fa8b3d3fb18f145962599392a0370d2c27c901aa2c730dc96b51479c061c3c5c051418c6a4a2289ccb9528be2eba87bc5251c0142b6175922097a30d545b0432186422f4284ac5d51059424e35482d706393e763538ff09ce7143c5af4e639e723e742a58f989c9b078c6284e2d9c5a39cc2a58e6e9b27393472181e31cc5134e27a851309a513f627e8d92a123105c1be5089898e050a19dc2dd067642b2840c15b1da2055a732c5d125110a062ea828097b717542b48bda9cbb39748e18e64a0c307a4727502d8a06360280ec05127f90fe61a383f897e709445f9501985e607e277ec7871c2d2f0e16e8bc31dfa4caa802c4b313a93fee6e185c69f870b641144f8f8b8a40727bbd167126d25be399896e9ee327544e884b113b13d8633c91f09d5b08247564ea585b208c217ac2f525ce0bfa23dc04508f601bc059916b0332467a697c07700fa3a921e4cd2f079111ee02281990b76070a23cc6650c4611ec23c802a9eb7106c222404b8096070a17dccfd05f63c2a639c62f18e53d1e25b84b314113d164c38f1d8362278a187c177061e313a783cf0702ad277e0ab81610a02097a1a8c35113bd3c2e01880cf0252018a783d0f7156508762eb825d03620872521c1750862455c01392b29437286c5ee85d91485286e2eb85d5143530bea218a430ba630ba750cf071d42503c5504f079216244c258890e9ddb07bc1684ceb85ba33ac5a54ea1897e12d453f4e8b8c4e406a698c67b1a611d1e16e874719093a1625f93949d031924195943b071d388631a8ab09c0b))) (q (ReplayFast.packedGroup 6 0x29640d6833f186e3d6a6bec653058608947a982d91afa27cc52e949d14cd3d4e1128a529e4314048d44bbb8fee1f243c28a34890343ac8158160844b194c24082250e5f16ec3878002844b18dc32a87f70e92120432982c3044a1cbc5dd88111e8e3c8471185bb1bc642e2790c62d0ca616ec00186630a1611ac32490f926fa06f25ddc72f0902194c16185ad0b763e6c5dd901f1fae495c0ef825320e13bce089810d1a813af692b8a3303bd311e12b8c4706091cbe11284810c6e19543fb87490e5e3bcc0d6916114e2273c13f81f3199a174c169821b14f64e4c701813f0b1e021c276912b14da3af49804ef38902194c16185ad0b76000c7cd8973203e3f5c0ef8b3784a6385a112c6370caa20043ae87f70e92120432982c3166e3fcc5dd85bb1bc608925ddc8e7228e25f259bc653090248ec1618bbb1de6378c2d692550b1e2cdc4b94ef38b7612025ddc2d90b5a16ec0018a0b17323e6c4a285f703ba09940aa81511fae39c47798f5317763c82112c5ad24aa163c7eb8225039a17bc73d8a86a03f07940f18e7120de407a59bcfd7044a07342f78e7b166d48ee16c92398a1646a62dd8a0a95d3079c8d447ed87161702240c48115d218dc32a87f70e9248e448a86530586451c6df8ab8890318dc32a87f70f9228d42b585cf15d21894925924d272648ec24087eca49b2ba431b86550fee20043ae87c9232206b43a48ff385b23fca925c6370caa1fdc3e4913f14692ba632982c314e618dc32a87f70f92492c0fb85cf0ad6464451a81ad067e2ba49268dbfa21236fc913524d946a0cfc31b8d6314e229ac1408a6ca49729cc8c8924792e606c44e74a5183e6176c528524589ea29726becdbf1af948fe2e991058ba227d24a3ceeb1c06251a5abd1051581132e0fb874913ee2d5c0f9893b19ce13b426583c10dbd48ee31b86550fee1d248ec89d4a47347644ed5237a3b223fa860d1d913a53b2e1e08dce8a7714ec76550398b9e40e25d2c34517492e5e1658b96a07343042b59039246b06b419f8ae8a44713dc8974f5b95d2295a5cec4b31739036606c8f5a978718d45e145e9818e17a228ec4190a3926d606b89b4a4431aa44c840f9892603e290ec64928752a260138a888fc719b43f14d2f80f234ba90cc66f0bed301e2778c069a7313d469c424189de09028e0c6270f89411e02a91c082d710540b5443b8c8610ea701c4f51c05372e02389988d03034c3404be785aa2f9a63bc257208d14660b48518825b04b463b4adf81aa2b7a393c1690e4d14760b4851c91933d3c46449b5882e26d2526c1e71b95281e5038a4c9533173c54c4f47a3b223d219ac65306692ba6700946915d1281e5038f47097a288290bcf630bf64da2597cb2f097612dc4914b2f924a130c5975213977a4e4a905c76d00a20dd2903c8bb27251ade312856b26da120435b4c29985213d4601520597fa13d46105203961613d458c51ff897a130c48944cb84fe47640f982d309962d320afc33f02bd47e6088850b1ad547ce2819196a3e313d44de4145816205128e1cabb09ea2a928ddca9709f22a925b6c67504512d5e5b68b56a37325f42598978a36b29742598a58a35f10b417a51a9846e3ac2348c61302f205dc34846f18a761bc2590c4b31545223631b863516411da63b4888ca34f0b048d2c2d715a2322405893b6984b2d8c27a8b5097ff2ffc2598c24961b4cec5524941963612cc58648fb91f625028cfc50b2266465e326838908d645446bd437f8c5a0dfa8c4d3ef154213e4549492b960a13e4588491f9256247a584d18915fa13e4584518989ee13d457c518796d613d45ab4475804e11d4a384b8585ae05dc18c4b71816602c405a82ff21ad2db65b689f682df109c0b7492b9256333447b4b6d999a2d4a4fed1a513fa2db22c3c5ff0b0d292641580029417292400149ff96e2174c4ff4a05970a28142e88a0a970b174c2ec8b848c3314ac30c517781be08b28bac509279d458e840914b8ca62e2a583cb0709e62be2577caef096e2c2a895ca7109ee29aa498c93126ea13c451549bf9dc626fa88ec50b1bc10bc617894388dbf14c436f4f238a0e1aa488e4effa64a143c77f40f981f23c8a4dfc1db049608a24d5c9bf09ea26aa88cc17b0a79441616f8a70a17717440bf50b99ce23bcc0948f52a16f194c00150ad88aa111c06150818d4a17d24a6c5d107864c9a4a0c94d09662502808c353133113ee27d867c8d37115c34d4f77803202720a2c2d70a020514770809d1e3109be239826e9e070b5485d4ed78c5e188c33684989ce718bc332846d0c4537d61f280a49aeb112c22d80c297670bc40614bad84ca02b25c1cb8317662eb2692c50b0c3a0fb424c404b8452012c11649379eee24dc8c480aa989f032c6274cc38032025c4ef4be5a67a05fa5d8d02b01552e0e5d985d117052ea631984ef0a264462562cac506e246fa598c46d16612e3685b856496030acc85645238566222a1e9c52309c62c049c883d326252cc63178665234d2b9e17480c29413025c1b849e7866a2a2a3c2c33f237d1866281855e8aff118c2bf449f8d4a114c2828564866b0cd416b86a716622ea43c28a8313ce0444571849f0c3231ca4f3c4c112151e1616b852f1aaa1fd485989e705c62a0c3c28e731501279e6aa87f70d4e2bbc5768a090cca262463989e715ce) (q (ReplayFast.packedGroup 6 0x121620c8680857f0afc52f800d093e0afc006869b090a172c57d8b068b9713b42e54485905646fc19f84848d370afc0068929093e249c31285071146515c94487eb0bf21f3434d8b11160a35b459248a3924e1894a2b928927261fac2fc8aef0f9a228c5888d6d160924a615f800d093e249c31287c10fee49c44158a6691ef06c4112c25d0e69003600682bf044a44cc475d24514b11ade91a8a34801b251c47b8929057e194c47586b713d6174c9c99289001a18d42d8894091d723dc4a382bf0ca623ac4ff93932512003425985b127b927fe15f8c6691d70b644a389290ca623aa4a3c8f7057e46d415f86250cb61fdc3e085cf14bd24a615f822513fe24a415f88f71422251c2e882bf251218d42d6894094230afc9c985d114ad24a615f8225125227fe8998b08928f2be42598afc925f4d245854929857e249c329862511ee1f143fc8657272618d400685b51281249e2e785d115fd248e32b87f9238115fe3cc857e857f0afc0bf415fa35a483c081815e857f18dc49182be8d6f194c4804659a2ba391a265c56b26da48d48c842bf8cb2132c66882bf0ca616ec24f88eb00062ce433a85ad1ffa09fc31b86b7128e174c4ff900913f11ade4fb8b4f169a174c277912e89970afc4fe86590c6e0894899849f0cae09fc94487f70fea309435b84ca857f194c15f865912030b64475c50d23510afe32c82250c6e44cc24f88eb0cae1fdc4808b6316b62d4423182be920307dc3e48653207228d46588b3891d70b647e4863704de1ca468e8377035a195c3fb87c9232229ca32cc6590d4a23ac11286370ca6141c89988cd1146157c001850f0a42286448086570fea42cc66b8c36920344cc48049258ada176c7fc48eb924e249432c88f70d4a18dc32b87f521661fdc3e487f90a0e2334451855f0a1e148466b892911d62f7c8148b88925318945f78bc1105a2f220acc62d02b223340014925924a249e16c86590ca6141c50588cd0cb1249632c88f7262e240628386a50abe14844ae912e91ff4c4497246599202196431b8225226623fc32b87f70e92249449388eb23b22852493d1d91441249631b86570fee1d24259892723b22842480c225226619644928929120212dc47585bb1701240631b86570ff2194c3128bbf0ba220b44808be89253089432c9133124a12f425989270b762df2493c5d1244524964928bd312512496259892e91ff196411291330c6e195c49287f709662c9c4934659844a44cc52488ff0cb21fdc3a490c10ba224a2524c8ff14920b6432c87f50e7e18dc32985bb141613b42d68eeb0ba225dc5a58a9694930894899892f11d624a42e78a94925f2f04494d189225d23fe112913311fe48fc31b8655124a249c3fb48ff844a44cc16c88ff0c6e194c32a87f704fe24942dd89270ba2282c28085ad167e40245a249278c4a1f0470184f9168124965a78b3d0ba2247e27b9288920b419468e93350185240616c8f2091ff23dc31b88ff184a39945a148ff8c6e173c8c48eea91ef44cc11246158c2a2fcc34748bb9e9e22ea475c5d109f244ba3c2ce6d1cea1714728453393aa13d44ec444f8c4a4c3215fc2d9013634e2112c17f057e241c11284bb089e0afc52c444f844a0afc261850b089e378452a444f844a142c15f84c30982113c8df833f1056297c242d36d0c66299a227cb1915da173c8cb8211207a2c6a15fc533089e0afc31b82250f0a195c3fb87f50e9242cc475848523b223e434d890525de176c2d88900890b089415f844f0a661e1447586370cae1fdc3a487c911ee23fc2e9912f090a28d491b48ff91f223fc34d8aa7120923de2278533121d23ae31b86570fee1d2432991d904411e16299844f044a2cbc492869b125e0afc93887f70e92247a299cb33044a12ec536844f8f0a14cc15f8637044a194c312850b1afa195c3fc8a4906c2113c26d8911264620b448647858a660afc3c286370cae1fdc3a48f468f0b14cc15f88f71252513c4754533966614cc11284c109860afc31b87850a063784534478593f61e142e984ed251114ce31b89270cae1fd485987f70f9208942618533237e20ac19f8a35150a2b248f992ef0bb62b0a299c5330449249e11284c114e218dc32b87f70f9246fc19f8a3514e5249649284b3124d14ce260853309da14245e9912e9b57243c25989129afb18dc32b87f70f92244c25e846b1216125c1b0833f146a245215fcb33057d30de9af912e966718dc491c6570fea1cfc13f82dd052914ce26086370cae1fdc3e4846b092e0cfc51a8ab8857f194c15f82251666248c4928b2f0966249c34d82f70a6636a46d592269247194c15f8637124618bc4f9922705ee14cc6d549238a16249c25e89231bc2358c9b789289667089425d8a6d044a130426186530a162ccc3c2850b05b230dc5054b33844a130c32989e7166630de227862f13e6489c73f82f70cca502402e4b33844a130453847859bc22cca1aec78526d908960bf8225120e0d741128c3698cf174c4e64c3794a6196c400875d12e2273412e929527a649b40c182db14ce319c52e435d986e3d4c32d87ff0f7e089432982c31b7e48ec6be8f5b0ba229740c18555086e295c16c850d06ba282a7adc653044a30dc1618dbf24764e4c6bec2d909da2c24505845106b930de1128d7d14be196c3fb81f70f92173c2b591e3146a) (ReplayFast.packedGroup 6 0x49c43fa90b30fee1f245618a9502fe396c3ef850f07820f0c7fb8d728bb3176454a433792be025c31288ff066e23b247fc09712be23fc48f89e3158228043fb8aeb1539247e04b895f11fe18cc45189d3012e257c47f836b0c66247c4ec48ff95922a5431988ff0bb2247c55c48ff946e13dc47f49f195562a745ce8ac085030a041a586cb0b11257e4af8097229642044c389a5a4e21fdc3e489a512f225dc686817e934b26944d484f9177d257e4f8895f0d52194c50b8f1d143a0b046908b34943b42044f84a1792be025c56449f192be025c564850713e2285c7b48aab06962a724f8c9f1143a28a431b8b9b096e36045074a178f9a1ff4500d2810cad26fe1a58347172d26de3e489b70b11257e8b1809724e21fdc3e4895f12ce3da446689b7936e506454749b7a8ba3d524b3ca950bb2515c54a84f91545257e4af836b28ae275427c89d292bf288c50b84f911ff2864a2b48ed930e49c43fb88a797b225f2451d35302fd1c4e45187132371228e6ee8b0c8e271b2c0d890048d6b194c918461d9abe367c0f18d348b975134405436b8bae17544e9433792be259a0dac4572441064e16b910682b30b6445141178026229a074c4f9096e2e9204bc5ad0b76056485b864b0cc6172c63386530d320bc407482d91fe2477c4a289bf032616442b98097058a31fc0bb85f7120a43ac0aa90e1085a075473d8ba7217223b204bd06505b217dc04b81170055064e33186991fe2047c0ea86630d323fc44a282d9040e192c145857d137e047c35f82c51ce22e9c7cd8fd700662e440c98fff036a1c4c3bf40e98b9603a419b85911a0222ec42489b70c390cde0ac90b701d2172c33186b506d60cdc66b436b86d60d6485b85cb02b2187462f866317b51ad689980e88c3b21245f940e98b96319c85b81590c5a194c50081d511fe03a42c8861d0c3e15cc3318ad10b463fb428786b481d3194c0ea833f01d123fe47f90b68d6b2ef434c865b24261ffc4008bd50d6a1efc3ae8551188e4512500c11f02b103a632d80e9242526de9448635136d1ad635a910514012ede7bc8bb71c7d341616b82b306392e3628586a91e5a2e32680c61d1de6126a633c5bb18cd335e0908cb186d60d6436f4c6782b2498c85b4c37a7ca2bf25f9cf4f240d06ae14281aa96770acc59d4be785d6487a5eccbd912ed2c2689993cb122527a616080aa82b3194c0ac800d05ae48e2102c4f728ad05660068653128a0564371820522f105665f385ad02b22c244f4868697cf194c5f982d9247200345f9894517cd2fce0068bf305ae194c91c4bf382b218dc991918925112fbe329917897d309fc16941598ca6056416b800c840b298c102466995422a4c54183450cd12f7e07082308acb1aa42b249bb952612f453e49b7950e12f455d49b19a0234124c6c67b0461262e3288623053e01724b1c98d136e26ec666896292c3262c4d88961199a26b25eec6a509f52f6e2c5903697a712dc907495f8baa175c4af4bbf8c6649c494487f712ce24ec2ea895e92cf259c2ec89a49287250c9c94a3b9476173c51b494985b650e223ccd4108f1250e8a089428af70084011857a927b25241e1893c8d2710b43494bb79ef239240f18e5e9757198c8fd4219843251149e94b81a0ae46425bed11f01851d063e0874116951a1e343939296d717cc5b1c4510b812d6e0d893088fdf1a7417687ee8d0f1a1c9444b4f83622c2a136c26d17192d361a58bda968b0bb41778d7525492d06072845e90a3214489c41e183c21a3a59fd18b0d1d2cbe29b821e948b42b4204492192422912253c4eb094d2c9e2fc8b0a928315a42ce46878c6a18dc4a044418d0e0b7c2204a4597be17645224b1f8c4e409257dc4f926c124be57d8e26867b188419e4491a25e24ba241c7eb09223bbc3e684828d0f2dac16e8b1e852718ec343829310352c96801900120252c6e58d8399074a3a3a58dce9b073a427a428cb1b164a2fea424c8511fba2122592c34506922f7258dc34706922f1a588c1f310ad13ee33284fa9617189c98348a7810a01fc76388a6942319b4332805d1eda28423c2c78510892c1e1cb8fae95f72bec76d49c782ca460c370452ba21e51c40138dd68a4f14ac2939122934f07947f74903934e271a1c9c90307260e5c1d09082920741fc73b839b20f523e647c8a270972240a57fccbf0e292bf62ba8590872739e41c98e7c95f70e941cd8ed4937326e457d46f7a0a61bda57dd06323ae39c257ccaf9226e39140f38f9295f33f2c8308f7c95df39147db839b1f612bb64a3843321c12a9e8c681e507423eb2524c05106e528e61b6845c942b163c22e4063846e018a3c2ca1503ce1e1250acff51f1e408a031c0d103ce09ac97880629423104465049ff9c7e390c1c98e3c93d73fec8c847b790761cac1c987b68027004c4f591811cdd26e64dc8e6f073239aa4dcc39d23a10cf630f833c934f269c1e189b88def1bdc82c49eba29e0e4c7344947818248b2494c6271b991bde738839720c504ce37b8132924f18a43f587cd069216042ff8eee91ff2edc6e745298a522eaa451c6650a0245fa36fcd4114711aae48684f31221171e3e481f7146a501c2e3469b88a60f3468c46959bfe15dc5bb44a78dbe490c1e884a68d03192c34a400d801a05fa15fc5210d5611cc47f400d801a0afc2e5c6530e5d)))) (q (q (ReplayFast.packedGroup 6 0x10421edc2f321590e9e1a4834716790d7e00b802306e6103a1a8c0831b2d0abe80882ae84e7005400642418a1a02641af41ef9c4605820a3d34d284e2a82087c46f133102e623685350f59005605c80150482194c625913305ae043c42686a716e231cc03689e8821f044ca1b40b9802a18bc12082d70a1a2eaa00ac241002a02e416b850d0d3a0cd479e8b9504e648743c3810e8173005434e824105ae194c0f7831d0582051c90e80b9012604dc908421f8a6a40ea0f7c015028e09e456880b8828f005434e82410a1a0b5c087c3350d1d005612080150136143478c82751c12336c7f440158482005435390ca802b005412086a7219a134c0bd821f05ae143405f86531256051c1ed810f0afa06fc4218b710b6a1ad40378351074e383c01490e7126e0dcc33e84090bde07ba1d3c2d70a1a1a9c19a810f074e2be2269c2d704821a9c00a80bf0ca6051c1ed810f194e09bc28683350afa16d41d3927f0052439c1b985ef08110e9e2d585ef0afd0cd630892c0802b0b5c12086530a1a24ac353814707b6043c2be81bf10862dc4269918b1bd60bfc12985f30b6a471421b86b5066a005430e86070b560de41a883a714ce3c7431b8a1d1aa10e9e31992710ffa1dd41d38349114626da1a8c98706a24a7a30ec67d1c3a46547cf4015824e06fc18081930c3a342c00a919b130d134e16b810f0d4e143465390d7088e16d48e283350e5215fc269927f00520dcc22e44d389a64c722bfd10f18c60682269c61100ba10bc2d543db85ae0b0418b831d02ee37aa0a3c2410d4e24ac421850d05ae194c2be8a1f0afe0f6c0c98dbd0d4e064c16b810f024e06fc4218b710602134c6539257028e058c4c18783002915fe2be87130bae28ec2598a2489a71a9c1868b6a828f06fc3538843194e435c1249257028d0f6e9e686550fee1f2450b83db06a1051e0a385c087b715f43658f3b0afe509c34343518f561e643a4898712c6258427884d3127625920a3c4470d4e43341e78c4503260d440a3860f07b5287e5b886a705ae0b0418b831d128e09c466f47138afa4f347208712821f043ca1b4a079b5612ec2608aa0802b34d46af8d0b18ea00cc00a45238a4637da495c49f0481165601492c487a725a4915815a8483194c2be86a707a605145008f2f04ea329c17682ef048209d4353859517264de21e9c6a70ca615f41e9814514021fec13a8989194e097c67291f905810f4e0a281ad07a627c493883f9943a1fda1e9ca07028a06b42be82d70a0e44c478188cd010e4a9421b833507a628743fb8fb3160a24ac1fc4a1d8f92285e8c8817e87a718cc93887f70f9205fc1e98f63151d281e2be8a01837e05122bfc6370c4e175c32a89d513ae15fc3fb49bf8bae2d3a4ddc451254926de3298a1f1442281c19b49a586922f4a402cddd100a1f1a340c2db0d01259e34c85f292b3073456149238696123a490c625124617e479948a7a1762a52443c57d137d15e63318b72835715e40d548758d4e2e8a237c46f17a105be123816e8e8f035c594416b864605aa318c2d9198517d61a98dca8a470e5c6f2420582c203d412f4145828a498c04b81450d3a194c10282751e361e0465382ef05da1654120cb450c8e1702102c523012e05142fa86311086194c32491a525ce0b042879133143205fc1028bbd16b625ec4be8977048225e2318c0970ca6051429185f5108628648d282c122662ef4248c491272517d60a285d98d3a3ff2291c70f02890d7631793bc84db07cc5c0420593b2274c5ce89d483df31d46cf81e91a6905160f78145012e2b244c38a9d040a2b045ce8aab22661a9c13a86e300163fc49538265050108160f7809715922a7444381450d52141c0bf8523123a08145c78aab06ba18c430c888b066209b45c682e7175d0816940820526da0d2c55545238d522b242fa8aab06964db4291928085032bfc3924205a5020d720f7c145040a49c43fb87c90ffa18cc16a8275050205fc51a81ef162e176c2ec85b507a62a3c7b18a7c87a751bc6868a7e866f45145d441efa4e21fdc0fb87c90ffa0b5435382750dc6262458b81ef0bb6339c2f98437066e2a4c5488a97175216d44dd4337a8de0f0c54085b5156108160a282051c120a7c6724205812e2a5404b8337157242ec1024337812e1d1c52f42819c120b6c56b4145812e05141408921130e2a7478e8337158213dc5939288866f0a0419b8a9d13c6261c0a283d32102247443a902d151921d61a384c3265a10dc77c43d3930e2aac4f18a9d06962e747b48ac10f9e1e7c1e984bb11160acc48e43d389f20d2c4ac8b9a85030a040a2887507a6175c93887f70c4a247c453495fa4e223b649d87f687a70514140887524e21fdc3e483d311da25da1e9d2710fee1f244af902d07a625d24afc875123f49c43fb88ff8f9223b67f0817e90eb49c43fc862513a6175443a8f5f13b121d64e992710fee1f2481689d107a751bc0bf4281866e051404b828107a626922ecca9706962a921e9d2710fee1f242eb81b1136e497c49d85b523750a0693887f70f9218cc4e989d50baa2e6c14084bb0a4623d20a2c09715920cdc04b88ed13b6259c2ec88ff152a21d4285862f24e21fdc3a4945709e62abc236814507a6199416b90d7276e05fc54482db053207cc34a82d1027e3b8247fca95040a2ae2476c0971432) (q (ReplayFast.packedGroup 6 0x87c5798535037623bc8e18931059b4d7492f4009859a00242dc8782801324c40dd820710e205fc8c887c70fa21f6c00442cd866a05fc16687f7100207dc00442cda372196a004c7510eba46240dd814703e6131c17583e10cce50e416d8305060e0b34168825902ca180414185c90b9a10841308008866b06ec175825d066a20043ae84d392920c1219ac653028e4cac32d84d323850bae579821fa3122cb40a382d70376081c10f8b3d0d4e441c0df82d31a3e0acc5038d3485a706ec10388710a661b2a10fc6a7165a005410f82eb028e06ec329866505ae0b4c90192051652333491785b50fea2c946aa42d38c5a432210fc2eb028e06ec1038b2d158a498c421801524062ca431b827f03e635bc34e821f0fde1d2481d82d30a6e04fc5be42eb967a051c16b84ed0d4e0cd486685e1168a223429a82eb164d223627681470bc22cb40dd801524062234902827f0cae2c9c3fb8b2905b61d245e54b458d4e43340a38b2d24e21fdc3fa81f7216605fc57f91c2967b051c33284ed06fd2cb63c19189028e19944f649a9a3e226a2594cc1d09ea2fe2593d115165e435a4d6c9c109ea26b2498cab90a6713d455141bb83764622269c11f257e07520ddc9310f0614cc0dd809b12020b6427682731f922ca459381ad06ee032c0a3866509a60f3e1e7826f1a392ca608f8a06964f199c77e4b1785b249c416f87f710021d243ae8ba1060a095c09f8eed1fd106ee0dd8901157106ee27a81ba96232fec27a8c1e96130bc406144798b62000a0ddc901154506e60dc81bb08f124c6315869f161224c4276900d0cca051a498d10712612c2616c8532960b19946dd4aff89da199c77f8e5a95ef34cc4774af394da13d453842ef85de3e824e3c9c70df524062dc890095e34b748ab4aef8136002a54cc46315312bae16f821895af141c16b800b22623c0a51cc0cf195124e60bf90291271279e51c82ca933f16e4165499b8c7a18e4596496b9fde40fc0f38e9891fb00c467d48d389be23f23b4d43d01150f9603d8cb683b307641f28e33073238d21f2c39b073a3dba0eccf651c5e0e947b3411ba0e639d41cd9066817b44c40de40a5803a00a4508899b017a029402e83e50e6e3e7c56b8594814b1c5433786650c2e1844331866b003a009c01483c1221e046c4ca87b7129e17bc05288d30b5615bc2cc83190ed102f633286630cd64a9c0ee8e0f24fe076439185930ade0174392896b017a01ec1e08fb9239a234c2f9899508a6016429e816f119d266e00e8a110cc62b5c4f385b313362bcc57b8af10bb6234a4cdc01d142200a40ee8715150e198c0e6899b133e176c17188e49423198c8ae806f016a038c8b78a1095af19bc33685b914151876329861c958b0b5c31686630d3a432230ec61d24612936285843a9477176c2e78804946f06b40a24a2985c63a724dcc627150923ce5778fa7074a0e6471f46ed9c6e3e341ce8f928d6b16e48bc469585be29a22fac6a7032515de0dd81b9005510e602c807d083a48021f6c23703c6476a07ac16102ba03d476243d18d96060c1c1d24714e50aae3518ca683af0eec35f406b84e6193c035418b80a601342fb410f8b5617b4953804a80d7479c285821100d619bc31782730926043c2be810d022616d46f383711a4a1a54195818a833738e44ba418b855616aa035cd63092618bc13981110ca615f4087818b058a066c43e806b02260cfc28585b5193a0dc419589b9170624848e78f6a80d70444089806b00e202bc2fa419b8b6a2ec20c5c113028a3cbc0df85950386066c1f692a50b6a075c2d59379158a063a087c62f021e19942368f851e9e0d9c006818b16ee0f44896418b821e3d3c7c2800d08da0d9c0908576821f043c2b38d250a1635342078439067e0b6483586b51931043e285857d0b2611ac087845303160e0c89686ed0106103c19f8f2f1c0228a2376c3670c5e2ddc1394383a60a043a0c5c45106ce1154037844707c217bc469872503160f0449f919521ce47344ca872b0dda0c7c212803b11e60e0a0c5c05d1bea026c0df818a821f11ac1b3850b0afa10341398a37021d24e649c8974946f18bc43e81d7146e443c2d54a3780ba49a48c581bf0355103603f8085081928a683586b512412896014801d2605288e2cc8a4c929b13cc4a64a218c524d024c7c1b1131d287e17b805c8c9b0e2432691508a2f128c28b480d882a0f8c4064a1d9cb2403c1cb900a8433097410c49e9a4823b4a4e2c26517be01ca4e1c0b3196526de1ea9128935f0f044f548e19622238223dc06b08f645a415845758aea06e42c849998a2644d48d649978c56198c34b90ce932711b4332862f26fe4ea24c1c62914fd25965398183122924b6496871086d342b4208435786ae0da462f47438c4e1d0a4b1cc0109ea309a4b0c9c309ea26ba2e1cced24d20cfc1e085c2927306c44e8493785b238ea2ffceef0bfe3262495c2d517cd228e4c984f5132d21c62be86cb09ea4ce4299484d92f606c44eb44838c4e0d24241481fa84a23d2157c317055d0d8e2858113203a126a18bc11306c6126a174c2d705d20c5a3fec349151d1eb631384f916991e0e49c8abe8e532d5427a8b688e273ea47d5839b13fd1ad643884ef10dd195648784f51225187658484c1278d15fe40f89c48a6b2b0427a8aaa89a717c4206440981c6) (ReplayFast.packedGroup 6 0x3cfc0548fd1072a00ec1f98fd50a36391c5bc85591fb100ee01d808900020ab4163c51b1c8d02a679f803b022214fc04480a907c2022c36c8707031205a417a40a99e7e00ec088853f01120004163808b0da61b643af8707031202a40b481671fb23f3421990970a863f4c42283c6858f0fbc9888fd2855b2b4c0638c3c82230b1c088839101120c6c75983bd0bde391c7e282ad10050c6e1638d471a920d02183c42521e10bd62548fd885d708cc06142c79faa3f5c17580010a36391c7ea8f3f05ea3f641638fcf02220e4416983071d650b4e06b8089005e2b4c36486cd0daa1c1c0458e250d820f8416943079c8e0bd47ec8fd71faa02240a58f0d02ca144438384a9161e3f4217acfd71faa0444000851b1c8e3cfc1c885cb19d10b1e7eb8001058e3f6479f851b16f2391a163c33f0222000428d82c6843f22b445a84b3116504460888f4124623f5a053c5c10bde029a09ac24d2291044604481351faa3f5c10f82f5060e04444994307826a3f541758fd685eb00041cf83a51f9e391c028806e843f0e447eb81351faa11f4044800108d6087c7e88ae31ac6486c7238b0f0f4e1314175c54f1e7d087e1d68d62826b000409a821f1f9e0bac7e9832305ea063c67a8fd91fa211f40448fd7072a3cc479f42f5843e0bac7e983911f9e0c8c23e808904220554759803b07de0d343b0876723621b446888ad31fa20ecc72342eb826a10a410f84db144a0f5a10fc3b7026a00043ee8fd11fae125402880891a8e352461589c323aa3f4c64e8ed11d660bac0378e46826b00046a38d4907c2087c23781351fa210ac8cc840306b6014424983651d66440c63982d9192201bc7ba80891c8e17bc7e28e39042b084c4d84135a3323f5c044840307f63acc7e982f5026a085217ace4705d70e74192841d1f8e2b4a10fc5090cea087a044c0891e7d0ab6103820b04263eec5f68f74843f351c6a48c9c818b033486e808a81630fcc76c4089855a391c0008fd70256146c7724005982a1b3438389c8800302247ea800108363f6a000cfd705d6391c79f812f01123f542a78cfb1fb600147eb80c51d663cfc0448fd50a9e03747e28001016203643c791fd09520df47e840c59e7e0bac723802f1fae000405880891faa153c60a812f0d921b3436a87070d823c3417a8fcf018a0f841f4821e85eb0bac7238fd7005e02c460a86c90daa02242f38fd485d70bac7e884a900010bae06d8eb31fae00040448fd505d63f3c17a83e107d23b0c7e942f581123f5420b8f3f1fae02c44da878f0f1a47f436a8cd901b63acc062c0c501150bae79f80db1d6602247ea83f316ea26d2169cf0d043f3c547e940a78b1e38e2000c00101123f547ec854b1e7d00067ec80011fa2029c7598fdb1e7e016405880891faa087c405878f0f160b4c3d985e30a390b4e05891fd0701087e79f807701123f540588746814f00047e88fd901123f5420c80b1018a111479f805901123f5420c80b10f1e1e2c8fe821f249e1c9a000c001014e3acc10fc0dd01f5029e7ec8001014e391c07080fb843e3f12053c0fb1fa6029c0448fd5083202c406282d30d8e1b443d98795182d0b4e79f802f01620b4a07dc0891faa106405880fb0f1e48cc10f8fc501ba03847598f3f1c8e00bc169cc151fad087e11d8fda81f702c40448fd5018a10fc1f48eb301ba28f47e2400181123f547ec841901f63acc06d821f1c8e3cfc0448fd50162031400082ad825e3f5a000c0550f1e1e2c91987270002019210fc0b101123f54062844481f73cfc7ec816900ee02247ea84190162031410f8779051a1e2c263843f07c20fa407d421f8162022402a8e47076a157445740b181123f5405a8d471a920e447eb839f07323f3c7e8832b043e02c425285a2843f02247ea82199fae0e640a3c4a91fa102c60448fd51fae0e7c7e783a51c8e011c1cc8fd1065602bc62f8f3f0a9e02d468185a701c2157405883131f9a0c6c22040fba1c63f4a058c0b1016602bc62f82f481133f6c7eb80c501ca038c06f8eb31e7e03ec7e78e47005e0e8c60a81470d921b547e280b30bd202247dd82071cad06ee26f8ab2828f086436440fb81ca3f1411d80e31c8e015406f8eb3005e01dc79f80c51a8e35240a38fd1084a3f5c1ce8c150d8e1b248d88adf0ef21b547e6816902ca3f6478681bb01f6038c057821f238e1944154851715b9087e07d80af0956128c1be831f0ea9086636a8fc503770ab47ba41478952038c7238f3f1fae04bc0728fc50476015406f8eb300ee03147ec8549084e05a465440f18d2e19049698c7d0d1d002600482eb037605fc0f98f4304ba051c2dc80f0828f0024145821f001a2582078c009037605fc8ec874b0f96199c498856b05a6160a004c8eb0012051c183917901e2086410f81bb1852258c194927109ea200419a8b528653087c0dd8c2912c62bdc5b34219843e06ec10c918711ee481210cc21f03760864194863324e24d4c4008c25066b1d744774329843e0b7c394421983760ca40f982188653087c0dd863324e24d4c40091e11849086610f81bb0cce1ca458881b1043103c60dd84c7043e15fc4b088a305be49c46b391cb1de21fdc4008545084e05a43a4875d107220dc93689c127ea07cc19486ff209e03c40a143078b6616e41698307135226ac2bf821f11460b7c51d89ac860f))) (q (ReplayFast.packedGroup 6 0x28c75980c907de384c95640a387224572020c0271fa601f47eb808b1f9a059c12380491c8e010406b80c9018a3f52020c0271fa601f40b382470092391c191803b1dca122401e808924024ab464a86ef0ec64854380834d07c20fbc759804108e2081c1a78ccf1f8a003c74482691f75012602a83a3019e45f4024408b9fae3f640138fd3000205ec045842d1c2a3eec0518fcf064604b472380550746033c02486c724661d7c7ed83e5101205942638ab31e1904b67ed803b01463f640bd8001011610b470a812d1df6314a096c0271fa63eec2e28fcf00763b940008d471a923f141de88df1eea06546fe81f10e5a3acc2cb8c8307c2019422f40a381160b1c7ec8fd7014603661ce8146814700ec77280311fb205ec000808b085a38547dd8fd7182a1b2436a80a31d6617a4058c5ef1f89028e36485af0d8e489401d8ee5006205ec000842d1c2a3eec0138fd30112068c1038fdb04d2003c082408b9fae00ec77280891faa153c04588fd1c8d022e0238eb31fae3f542a780d71fb2009c7e9803b1dca08640588fd101463f3c1f1808b01b1028e1dd80a281b30f8c62040a3808e028a058c00100fe3f6c0bd80271fa610cc05880c31c2a08cc1268fbb1f8a03643c9816b0f723f3c2f2832b075e1b6a058c027000205ec70a8844814745747594065a44e11c2013c03b025a3acc0328041026a009c7e783ff075e02c2013c135066610bc0138f0d01463f640b6803b1dca03ac0968eb31fae022466786eb07be050c26383d707fa3f547828f3e826b028c7ec8fd71fa200ec77280271e1a03ac0968eb301120bd418d8fce80cb028c7ec83c11c8e01940678f3e8147028c7e78f3f00763b947eb80271e1a03ac0448ccf0dde05947828fd502f204d2051c12d06363aca013c02703763f62045c7630f1e26d2013c0271faa3f5c04485471e7e05a406b81890e161e540518fcf0116202a051c0d70a8e02240b481890e161e541cf880a804f04b475980271fb20ff42148fd71e7e0f642a4803b1dca022418f832d06663f3c7e88489072a028a013c3fd09be05d4469802722a904b679f822f1fb204b40dd8f0c825b3cfc1178fd900763b940238fd701d605940bc81350dde42a40968fcf0e0643548db9088826b1c1409a422f8782099c01d8ee5006e3f5c04480011a8e03240b485490d72011c0c483e106121c147e791fd1ab23f441d9822e84cf391c0638064845f10bc871845f14ee2f72062ccd31d6501967eb8fd300763b947238031011201941178fd480cb3f5c01d8ee51c8e00c4044800108520314133845f0722019436391b1076e00047eb8fcf1ab23cac7e8426780763b94018808907c20ff41fd8eb31f9e0e8c15640c59c8e031429f8fd700763b9401880891f9e0e8c2448f08823300ec7728031011210a42158fd31c523f42062ce47018a3dd404480010bde114c7e28e391fb6034411d8bf10d9e1cf490682671d66081c76f40c5876e00ec00080530b1e113422980c506da379c38490af093103367ba82131f8a17bc02340c58802117c281836c81630cb48fa90e281170e641838fd0808f3f54066803b1dca00dc0448fd7008e3f3c1cf84890bce02c436b80111c15011e7eb8fd5019a00ec77280370002046419583291fa60fa420a808b018a1b741c883a50f2a391c2218047238a151c2648fd8865304641958fd71faa00ec772803701120c1c1948fd90a8e10640628cfb07c2391c8718047075e47d2194c4a902333f5c7ea803b1dca00dc7e88399082e03141f48fd3065a3cfc20b803b1dca00dc1cc80c507d23f4c1f080cd0112153c08c87910e0e062436081691e1a234c7ec431b8076479c01d831b009a0ffc19685bb06e90c6e8f38db0860f0e44000831b20ea0c1a18dc391065a10bc6e3803b00020ca487184d906363f5422f85ad1f2e0db218dc437072200ec18d8d7b008e0dba194c39100020fec83a831a860f391c183839106520fec18d43299b8e438c60c85ad06d90c1e1c880011fae0e947ea90d507f6137c4098cf4825b00ec77280eb01123f5c0968ccf1c8e0c247e741358002475421483071f8a32d409a430780763b9407581650dfa050c2638fdb011203540c48fd721aa3f3c01d8ee501d6022466785490dd63f648d884a9060e3f42184c32d008e0ee48fb412d80763b940b290b51faa033c674812d1fb23f3c25490d51fa2131c1ce8c0485eb3564a028cce85a70f841f4836f009a3aca088d02124c22032024c035182900ee6a48d47022200ec759800100920b4c01d8eb30222054c6a38d491b690b4e913809c858f457c723403b822214fc01d8fcf058e391c79f83091faa0bd4063808915a60b4c36690ed1fb10c261948f0d029a3cfc1638e4700763f3c02881111fae0204063853f011200041a083091fa20e7456986c90d9a1b54383818919d2059c7ec8fcd085a150c6298fbb0bd23f12184c507075649e45058308868300bc0638d471a920f8404585590db23f643838ce886533cfc1638e47005e031c01d8fcf00a2021c08885070a7e022409f86c102ba1c14381867524661b54569808b07c226447eb839d1fa2437c2d6830886373f5472382f5874a3f5a163c0010a3500ee01d80c91e7d00ee7eb800100760b1c78681110a7e02241d18ad30d9a1c1c3608f3e8153438c257403b822200046a38d49029a) (q (ReplayFast.packedGroup 6 0x245213fc9130147243427b857d014609b648a808b0b66246a08cc9150116246c2df890b121e13e487d408b8ca6022a054c5d523921f2c313882d19e62442051d0fb122d022e054891d0116245c38782730c9e05fc312891301461fdc32b865b0bf612f4503890b1b36312c95f850f121a431c48840a38146113c0bf40a381461c3c48940a99236022c48b8633026a16d448583490231022e0bf891b01522424045891d04d3176c611408b8c6a04d404580b1121a0d2c4f9890e8153246c13980a924c62472054c91b26561fdc0fb817f0ad6173c31a90c3035a02a42ed89350b9102a648d8633015223d2133cbf51bb2463a117c5db124a20749774219a0c63d34735905f025e0862112c5b90e5d086649e895683e3174ca2b411ba0de046c54541ab929628520cec17f0bb62b520cac1f315d5063e989893f031b15cc2c8412d95362b540968ab4830f194459541719e7625c20b6cf45159105ae5bd8d1e82bf207c48a4147931e2c8a0a1c47101e904d69b6817e825b25340bf40d98162247406c85db122e16cc48d86331ec60466035890e81b319e43378675219e0462066c17f122a173c058891d0bb618e406680d908a604b448d917b0fbe3d8c28783c116ba243a096c0b1123a199408885cf0c4e1a7c6dd812d0f921f046ee86551fe2207a096c5db0c722064342850f08e60b64271881f135d03663328915022202c448e85db01b21fdc938891b08e636ec16c881f13d60f048ad40cd922a05fc2b680b1123a176c1c886391222033406c87d50fee166c938837912361a7c2f9906f16363a7c1cd90a6819b173c31380b1123a114c48984ef0a264fb2058c827016203ec066411991ea207c13641118a1213fc282890f12222a64489410785e2406485640fb85e21a642f983db21b5033605880cd123609cc48a85ad01f6245c48388e70582073400083d5062503ee066800d1235033648388270b66245c05888e7136e073400080cd057503663e485c72052142448740cda3da44a443a84470f0d02c60588907019a16cc894891711ce26dc0e68001061a0aea066c0b1120e246c13989150b5a239c92b82c1122e03160e680008163095c34c8b7f0162498c86d89131236242416d9209097a281c625890a81632dfc48982570c96209c2dc92632252028c48a890905b60bcc1828757127623d45688d1c815305fc9a988e6814714fc00489f309de244429f8009014605fc48d8f851212019447a88e7103e0892051c0a301522b149318273122902a627789110a7e0024317866308da3a341b384ed001a02a448a8b31011618d448b81ab094d02a62778911104e14fc00483651a02264c6bc40a3921a1aac27b90f71225022e32b87f703ee05fc2b585cf11ea2f140bf800d26da195c3fb88f5127613b419f882707820fac486808985e250e41798a4480cb16e448a404d88c6057a023c339015101066f189c4807b42ac92b822880770974170910c804f0e8c1d28f8b21be3e42003c5d303e609fc51440058c6a266a000cf3f0112001c0b480411faa035c2a581890e0a019400380411faa011c759803d1f9e000404583e1009a0274002850f004e3f4c01d832b05a6142c5ae8ab31ad5022e02080071faa152c06b80271fa6107c0b48089088651340c4406580823f547e8806507323f5a032c0271fa60c948fe804121223f52024c19d051100f60028041008e3acc0038fd50a96009c7e9808902221962002c00700823f542a580d7004e3f4c20f803b1dca0e440028fcf007a0c8c1f1843f0f1e1d8c61c8fd6800b01247e883910082001c7ea854b02d200ec77283af1fae00147234049872201040038fd502d2009c7e98089064a3f5c848876f0e0e1442020c0271fa601047e7800700763b947eb80a31e1a01242638ab2809301047e780071fae00ec77284890a92022405887a300920e4426240499fae02c43d1803b1dca009c7e9800700823f3c03e841f02d2022c0248e470912152419180890002351c6a48519098a1ed41ca8d2b1fa20f141f083ef00c902c60138fd3000e1ecc28c4065831e019475940a381d6133485491e519f9022e2f780fa8083457c72380411e1a02040b88fd7019e01540138fd3000e107c0b4807d011200042a4811905d628e2020ce47019e00ec7728055004e3f4c003841f02d201f404484cd05f633f437f83df08ce1c040c3825b016100160188004800f009c7e9800708423f6a003cfdb01163f340b38fd7004e3f4c03e803b1dca091c0038fcf00823acc01b80c9008e028c16380550189028e7eb8fd90146036472340a380823acc023803b1dca03240458fcd048e059c7ec80271fa601f42548fd100b24ab436a88df019a28c2020c0071f9e3f640008d471a9201041c882191faa10b40d18403014501060458fcd048e059c7eb80271fa601f401d8ee50082391c02a8031019e03168be8c148083001c7e7808b1f9a091c7eb8fd90002351c6a484a91fa201640208fd5085a068c20183b901470b642ac845e8083059c0138fd300fa0224657400781163f3412381671fae009c7e9807d00763b94044833f091201247238041000e01647e880c51d66028c08383e31faa361c1d988a8820f009c7e9832300763b9401e8089069a1d941478106818b0fbc0c64041804e3f4c03e8fd701163f340b382470092391c01d8ee50082) (ReplayFast.packedGroup 6 0x17bc155409f8b7e16cc052809f071e02d405f8ee705721d6c1d940718b6616fc05286430eb601c4576838e80e33b9c18685bf0b660eec31585b90c863b9c15c86a30eb605045c2812508ee03f4544912100e2188a0a0c2d7061a05046dd43bb8eb63b9c32182d705721a8c5c291a3024a11dc2578f07080a17ca1d9cb15234604947bb8156813f027c95240a58c863b9c15c875b0c5602948a98474813b1a8c31589ed0a1a064c86680719dce1d6c30882d7057214ac1e9805c808f164c16b8ee705721d6c05183bb0b7e0f1c08c804713da0ee41eb81cd097e2952023cee705720f1c08c85bf0b72164c1dd86a30c861d6c3158a4d06da3a8403883db013a4be415585ef032603cc8d18cf7017e011c1c783b308ba3a4474983e314f9027677382b90b260eec2dc86a30b7e29341e38ea100e20f6c08c836d1dce0ae42c9875b0556382413c85ef162a055c04e8019003a049467b80bf071e0ecc22e90331d250f6e77382b9061a2be43fd82f880e316fc35182d71dce0ae413282ad205612040388c9b0a020064a4843d78cda120444d43c79dce3cb45af8527078e25a415543c58c860f12022c231008a21ea1e3c2d71dce0ae43ad8507162a056a1e2cd6308d651641d6839e87771d6c1ea925705550ee638a80a114210ed63fd8e228767427485385991fdd0ebe061868f049a17ca1d5d19d1cdd0e7e2359150870348745b740f1a2520934078437f8efa39721bac25d00c2060c0f6871f25290dbe0b484270df10d6e568901916110b3616693d2832b174c0ca434f89de144c9f5434d8b9e515a1a0c4bf09722a8219ccd7b0ce6304201dc63b00750cce3328af0865313e4491431389e60c4a184c0bf061107ee25f81fa817313fc05c432391760022181c333085e4acc40740bd8c1219bc336866b12a202f41138e1d02e6199494981c312020c0a18fc1c9154d0c6e313901a862b0b6448243138ba20fd2184c0c1235d0c1e1c888f885f702bc5b842f58572222a179c4b51ada0d2ca1f42ada0de329a0a0c665014a0502147c5cf09950a2604d8ad68503520458e426d819a03a408c8abf051e049c4be814714ba00541608ab90b5a2aec0e68288828f046455f80e9028e0a041368ab8850316ec074811924c6000a0a3c5ad02322afc147812701d2498c56092710fee1f24319897d019a09d416a8ab9028e05fc4dd9191150606b47b192a500161b8c4e2855b23de4a9c140428f9226046455f80e9051e0bcc00a82fa851f046455f80e9051e16ec1568ab8851f244c1478119157e2aec31a82f301d2005455c8119157e03a435380cd05aa282c28581590c3a358433442f3819a03a413a86a71a090a3e1478ab912020332147c119157e0ab4074411981d204642d985bf019a03a416a81270eb60bcc020828e85e7495485586e2851f033407485b30b7e2a0c4be80610eb62aec52e81cd024e1a9c38a8e4f1fe23a82144c31507aa0002134c2b5125501363cc87ab009903a60bf828915060a3c55f82f31526174413480e9154109a61348abb05ea0bee2d68ab885eb0a3c55f826900d62aea179c28f157e0a240bf826915762a0c06689010c3a2ae40358009242e2a82147c2690b662aea144c2690b6a2aea134c28f05122afc5608a7104d205fa147c289158216fc54185b9157205fc2ed828f16ae3a0c40c87c9239228d454982eb867e4662147ca83001224a45504289819a0a3c4cb828f0b7205fc549828f15720a245509167155a24dc066428f957e189431a82890012195c3fb828f152605fc2e887c085a717447ab428f957e18d432b87f70f921a64066866312020b64867809b1572032c11881ad142d0a264f980cc823349cc48940cd819a2aec08c85b3157d033608c8abf0b7205fc55c89d903e615f408c8abf12fa1b2c92f887f17021f1c53885db0e7e2b04066926314b904664ec81190ba605fa08cc2891576046416984ed051e198c1448abb0c6a276432b88010eba0dfc538800d28720b6c9e9897c85a70a248a08aba855f0a24156c26d00290a3e4ec8653051e0a2455d91790233046455c428f8bae45e455c42898b5a2ae41448a5d0c6e27642eb928900d60022144c5ad157227644be86cb0512498c538825d0e6a05fa144c5ad12fa276455c891f158109b655d826d04ff173c0bf426da67e06b4329814715de15f43654147a4c62a4c0bf856b0baa2afc5608a3725190466365933e822311ac1574073a1d601cc35f8408819b503440a40b1828e27ba054c7430fed028e03280b1121a028c48a80650116246c2d985bf122e02a448540a3921a089448984f70b72246c2dd890b21621fe4312817f0ba21f12032c0a3051e09fc032828f1216022c48d857d0b66033448b40a38146243414485b904da046448b40d9a5be4722051c0d9121a0a3c05140d999a2245408880d902fd0a2648d828904ff246c001808b12290446284822508a624540458ed31235028e1f080a3122608943528503122a022c21d891a81470f8448580a30d6a245206cc28f121609fc04580d9123604442358b611b821afc44d41118116246c48580d91226243c54c8111160a244213fc28f12160ab448d85b90b66245448b82d3019a09fa169c49f051e242c156891b0b66245c2dc869f121a0464163c50308750ab604584bd122a0894489428f8b7e246c144c08b0b76))))) (q (q (q (ReplayFast.packedGroup 6 0x413473383a5193a412a06dc06d01b6057207ad133003e11ac33286110a56320402e40c5a266142c4f98053003e11ac31786431af6011c8a8812d0c360bdc181805c8057479c086913300a6007c062802b04ee20a415d80ab0bda3fc2015d1e702960b641188113021a0204056802b045a031400f8df901ea1a7c029850b1416165207acff106660172062c9890d4e09d4836409585b22b4407a405380a6007c8cf4053812a014c7ce40ada57208c204acd6306c216fc97f8c4b012a02b44f9810e815b3674899801f021a09bc0924095803e0032038c83d018a224a029d133003e198c62586650cda08449d2805d128e1844235861b0c2e3b5c3268d03073d007e2358095003e44cc0388c4b1ac60d4c056866507ba01740298651024206ac14f847a815b007c31781571ac619442358d7e80e3055c0dc850b00e218bc328801f08d643e40ab937d038501c6899801f00e202b400f913308d619b40ab8de3015604447c3829d1eda1272088c0710c2e19442d540ad8c2e194405a8e4b01560a8c2d540718cda11ac1c5849708d6007c336937d02ae0dc423586172266025432882d91dae048403881aa803f44cc0ab80950ca211ac31780ad022227cc00f4111804201fc2bd92190c45007e056801f1ac60d4c235831723ce043408881410ca218bc01581171dc606941628bad0155045e235801f062e358c1a991e7021a00ac0888c4b0ca218bc0cd8fed02460e1c9888117035234747e1419b803e312c6b18ec308d60c5c1a991e7021a00ac0888141012a19443178123022e06a43288b2b25363f0a08bc1ab00ba429428d41118c5e045c328801f012a11ac0568157206e15ec08881a90dc5045e04a865108d6185c3368ed7092e04343c0851b035502b600f8c4b012a1944235862f1b36048405686170cca3b5ca04898b00ba066c8b4851a815b007c235862f10fa04440ab88d4803f007c0a0828b05b211ac056866d093a045c0de82310d7a12b20dec28b022e43ac2564117840e0c0413a822904624a9c87587150e221c941f68237197e48a488540ad837a0254235862f1bfe0b6400f8157022e02b411481c11412126a0e0c2d90bda31ca08bc1bd012a40dc2d2846b0c5e21f40a087370ca2045c15841bd82ae06e60a085c0803f0b647a48157012a1944235862f0242358c028801f03561db41b8802b035238020d5c66503360cb46eb419b81560be402e418b8e2627fc1d08b0682af447428582d9141605066b18095025a19ac30b86651822050404d87e2828311ac31793a5131504b616c850b1b75046e00e86b4812b02546b141179c120b12087c12d1599025630d82d9021e025424a8dba821f045c1428287023601fc015861b19620d4c195861f0ca20b647f8810f0b81046e14282d90bee163c14282d90bee070c08bc28505b2062a07acd1d0461025614d8338803f43ac5ef806c803b025456880132762373c009901905e22b442c78315002602542c78097012a004c2dc801f0cc618b42c5949919624aa45f18c0b067e007434c85bb0c9641e455f8a8b0bd607043108fed0a1e2aa425883e70ef610f45e740138b72007c08d8121003a2b4404a81410b76047c6f182f10b5a045c07a901902ae004a0a0c64b0c5a385c6bb8ca1055206e2009c01f0b76004c04a85ad0cc605040cd8577140a06ac0048942835711ac24d81130dbd066e2b9948c82af0a7c86b82c48283004c545411b85e2007c2d6811701ea007404a901915a21a642dd80970b2216e42b983d90282373c68085f315c2047c09082f903aa046c0008013043241645d383211f3505063258ad10b22187c2dc82f10b5a045c80c90d71655045e0ed916b15f903d607a943881fb373c12f40f5803e025400e85bb01ea0d6c07280e30c96047c09082f90d32198c316868d0946188c37b858d033503d61ad80df01ca1a6432586630c5a188430f82870b223ff483c8fb9067a1d540ab401d803e0d6c2d68ad10d3216ec32586630c5a3a041c78029003a15cc2de8591037a0b6407a8615014903d634c801f0b5a16ec568838f0052007474085730b2206f405fd01925d1025600f835b0b5a40641788ad10d3216ec85680bf1d020e3c6e38029003a15cc2058591012a06f205fc01f06b6024c2dc801f05e24064856835b15a21a642dd864b0cc618b45628b99229a22fc19f83650b1e162c1ab83c1001252644e58d4522aa118470b896705b6095c570868d02ae143c08180bf01ea123c55440f58f2e1ea42688ab4817f002405f848f0f421e7c3ae87ff0cb60c1459c40bf80122a8453f88f3097a4e4c904892f042e27da00fc01f017e16e42dd88bd0012198c918939325d63c3a05fc5b91105007e00f85b90b5a02fc441401f8d32212416c801f21ca11a200fc84905b23efc12b80af002e16ec037807f004217dc78d8ad108be008c00f86990c9616342d6858f21d21a3c16d8117053206ac45a889724120d7410f40bf86464a2431a8878814b17bc8bb409f8ad226fa038c50d205602740388744813b099407a407184ca49d4188815c808f1a8c77382b9008e028c3ad862b05ae02744bb83c7023201c42d985b90b7e2604526897f12ea0f5c4bc836d0ad20bcc955897b0a023272038c0a3097e12d44ba83c512f1011e2d980471dce0ae435185b90b7e0274526836d00e20ab404f8a8708ba) (q (ReplayFast.packedGroup 6 0x4cac400875d188e03ea084c273162616d46078bc3136503be2dd8a8081db0e4400140c9a60a0f6201bc037041e084c6b440379a2e082c68d4011913231dc1078f88801f04a403a812502d2032478586cd0e0e062436486d523d213dc6748f810e1a16bc36391bd09ba00dc39d9233020a0424008800f01de03b4314807b14423bbc57d86c30fb20fbc0db81410222082c12c8d8b208e108c28a812d052a0a4431e81d0825b46f40e7812c828305a439d91bd00aa1ac485f823f0846145416e81f30efe04b609685a10bf2167a096c571272618fc862412580ea05a478586c90daa47a47c085af006e1cec9198055084e0dbc8c2824702230c143ae807b0211040660d89bd039a2c6201cc42d007103fe23190bc8167080410180b3277501f628284530ac901ee314820c809b01342e187bb1a7901e6991939280ef174c877407580ea01e43fb86570c6a21dc2d6807b00ea01e43fb807d0cae17e493880770202237410e883e80f701d403c87f700f6196c93880ff02222164387884f0982047c41241118222040603a80790fee195c31a88770e1e04042da82ca822301d403c87f700f6195c31a88770cb649c400f88c5096e16d445b40ff80ea01e43fb927101fe221403a80790fee195c31a88770b6201d403c87f700f6044432d81570e1e22ac25988b082231c3c080c07500f21fdc32d84bd096e47fc8998aa081ff01d403c87f70cae18d443b927110b21c3c2d8884f2162211a03dc0790fee01d47d9885a80f31d2403e807900f6363c64282d1110a252442d40fd8ca611e2060c225003901f6060807510ba03f403e885d00ea49c49318884818301f4060807481fb005403e88910c6e195c03a40c18b5a4cac43b407d90ba01f43fb81f710e6343c0bf407d8fee0304316822524c61fdc0a386a70f5601e403e888509aa064c43640c18e9201e403d8be910b501d64408111024a217407e80c100ea03fc03c807b02020adc4428d8f05be1d243ab8305182604b412e884f03062092096c8392276208a080c07900fa01dc6db8ec902023c7a07ec075018203f417b8a1f00f201f403b812d112a0b747748f271d9e1d340a781510fc21a7c8bf88dd1a1e238a096c075018203f417b8a1f00f201f403b82df1e4e3b3c080c14f02a236ea07ec07900fa229444f888905c649443a787510f5e208426a913d186a2272060c85d02820304287807900f6066c60640c180f603f408080c100ee3afc0a88d830351040608080c1034a054409681a9829e36ea0d2c0c101fa050431c807500ee01ec0d28eb905ee06a49158eb6834b1a0c03c807b16b221720a0c075110903f606080ff0c56494c0a084e10c863a32060c0ff01fa080410180c100523a5a07ec07900f63c5c03d807900ea03fc03b80fd113e236c42788d71b1e174c3a687310b721b2c10d40fd80f201ec56580ff191603f4789419b8c7204062d9887681fb152c7804075a5a644a408080ff01fa066c56593c30c82198c315807502f614c49e2909b21ea024c5d9904483371a5c3208b3e820303f40dd92d281fb1a5c33180ff0c5603f408080ff0d2e190403c807d00f62cfc7884101829e054433e40fda25201dc03e807b1d7634bc0fe802501f903fe49b819b01fe2acc69740ff81fe066c5658937156503fe07f893725a604046a9814101fe4b4c0cd807900ee3a9c7548ea30d062212080c93725b903fe0bc8937033606aca0486430c5601f403b807b194a3aec697915501fe04040128623034a14f434b8b90834b01dc03e807b1d7603042199193034a21da0d5c9970a7a10c421688be835301dc03d82b71d6d06963b881db1d69066e0cd8cd5034a140480641a5834a1a5c0cd8cd5013606a47f8800910ce21b403c807d19c6189c3d793a110c106a62dc8872834b221416c8e3b0336335434f8ff10012026c0d481a5035622e44618629100e17542dc88ca8357217403c807d09aa1ec43a8807b1b1d06a603c807d00f6227c4638aa1224e363a0d2c07900f648bc0d2889d1b1e23420d2d22f0f5201e403e807b0c06135a0cdc151033504962838125033704b48064141a5ba4bf48aa412da3063352092c11110ba210403b822510e616cc43b8569043a20ca088c047110102260928089024204440358acf05d64e72092c12102220224092826d025a2f8427b88ed226651044aa412d80d60442092c111227e4e72090c6330bae4a240928121040e044415792710fee07dc0bf84ef14a201ac558412582423e1408841218222048493887f70fea07dc859895f01d213bc537846d02fe2bfc0358a74824318cc32b87f52166175c944826d022f445c2a091728223002404485d704da515c8b28aaa811309b42eb81170cb61fdc40087c90e9207dc3ae812109da002427b811100d6022454b8ddd067644cc52b80a31292421a044c27302fe285c51a833f01120f04673820909a502262078088822309b4277811114de05fc0f98ecb19cd048608b88ed0cb5045e08b87f704da13040519133001224ea08bc26d0982028c2be84bd05964cac89981138b6a2c32088c01504da044432d87f7127615e4004411189822c04051410f8c5e07546de40f585ce2b9a06dc1fb0f7a4722062c32b270900ae015850b05b2056c23582d900a6142c899802b06c6036c07a80c513e6007c3178f9d0586003454582f7090e) (ReplayFast.packedGroup 6 0x17bc6a58cf11aca356c123816782ce01d20edc62d12fd0706315862d037e0b0462e8d1f00022dec0f2801512fd0406316862b0b8218b406581db037e047c23f82791912045412b86770c5636040808b7b1a260fc469a9035050104062f786771b0218b406581bf024e18bc00a81c1041a040459086ca820318b46898cef0a9e0402106c62d0c5e356c5908100838318b40df8e111b7a34d46af8c751c3e034c20d830d02e207940b68033048a07041728dd283b7047c08a80cb04ae17bc0ed405180a2316a0efcc5118d2166463d41db8c5a18ac31781bf057a43cc0008db91a3e2dec0b8803303ca0e0c8848091090a446c0b641158496077c0ed801b004a0a8c3178197023e04520fdc09b0cca1a6a0e6c1cd03f62a1a026c513009907ee2d981fa839b083c1018219039a083c31c820d03f616e44dc8a8502fe173c10f8ce50439087e0fd85b913720ad410ec69522b1073652a817f039a083c4ba822f14d107362c9821905b200f44ba820f03f618ac351819302fe295454081cd07722cd48678983129a29f210cc1fb0b7208345428975013e274210bc2d7166a142c2408710841b0834107c1fb133e2a32106c1fb008e25d40fd8a690b722a1434a82030c7208163338e83100a443440d81e30fae2502101c5db02fd07ee54581fb04062a1413980ed0fee1f240fb8a170a5e05fc3198a35040a29fc0ab828f127108165dd80ec840708940fdc203150a07ec5458a85017e000a101ca8b0c4a09cc07687f9040609fc3e24203951602244e880091516007c13941fd905602420fdc0c10005046e13980090921024605f80c1012103f625b80fc8123046c16c8fc905e20b64048411b8c4a1c3c00480ed0fee1f040608be481230d6c568901904ee024430283148223285c53940bf80f20032008c89900223ab4760407980f207e405f4079817e2b1405f8225017e030405f869d0cc62cd42d685bb0012044413684bd00f104460048a050d0d02fe34e82ef017e28042ec80bf0236498c088411b85ae447c0498d08817f192495280bf03f6051408d926303f902fe34e8693017e329a0fec2ed061246cc9bc878683f717646d3907d1be10566113814482ab0b5c1028f1882370b5c7e440ff8d3a1a3c43a8786817f23544474071a2362962009c6b503f201c42c78225017e004c00640bf8d6a1a6448085b90b7608940e28159151605fc54d923115522ad42e880fe814f29940e6898480e3240403840978d3202fa038c071044a046a038c5b903f20af411285ad0b76029c038809720ee457475240a79dc6077c92b8b6d1465025e03880970b7616e42d6822502aa000414080a7107a000c34c86f10129029e0008acd039a029c57a8b03087a0eaa0aac071012e16ec2dc85ad044a000414082d92472000c0488a0b222636c40aa8501238e07ec568845e83f7398c71681e5133a240c83440718b7607ec2d685b9012e2b342ba81dd03f2164415e80710c26089400180910d321a443468cf50a720eba0fdc57520a107e635a8f1b0cc609d43538a6313e632242dd92eb194e4de439b91b3186d07164f9801c831b0b64020401da082089400e800d0b72220c0e281f906b206320fcc64908d6089400e85ad0b762b441c791e7226645420e2c46b0c92198c31690f9102207e40e2849a83f3013c33193a883d703b43fb81d18c4a1f02089cc4b140103f625e8aa081db03b424f81d103d603f4938811301da089432d82bf00d64d7c0fc8b8917720c6c5cb41f9896e2f2460188871c0907ae07e80ed044a196c9388a850986047c4a941d18b6a044e9ea80fd8e1e03b6329811303a203b408981d10cae18d493881eb022603f40e841eb8b762ed20e8c1d1003e196c32b863524e207ac25e81f90b6a292c0448c2c83f32a140448a0e83d730840448a3e83a3196c32b863524e2194c9ec85b517fd044e0e8826d003a196c32b863524e212cc25e8113172d074632d826d098244cc05141cf8962249a03ac07518ad070e03a8ca882df01d40b741c180ea411a0dec075051906e603a91dc836f01d435741ab80ea1ba20d4c0752559069603a9200833701d4935418980ea474a0bbc2250b8100f692a803c82af3e94077c3470ff903962d98ab080b703942d9884d00b6095c072867f01de1a5c55889d70bae37743e8872112f607ac52d81ed00c2054687280a280b7011c072867f01de15f42d98a6f13ae06fc4268d7312f61f4412e872100b607b2013c0271e49053e34b86410cc618ac1c0405b80b63e4c01386ec8283374493b40e5932e0392094c9e90cf60102022d15d0089039607286970c82198c2be8ad105b23f246dd80e7824a0ebc68e8091008a039a092c17703f1039633f80ef0c8215f44f980a50e2e04940948c08814b0e440528c2b0a5a4b4a052c3910e1e04b406f80e5015e1a5c93990e505b2025405280ad225237e482d4129872204a2096ccf525a504a615b8ad105b21c3c22f8b4101be08c43fd83b513bd049655b86410213011c47840ef956e03bc08482cb0b7e2ad2084c5bb133e2e7a077ca8101de16ec084411190863222084c11110de0422088cb01002a2aba084d2630ca6469a077c0ef150204242dd8aae82132a442ea857d0212353c32b92890fee1aec3e489f300d635ca084ca910baa10d494485b51c4103be07782cb10de29bc2da81091562))) (q (ReplayFast.packedGroup 6 0xe4402f80750066019c6ca8d290096327a012c02f004200d400d839100be18b433c92af037e4aec103802d009e00945748cbc807b00bc02f8671007900ce00d8101005e0e4402f8d991aae34b465182370066012e1098eb0806b0084017805f0ce200d401ec3b70be500d60178063003631b41c88c65006a04040638c7a806b018c634805f18b218b433c92af037e30fc95d8207011a0fbc02786d718861d8c6208c74804b017c06b8d9e8043003c0ba8081005e018c00d85b50722017c338862b0c5e17cc1db845b0072095401080911b920bb461890f3057a00d40658d890002081c5744021805e017c33885f308ae003c216801b072214f42638021005200946b48d851a7e00de2128a22804b00bc02f86710be60edc00d80251bbe36647068e071aae079c4f2402980c637dc66489691b5d009602f86710be600bc1db801b07220c94688876b0ee634ac36888091b4a37b46b2803517ed008600d806318d231b462a8c7b03be17141e5401b80c600bc1c8800f022a10b422d8457003631a4010802502ea38c468a853d18da31542638c7b07923442012c02f022a11440129313005216d406981dc804b0084031801b18d2017c62c802f022a115c007842d072219dc3048c6d0d5a1074192816302f60df46308c4923fa08e406a84388037006c010c0d3005e045430386710de216d40f08021166e35d200dc0d3005e0454228845708b6003c21680630722017c33b86070cf219c4315860d02f2345485182530b6a0774025803d003600946d99471006e049c6538803057a325a070c62d0c56121c13987e481a7017c33c802f0b6a3b8c0258229022a115c08f82a31b7a034c0654063821e00ba028c2bd1b5100be00784a900a200bc0e680e1073a0e9403184531be503860178115028608d4621813718b9014680b802f98ea003c25481cd0c5a18bc017805080c70734316862f00a30db4028402f839a01446fb862d0c5e19dc1af81cd07360f84007805f1c22367c22983fb080603447038cab005e018c76684c70ed22d92031c00f085a181c07f81072211003e303860d001e12ba028c52307460e746ed400f8cee19c42af80e1022a04bc090800f00a204f421580630c5a18ac3f64063839a18ac317838f0b2616a403183a303aa08d409b8cc680c7034402a862b1bca357c70f803502de374c14f82c1057a049c1808062801f04f4090812f022a18b4317836d0806437c1958a4926b6059c80b8cab1996003c68540e18242073408a805f0c5a18bc6cf80e106da114c80b41678b52040209ece1b00be368409081cd025e0454316862f07460e746f48dfb06da100c2158d071ae20f842298cad1a6e04040b341218c0e1834257810f87620452028c11500a20ec40904051839a04bc33b862d0ce218ac3178dbd0abe0e8c1ce810f1b5a36bc028813c82cf0d0410a412f822a04bc63a814380be316433c862b0c5e08d462180f3282a388c61f8231189a084c110830708ae0732097cc5d026e43fa090c6070c1a12ba08ec05f1a96079c6c6411580be19c42f941018202045462681e71a2504560f48e4c8203017c62c8d1b03ca350a025c05f0c5a19e40cc804a806f017c01b8c93190e082464740e180be31641d18d9081af08d4660408381063692063cc6518d231341908c508107017c6c88d951a360c846a1407580be03440638c92807f01d4632803f1899012e02581be80eb00d40198d2680bf035c02f860b25c6038403a808301ae048c08f805f0cee18b4338862b0c5e0e341c484a9039a09d42af81bf0bde448c0ea8d351ef620c455e831f1abd0386041811f00be19dc338862b0c5e03841c484a920de157c0ea8c7481c3035c02f860b25c5035e04182a301ae049c03a862b01c2222c08740e18b6a017a06bc083023e028a065c62d0c5606fc0b5408380ea017c30580cb04e209e423f8c890b6a17bc06b80e125c60e3404180c281c301d418681cd0c5a06fc02f862f24fe155c2d4801b00520dcc0c5839302e20b8c0b640d780be16d40e680750c5a032c0df862b0c5e347c5bd8015154612dc6de407580ea032c627862b057a18b431781bf1a3e2dec1c181710122518c0b682e11b5101d662786070c1e18ac03a824d04962caa03ac0cb029209ec570811f0c5a06fc315807481a718bc503405f80be038406586770cf218bc2f786bd0a36065c09c83270822050a041c6790c56047409182c1061d017e080805f0c56032c31681bf00eb064486c82c502be33e40978dbc80bf032c316862b04f206fc02f807919122dec04188e11a2d017e31581010c5a032c0df805f01462dec6268cef025e34d202fc0cb022a18ac31681bf04ae28041f0805f189a344c1f88d1f00aa1704069830d1a760e446778d23048a059a02fc0cb022a04040e0862d0c5e05b402f942900be032c316810102be045425d8075019618b40af84bb051604540918d5f019618b450081e501ae45ec2878d190242256a06bc1e5006609148ed871b237a1dcc36386770c5a18ac2f785c1081a0e448918eab149e0e1c6f940758c5a032c50083e10c5601d202fc0cb0c5a04040af8a0107c218ac08a862f154612ec02f807598a2317402b830d0bde17046248c6118e231ec1c880d72336090c03a405f819618b4080815f0c5e2a8c25d8a0107c2045402a8dbd061a076c030805f03ca) (q (ReplayFast.packedGroup 6 0x1fe405e4035806a40b431981cd068e04d201ac9d310be2a5c16f932b267e4e741668d670156472c77881b3035e05f40c08457084e176c2f181cd006a06a41a18283036d01ee07b807b14d62a7416f80ad12ed01ee087807b14da46ac1a581cd1b4616d453a407b81fe1d643ae87f900f603b45998a58821f2aac1a584f9124103fe08780ff28ae13e44ea410f8afa00b422b810185be02aa07fc0ed28ae1fdc3fa84f90f9242cc43282df22e649b46118d670156109c130825902d2115c0cd81cd0f724724a3785e481ef17542eb89d30bae09cc07687f52166141c3528453139e278c2b09172817b0cfc4169267004902b693888010eba4f4c4e940aba8ae472c2769460804f1b9408c8047096229b42dc8aa30b661b940558009037e0e447b885d704ba228438e87570042311c01340ab8d9612c45018aa2808b2b441c886970cc627cc16c8fc900b634744cb8045014a279a034d2cb04d9016603282d70cd6198c332866d004a016413a8377045201a46828319063a251c66d91191942056c09d87e880d3016416b82750462099416b82750cd61c9405589c70541016633682d7017a19ac02c81270cda1994331806505ae0c046828319128e45b40aa91190136088c65080690df6271c3928715119e20bc914924900ae3a540e3406980b20b5c33583191a0a0c748b88cdc80b3016428f866d0cca19ac16b831904ca055202cc0ab0cca0b5c18081f900d215bc02e910f01ee01640e680ad129e154c3db40ad81ee0b5c33680ad1876058207bc66d05ae02f611380bd02b901661e0899500b2199410387250472473407b8ca12812104c267818881ef19b43328c4b01363fa497e81ee80d30c344e3923d0e49019613a8baf01fe0194023806921263cb4910842d08b203da07fc06504ea011c0348baf21263cb49c88459089203de07a82c080cb141c03482d70902019413a83d3175d019628380ab00c901a6354850705ae0bd484088cd03f20a2407b8851005a0acc59d82e902b201a207bc1f9119a4204144836d01062b5c8ae872a81d31a9c02d40e38d4e038a072c46309ea0612071c2d9011903867f08fb51795035e4f1898714ce29ec63c8ace81a7034c06b80e104123ea41ce8fac81c3401c1ce8a1c81af034c1d18397143a08247d840d381ae034c1048e59072a395206bce3d0412394a069ce3f072a3912068c45d077e0732007c00f22a5032e0078192818f003c5ee40b3801e2eaa047c00f2415023600791068117003c7914083801e489a040c00f1b6901e600782a680eb003c76e406f801e433a034c00f1c39019e00780f680cb003c8184063801e17c202fc00f1939016e007867c80a3003c311404f98d609b2025c00f0ca20a6c311402d805a003201ec00f0be900b60e6801514be00b403c8ac924e21fdc3a4803d13b633340bf403d801e1a9c03c8015159249c43fc82d504ea13ec01292590c4a2a54453882c805b01e456492710fee1d2413684bd00f22b240bf802d199a276a016c00f05ae1a9c13a8337220e0096016804714de00b401e80248087051c00484b1091500f6007803d005a016c55b8a5b12f6010c32285bf00ca073403082df0096275c16c9227008205fc2b785b31c3207d2025c0210e3e23ba021c97b005a016c55b817f0086275c4268194808705fc01685bf0056073454f8009125100f64bd802d00b62adc01e803f845e05fa01ec0e5005900be25f81cc805b00b455a8ab7012227cc0e2882b005d00b655a803d001a2ad4016803f011205fc07687f70f9228d419f9191040e07dc0f8905507820fac1528042807f19fc35a8aae805b00fc016817f156a03b43fa90b3007a2abc5378901044a359c8b98a9101d215242e89116807f00b40bf8ab501da1fdc0fb87c90c6600f41478a35067e00fc5488a6f1a1a527454f91bf01d100fe0bf85cf01462ad431980ed0fee07dc3e4802d051e00f40f5803f12ba42049c6403f956a07ac0bf80ed10021d743fa90b31ace49b46119173022e05a411d80d50bbe21ac0e1402d807a27e40bf8ab501da1fd4859867f1ace308c8b985db145e00fc2a4911708f200b201fcab51456089401f8a2c8087284c0d889a2807b2ad401e804b0b26010c2be804f16c64a92027c03d009615a455a8079156e18cc0a28bcd26a1012e0258ab5007a005407687f703ee1f2403c8ab70c662ac403582750d4e2a7c682808b171e2a44147817e80972ad401e8043802a00fe07687f70f92213450b403d956a01e48bc8aae8073120c0e640378692073201ac8010eba1fdc3a48c1324da023c82740338a1e1a02017c9d701122aba016c667069a4e2a014c34b0b0e0ca2012c5b9155d00860d88c6e80371d4c0d580570521003e007811501c60ef4007915d00de010c7b0400f8042003c33b86790c56006c14f941f0581006e02f8c5d1b1200bc010801b072200a46e2803700010086010801b0c1e18ac012818700a1009602f80211b1a006c6a5823718c2034408e802f072218b4317830104d61ce49198bf70dce01a40188d23024e0ed466240219c2e181c00d860f0c560084595805f0cf219c418c40218cf2017c338831901c1003e00781bb004200bc01e8063077d00860178021007a009401f801b020200d4007808100c60e4402f845b08a200e4119802d0166081c7588082805b006c0808063005e) (ReplayFast.packedGroup 6 0xb62d98fe5053e0af2011c5b50d323ff456880230b5a16cc97f800b00221c3c05f8fe5039a095c16d81411a3a448c06580ef21fa0d1c02c4023839a004438780170046021405780bb08be13ac01285b30b5a02dc0bf80bd00160dc421e8e2a80231a64331806f1fca0044126807f0d3200b4185814914823ff4698401180fe3f940a0870f0d32198c2f9844708aa16cc2d68e15001605fc2e7856b002231cc1168009009f03bc58540118d3216cc2d6800b028217cc0bf856b0b6a1c3c33d8011215a02dc1af8f2f01223d3c1a8802500fa13bc4df40118d3216cc0a085f3088e3f9422a8e1500fe16d417682f1057a013c0e98011045601a2027c6990b660bc47f282ed057a094c0a085f3088e115470a85ad00fe0b640df80111c72013a03fcfe502821a6403f85b30fe602cc07d85f3215a0ff4176825304a20af40bf8785007902ce03f8fe524ee093406e853a815704fc6ae40a9887a073202cd0d30155001603280590d4e01bc00292a5086e00ac0fc80cd01c600940e6800b02fe28d43e787890f3e0c4c0599423015100160bf85b501ee09d4952844b08b603d4089800503f2002c16a8111168e1f5408741139e363222088c0fd01ed03d678d80f51c11043e053894081ff16d407b400b80162b1a053c00b014d02c600580b081fb002c0ce40f780162b32077c00b16f503b60058ada819b002c42840cb8016286a063c00b090d030e00590a0817f002c60540bd8016230205cc00b110502de00588d88167002c5e340ad80162a6a055c00b169102a60058bd68137002c53c409980162992049c00b15510246005883c8113002c513407d8016215a03dc00b15a901a600589e0809f002c4b6403d8016261201ac2d7005b1434059401580160304617400d98961702005c03d0d6a002c00a80651402005416b800b00ca00b400686a5007a114c0408d190a1e0f3404c808923960b6c5d787a500ba09248888a430e460b243704015801a002c01e8035009e020c0fd8015001a00b44538015004a03b43fc8625105a2a52027c01501da20043ae8069159100b600a8035007a002c3328083005a0b5c56484c7001a03b4400875d0fea42cc29f8015009e49b46118c1322e623bc12d8263084e05a442981bc80d3013c47789da809f0054539402d818e002a006c00b005a06d4006400b801600b40a3800b005a03b43fa90b30fee01ec01e807d009e022400a8b1714e5013e3128093009e1f02005c07b007a0054034826d0122312c04d8df10a1a114400584110206003419f80ed0fee1e649e88b51162e2ff2048c26d00d200f40a2800d01da1fd4859804f01da1fdc31280930f81013e00a8667009d01a603d803d00d2051c01e807b00d201f407687f705b2189404880250a0202dc02980090f82024c04d845104824aec1e788be81270054453409181da1fdc0d684ef0f92005431287c1012212cc0158b5117f22ff458b8bc0812302246ea811081130054564407d802a1a9c0158275019634140a3802511f60cdc564406985b2005400686a704ea032c012831915920b6c034407b80f6002403e8be503d501f65f2811a80f701ec0168113001901ee31280ed0ff209b403d8f85004a2f94635407b81da1fdc13687f5216600f403d8c4b039a12f45f28015007a29cc00a9117159101ee00a862514321f04027c4f72702045c5a1403d807a07f4136403d812227cc01e8be50122013c05f82f101da1fdc3fc864b002a189463587c1004a23242368b2f017204041b380c306aa317c04991751ce60f042b389db017e03b43fb81f7178a05fa027c0bf01da1fdc00a862514321f0427b8a94807b007404840358ca600d401e81c522f100f600a897e806b00544bf809117dd005601a802b002900d6139803d01da1fdc3cc807b039a013c01289a5006a1fe43129095151d013e03d81cd006a03bc3298015006a0b64063807d154201ec0e680fd011a1404332857d01da1fdc027836d039a17b402f85c1046240bc84c87f3087a3a1c0f489a080fb01ec0e680ed0fee1f24814817e80f72334004803504fe515c04889f0807b06b401e404f8f9216242ea8a8e807b0fe4076403584e603b43fb81f70f9200540bf8a170b9e15ac35b401582fe00f40128035002a03b42e787f90c4a013c01a801501da1fdc3e49191035a01f40a2403d807a00d2035c4e3004900d62be8be500d602ac03d86250f82002405680f708a600d203dc089015603dc0fb87c9006a05fc51a833f054a0f0482a406b8ca601ac03d8c4b015205dc04440a980f602a422980ad81ee02b44f140a981ee09cc07687f5216602ac2be89cf13c62f940e88117019901ee07b827301da1fd485980ab015202f403d40f781561f242be86250122142c07b8f4f01fe286443187c081ff01fc0118d4d2602022419f8a3510a903de2be827301ee02ac5f285290112024403587c901fe0cfc9b3835a8203142c059846d09fa2cbc0a9836881ff28d452340f784e603b43fc80ab0afa189450c80f70e8620b4012852504d903de2be8a19012201ac05587c9152e463c4e9833f237e022205ec0890c4a278c1b580cd022e1f02056c0f70202273a055c7f701da09ca054c1fd006901ee139808913f603b405489f4806b03dc312807b226601ac05180ad006a273c53580ab14e902b63128a9d13c62b3c055d32b273a)))) (q (q (ReplayFast.packedGroup 6 0x7c899805880df0b5c0bc806f006a03a2037cd7b021a02ac0378f19015e15e403940af803e44cc05a8edf00b3312c02c40ab85ae007c8df812316be488402581a300de057202cc6a701de06fc10b4029801a01a403d84f9002a1f143cd87eb0f9a201c91782250052002c283817f01860fdc9a282d107820162053c00b002a1fac3e686c50bf21602014c22500160b7c04d801901de00a204bc017012d029600b800a812f00542868045015a025c1e1817e812f141c000800b0c4e13b440387a90a16024c03d8feb04d9020625080d080d709b48f5809280cb0264170809a80c700d40404059827e016200cc1030a0e0b5c0ad806502161aa4031806b0032017c910401982ea455c00c81a70be501ae796852680c7141c08182d702b6019408592c3034e322c00c806b00c6468402e406b8a0e4b0c081810b00ca069c00c8c8b05ae056c5d7817300de01aa04ac00d01dd024601580ee811b0034034809b00f60cd43e8406b808601aa044c3a9039902161bd81cc80ff0e640e6407d873a0732030c061039901e625c81cc80eb12c40e64073898e14f2037c4c722a90096272802480b3139c012404f89d20092025c521004901162808024808711cc01240358cca0092014c5d5005100ce35082c6805b10a4064402380020bea00bc00122f100462788998801b005c0bf80fd01ee003400a86b525fe1fac3e686b5001600ac04985b520520732006c0110cca00340124017800a026c03d801704da0b7c4728082802f005c012800501361ad497f807b002a0b7c1a7401782fe1994002809b0d6a4bfc005807b002a0b7c00887c1100e41748ac8819245e0f0400b4011840e020c0088008802f1a2c2fe850f01560b3a006c4f1001900560bf85d30ba2173c03480ad1202002a009c0010d690046015806880070004001400d8056024a000c00d00020bc4008801308ca44a496980170bb9004e0168301002a000417880110e32259a008c0150002004c00686410b72004434c86631432143401181070af6103c87286611df603e40254023802a00342dc8013143216fc008869900463a046e381a08047003400a85b9000206fc2df81cd0c8200b4387869911e61b2c33082b702be060c0ec4015801a16e42df81cd05b2198c34c806f002a02947e4900d0c822b440734015801a16e416c801515a23f2404b8000802b27cc0068663201a1a6403782d90b7e16e438785ef025a037c894898d19fe1fec711863080270004387826d002600342df85b9005a004434c8663002a01bc4f98aa321ca07340518a8f01b62a9200ac00d0b7200544bf800d0d32004c2dc801515464394285802d0b7e073418089db0146259494a87590de64e7c7424015802a189c0168013001a16fc0e686990046275428590e50146060c25f8ad900c2274c0398e34804700b400685bf039a1a640d8837502a10056313802d00260bc400685bf039a004434c897912b6260441a90e50146060c25f8ad912ee041c00a802509de21a40198816802b198c00693f108da04048ad833f02fe0f048c78dc320a9004e00685bf039a005425886990e1e16e4331801300de0b6471d802508c611f400481cf217a2a5200ac70f04d9004e00685bf039a1c3c01685b908fa002413681cf0c521a6400e89db266e0542006c0110e1e03dc00080130182002c2b4800d08fa0024027800100260052006c0230002004c060800b002200d42eb800d011100d60098001018203bc00880f700020304387800b004615a4585800d0011008e00080130182032c05680010026030400880f70e1e002c2b480ef0045004e4f980930d32198c03780130016004407b87ad015900b6016809b24c60002016c02d006a09a40004035805a27cc331869900de16fc0e68035074e0b64046802514da118c008870f000229d453580d9008500d62dc8a72805b00442dc85bf00020bc43ad802d1c2e0b6c1c181bf040227f45398ddd0f8e1f443ed873312e6273c0bf81f301c2283439a8f7f043609f412b829d010e3cd40a7859900b100b60088a74804f29ac54b8a5718f2274a00ec03d0b7225fa007c347039900060008641021200042df81cd004e33cc32085b900221a643318ef5136e00b4092868d001e011409c8ab3003a01d42f58372803b16e40df801d06fe44a48c580d312b5009e01380010c8211ac57188f0801f003c264402d804e03c40004027808e000200ec02715f10006008869900020f542b14001803a004407b80a7000200d415e401d815a00443878699005a16ec75e8079005a004c2dd81cd0d3200743248b3f002203dc0498345014e03b47de858f1ee501e600880f7005a004c00e81ad128a07742dd81cd0d32192459f817f0e1e09b405380ed012610f47e08919031e373c012402d802203dc00592ff0baa00b4077800500f200f404c8741013500b600585d5002203dc2b4870f004709b427b8b0a80231a6400885ad004616cc00580ef1ffa05fc012856b23221f1c3ed80ad01da0b4a011c0230b660012011c0110d32008c2d6802d0b6601e42f992770e1e16d467a80df015e002c0a0817f261206b404a40798e1e1a643318ff1001100b601685b3017101667c18eaf04163e32016c5b5005a008c0088fe524ee1c3c34c80590be6270c2ee40598b6606fc0118fe524ee191c331803d1c7216942d484a300f1) (q (ReplayFast.packedGroup 6 0xbc2eb80550b121f4439087cf0eee1f1c3e9857d037e18e4101859b1ff216741bc80310392002c051806100f200b40f6843704ae3eb40eb8018808300040098007007205fc01e800f009200dc51a87c70fa615ac00a804300a23fe4018800b0082028c8378052808b483c01ac0350089010600580070146012c01c803d0092003c01b806100f20b64020889b1d0e016c1c2836d080e2632029c06100f23a7a027c81d17e9006e00a82031586080c4c0804f00c609fc313863b040601941708047100e4dec36288170e7e08ec06a842702d2006c2f2930903c60a42023c67f09da011c029856f0142003c50840658406010a031c203009e2604021820313ba32e447f875680bf06c44ee404f84060054530400b809e002a022c04500a5009e6f8926919da0cb45244023804630cc0194019804e006457c402792d62edc03e8d92802f005c013405d802e035a001c1290005016600b896480ab005c9234053a01a000a028c017052d013e15b800280971a7c0014049802e29b2023c01705ed010e00b8a74807b005c4b94039802e29ca019c01714f500c600b8a52805f005c4e7402592b2297a006c003001600cc00682b7014600bc00b8025006229b416f908a8063000c019800d0b7e000c00582b7014612d401881831edd00c600b80a312e6018474c82651bc641bc0c68edb1f6e40fc10989ce801b009400680330a7e00e4011867f00163bdc7ac908d02f2422c09580a3027239f402a80cf0062010c794816501d600f408280730dd61bbc2098433086246c40d29083211e42142f190488087422c2548e31210638a4842403d81d625bc67e40398a1e008c1274025802e002c33f829f05ed003600180170cfe002c01c800d0d66028a008c00f00e9003600b800b024e0aec019853f001200bc081800f001a29b44bc818300c200f2006c03300720b6c29f8009005e040c00880450092010c012850f0aa200344744039806600e4023802f801e00ba023c0170072040c019853f0012011c28980110aa229b43e181832201011e01c804700920114019908b002e3cdc093941d1ede060c02582d902a6273c3f38edb1f6e0b2410990151cc207fa025c0f3282d012600b8127008a002c019814d0296027411e8e991f6e3dbc0c189730546269a023c0170072049c15d800a8073028c001800b056e00cc011908b007225e42df80748073000c00b800b00660adc011908b1eba143c09d8e7d1076011c7d1803903d201d40388a6c808f000c32f865d033e019c02480510102163c04790d1037d00f60998554807339f40018fa303d207948138fdf0b6e495a019cae504d900b603c8037011100ae2eb85fe8053000c04f85b914bd008e00b82df28f9006603f8bb6802f011c00140158b66000a007c5bf000500363dd85fb0919002e7a08002800b17540024003800e000a002c00f163d000e000800d0006002400592a9002a01ec049826d0fe21ebc3df800501320acc035801708c6144c1f380e5067e301c056401780060b5c00b4005801a09b40498003000a01a4000807b1fc605fa00bc035008a03a2006c003044a00140df80ef0032003465d808a801b000c28382d7044a001400581bf01de48846c086890e22017a005c001000600140059179037d002e0018005007a00a400480690046005c005809f01fe0032011c003000a008a014c0030002089404a8d21011500360498015246200e2001c09b00060004006806900f64aa400a80090f821d5c01640038126026c00192a9000201ec16f8029015a114c01584f100963462016c8ef007900ae000807b05be1a941128b87014d00a6000807b044a13e4014850f014d000e04d809300020cfc954801500f6003416f8069000600ac27c8beb007900ae05280ad012e1144208808700020034034807b05be00f49e994451fcd000e01b80030015008e00980ee803f13c40318008800f00ac01981bf2266007c01186a7000e3e5c30c91a2800f00b400f82c1005a008c0028033000e03bc79c8033005a0014077800b02fe4c242a6826c8047007c01682c30066000406382f701223e52003c023009e00b40198007003e11ac015913306ce000422a806d00a6212c16180c705ee03bc7ca405380021c442f78053125a15ba011c04f000e007c02c89c318560004032850b05ae008c17f91d500ba017a032c04f00b2001c61589c30002007c17e802d006600ac89980a30586031c7a583d11f290166027802d003e46fc41580590056068c03d806500d244cc16182f70bde323202cd133005a007c5c5404fa26600b400f82c1009d014e05882e300f5013e7cc802b005a03bc019c007005a000a003c5bb000e007c8cf4007805a03dc0168053001615a4000801f02fe0264034807b01fa001a016c01f0c8644cc084401f803e16e400f80030b76007e2858059003e16fc019401f805a007c4ed8059023e05fc0f9804714e609b44b2897f252a1d5c0fb80010b662b2403b8ac28067127c019402d805a15ac0bf402d80b216fc34f843b04220d54023801f00de44cc6bd902b067e040c235826d014600bc44d8c73029a09b40df8be502fe160474587cf09de1bd40278131005a15341e88fb680df01643289279093e16fc198405980b2007c6b1833f000205fc00580ef19c2023401e40599ac635ec235806f1fda01641d680c480b3) (ReplayFast.packedGroup 4 0x400780311555007e0038001002a00145678569001e2aac01b801900c2028c0058a67003e16140f48cea803f000400a8005159e003c03080a30016299c00c80178f8e1cfc5a5400d800e003c0008005155600dc00a801913c60174010800b00c2028a002c007001e005400c80170016028c030800d000a2754552801f24bd001600a800d0032003c00b800b0146018401b802113ba15a431c82030046160433382df000a3a0a011c019065e1f1a010cf69003f37bc010400d800e003c00a800d154a008c8dd82d9003d008e00380291549003600c82df0c72080c011862704fe4562002c007001e18e42b4820310361f5c2cd80850b3a072c02b88210eba20643e480170016028c00c8f5124da00140c1817d0302078c13681b90b0a003422981568047080c31c801905be081200bc001002e00bc0118046805f001c2be801b0032003c00a802f25de206440d87c90fae2fd45528031806e28d40bf402f800e2964014c0371d1605fa00bc0070afa006c00a8017001200a400c803b25de013c4ee4029939a00a453040178afa006c017849f000e199c007801502ae005c8dd84f904ce2962017c007001e005424f815706d6005c0078015000a017c87e4019801e00640098038803300540218019000200ca00cc0070ad200f402480370082))) (q (ReplayFast.packedGroup 3 0x3400280131592276c01f8a5f0016000c44d8082802f0044136870f001a001400c80131592080c01f8a5f0016028c030904320de3a7a008c0130032164c0028001159218e410180170016297c01282e10021005e00280011592006402c8f50801b001400b870f001a09b200bc007000a004c5648aa3002e002c051800f00f1005e00c800514be0b8400a801b15860094008d2ef0526206c3009124801b001c009801115450016003857d00020054007800515562b3c01b800d003e005c00580a300f200843ce87cd0eea450c0168a9d086e009a010c0070002011455540178002001400a8acf0032299c00b8007000a) (q (ReplayFast.packedGroup 2 0x3c001897900ea007413687ad093e25da002c00313010006003800f000625e400a801d130200dc3d68977093e00240008007000625e4015895a8003001c0018979001e09b403a80090002261c009897f006e00d4026851327fe02a44bb40038006001400980151585000e0078019002e0974008826d0e1e) (ReplayFast.packedGroup 0 0x5400280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39639 : (runProg 6 (evenMask 217) (s39639,get4 s39639 0) p39639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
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
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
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
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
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
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h119 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s39639 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R Z7649 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5243 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1961,(R Z5784 u117 117),Z1961,Z1961⟩,⟨(R u57 Z2946 57),Z6653,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4307 u26 26) u90 90),Z7776,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R Z5355 u26 26) u90 90),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2141,Z6040,Z2141,Z2141⟩,⟨Z3228,Z6856,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z431 65),Z4779,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z5460 u117 117),Z1606,Z1606⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6320 u80 80),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3469,(R Z7295 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z775,(R (R (R Z5083 u26 26) u84 84) u90 90),Z775,Z775⟩,⟨(R Z1790 u43 43),Z5656,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2581 u52 52),(R Z6480 u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3668,Z7503,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R Z7694 u28 28),(R u65 Z29 65)⟩,⟨Z1105,Z5270,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5842,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R (R Z6700 u108 108) u119 119),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4444,(R Z7827 u108 108),(R u7 Z304 7)⟩,⟨Z1374,(R (R Z5375 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u107 Z2226 107),Z6076,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3302 126),Z6920,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4812,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2428 107),(R Z6364 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3515,(R (R Z7358 u28 28) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z849 65),(R Z5138 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5686,Z1831,Z1831⟩,⟨(R Z2638 u52 52),Z6522,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3715,Z7533,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4191 u26 26) u90 90),(R Z7727 u108 108),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R Z5299 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),Z5956,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3045 121),Z6800,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5402 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2261,Z6126,Z2261,Z2261⟩,⟨Z3337,(R Z6982 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u29 Z615 29),Z4862,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1714,Z5601,Z1714,Z1714⟩,⟨Z2455,Z6404,Z2455,Z2455⟩,⟨Z3574,(R Z7417 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5174 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z5711,Z1871,Z1871⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6558 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3763,Z7573,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4271 u26 26) u90 90),(R Z7749 u28 28),Z161⟩,⟨Z1196,(R (R Z5322 u26 26) u90 90),Z1196,Z1196⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R Z3120 u108 108),Z6833,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4716 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1560,Z5438,Z1560,Z1560⟩,⟨Z2339,Z6268,Z2339,Z2339⟩,⟨Z3384,(R Z7076 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5063 u84 84),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1752,Z5631,Z1752,Z1752⟩,⟨(R Z2504 u80 80),(R Z6436 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3632,(R (R Z7464 u80 80) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5206 u26 26) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1924,Z5746,Z1924,Z1924⟩,⟨Z2842,Z6608,Z2842,Z2842⟩,⟨Z3806,(R Z7601 u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,Z7661,(R u1 Z11 1)⟩,⟨Z1077,Z5251,Z1077,Z1077⟩,⟨(R Z1971 u118 118),(R Z5819 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2950 121),(R Z6660 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4319,Z7784,(R Z268 u14 14)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),Z6863,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4786 u26 26) u90 90),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5466,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R Z6332 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,Z7314,Z3473,Z3473⟩⟩,⟨⟨(R Z780 u14 14),(R Z5089 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1799 107),Z5662,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2586 u52 52),(R Z6494 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3677,(R Z7512 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4004,Z7705,(R u65 Z33 65)⟩,⟨(R Z1124 u118 118),Z5276,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2007 71),(R Z5849 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6742,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4473,(R (R Z7850 u108 108) u119 119),(R u7 Z315 7)⟩,⟨(R u75 Z1379 75),(R (R Z5380 u26 26) u90 90),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6084,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3306 126),(R Z6931 u119 119),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z557,Z4832,Z557,Z557⟩,⟨(R u1 Z1678 1),Z5502,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2433 107),Z6374,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3522,Z7365,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z856 65),(R Z5151 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),Z5692,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2649 116),(R Z6534 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3733,Z7539,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R Z7735 u28 28),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z5305,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R Z5970 u80 80),Z2061,Z2061⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6811,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4624,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u29 Z1461 29),(R (R Z5407 u26 26) u90 90),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2297,Z6142,Z2297,Z2297⟩,⟨Z3352,(R Z6995 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),Z4881,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,Z5606,Z1726,Z1726⟩,⟨Z2461,(R Z6412 u28 28),Z2461,Z2461⟩,⟨Z3591,(R Z7438 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z917,(R (R Z5189 u84 84) u117 117),Z917,Z917⟩,⟨Z1895,Z5716,Z1895,Z1895⟩,⟨(R Z2741 u61 61),Z6572,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3776,Z7582,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4276 u26 26) u90 90),(R Z7754 u28 28),Z166⟩,⟨(R Z1206 u56 56),(R (R Z5340 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2100 57),Z6002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6840 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z387,(R Z4753 u84 84),Z387,Z387⟩,⟨Z1585,Z5444,Z1585,Z1585⟩,⟨Z2346,(R Z6280 u108 108),Z2346,Z2346⟩,⟨Z3390,(R Z7108 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R Z5068 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6450,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7474 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z982,Z5211,Z982,Z982⟩,⟨Z1928,Z5761,Z1928,Z1928⟩,⟨(R Z2850 u56 56),Z6618,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3830,(R Z7619 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,Z7673,(R u1 Z16 1)⟩,⟨Z1086,Z5258,Z1086,Z1086⟩,⟨(R Z1976 u118 118),(R Z5828 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2954 121),(R Z6674 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4347,(R Z7791 u108 108),(R u78 Z287 78)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5365 u26 26) u90 90),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2162,Z6056,Z2162,Z2162⟩,⟨Z3260,Z6869,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4791 u26 26) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1643,Z5472,Z1643,Z1643⟩,⟨Z2403,(R (R Z6348 u80 80) u119 119),Z2403,Z2403⟩,⟨Z3498,Z7337,Z3498,Z3498⟩⟩,⟨⟨Z811,(R Z5101 u84 84),Z811,Z811⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨(R Z2611 u118 118),Z6502,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3692,Z7517,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),Z7712,(R u1 Z37 1)⟩,⟨(R Z1128 u118 118),(R Z5288 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),(R Z5864 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z6787 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),Z4487,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R (R Z5392 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2253,(R Z6098 u119 119),Z2253,Z2253⟩,⟨Z3320,(R Z6955 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),Z4839,(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R u65 Z1695 65),Z5590,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2439 107),Z6382,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3531,Z7383,Z3531,Z3531⟩⟩,⟨⟨Z877,(R Z5156 u84 84),Z877,Z877⟩,⟨(R u116 Z1850 116),Z5697,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2695 116),(R Z6544 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3741,(R Z7548 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R (R Z7740 u28 28) u119 119),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z5312,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2068 120),Z5978,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6819 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4647,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2316 u61 61),Z6238,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z687 78),Z4887,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1739,Z5611,Z1739,Z1739⟩,⟨(R Z2475 u64 64),Z6420,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,(R (R Z7448 u28 28) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z940,(R (R Z5196 u26 26) u90 90),Z940,Z940⟩,⟨Z1902,Z5731,Z1902,Z1902⟩,⟨(R u62 Z2780 62),Z6584,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3783,(R Z7590 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4288 u26 26) u90 90),(R Z7760 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨(R u120 Z1217 120),(R (R Z5345 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2119 121),Z6010,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4764 u84 84) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1597,Z5449,Z1597,Z1597⟩,⟨(R u62 Z2354 62),(R Z6298 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3417,(R Z7131 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1761,(R Z5643 u117 117),Z1761,Z1761⟩,⟨Z2530,Z6460,Z2530,Z2530⟩,⟨Z3649,(R (R Z7483 u80 80) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u29 Z1028 29),Z5221,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1934,Z5768,Z1934,Z1934⟩,⟨(R u120 Z2924 120),Z6632,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3850,(R Z7627 u108 108),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R (R Z7684 u108 108) u119 119),(R u65 Z21 65)⟩,⟨(R Z1098 u30 30),(R Z5264 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),Z5837,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z6688 u119 119),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4432,(R Z7808 u108 108),(R u78 Z291 78)⟩,⟨Z1368,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1368,Z1368⟩,⟨(R Z2185 u108 108),Z6068,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6874 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R Z1656 u80 80),Z5488,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2423 u43 43),Z6356,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z7343 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R Z5126 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,Z5680,Z1823,Z1823⟩,⟨Z2632,Z6510,Z2632,Z2632⟩,⟨Z3708,(R Z7526 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4163 u84 84),(R Z7719 u108 108),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z5293,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z5918,Z2032,Z2032⟩,⟨(R u57 Z3029 57),(R Z6796 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4523,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1439,(R (R Z5397 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2257,Z6114,Z2257,Z2257⟩,⟨Z3324,Z6973,Z3324,Z3324⟩⟩,⟨⟨(R u75 Z580 75),Z4847,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u65 Z1703 65),Z5596,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2444 107),Z6392,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3547,(R (R Z7401 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z897,(R Z5170 u84 84),Z897,Z897⟩,⟨Z1857,(R Z5704 u117 117),Z1857,Z1857⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6550 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3756,(R Z7561 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4251,(R (R Z7744 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,(R (R Z5317 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2074,Z5986,Z2074,Z2074⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6825 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4668,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5433,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2330,Z6252,Z2330,Z2330⟩,⟨Z3376,(R Z7026 u119 119),Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4903,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1746,Z5625,Z1746,Z1746⟩,⟨Z2488,Z6428,Z2488,Z2488⟩,⟨Z3616,(R Z7456 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5201 u26 26) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1920 u117 117),Z5737,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2792 62),(R Z6600 u119 119),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3789,(R Z7594 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4296 u26 26) u90 90),(R (R Z7767 u28 28) u119 119),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1228 120),(R (R Z5350 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2126 121),Z6020,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),Z6849,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4772,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1602 u93 93),Z5454,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u62 Z2365 62),(R (R Z6310 u28 28) u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,(R Z7141 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1765,(R Z5649 u117 117),Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6470,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩,⟨⟨Z1046,Z5239,Z1046,Z1046⟩,⟨Z1950,(R Z5775 u117 117),Z1950,Z1950⟩,⟨(R u57 Z2939 57),(R Z6640 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3860,(R Z7639 u108 108),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R (R Z7651 u28 28) u119 119),(R u1 Z6 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5246,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1963,(R Z5785 u117 117),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6654,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4308 u26 26) u90 90),Z7777,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5356 u26 26) u90 90),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2145,(R Z6042 u80 80),Z2145,Z2145⟩,⟨Z3231,Z6857,Z3231,Z3231⟩⟩,⟨⟨Z440,Z4782,Z440,Z440⟩,⟨Z1614,Z5462,Z1614,Z1614⟩,⟨(R u126 Z2386 126),(R Z6324 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R Z7301 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z777,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z777,Z777⟩,⟨(R Z1791 u43 43),Z5657,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2582 u52 52),Z6484,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3670,Z7505,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3979 u84 84),(R (R Z7696 u28 28) u119 119),(R u65 Z30 65)⟩,⟨Z1108,Z5271,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),(R Z6708 u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4464,(R Z7837 u108 108),(R u7 Z306 7)⟩,⟨(R u75 Z1375 75),(R (R Z5376 u26 26) u90 90),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6078,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3303 126),Z6923,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4826,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u1 Z1666 1),Z5497,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z6366,Z2429,Z2429⟩,⟨Z3517,(R Z7359 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R Z5140 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z5687,Z1833,Z1833⟩,⟨(R u116 Z2642 116),Z6524,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3725,Z7534,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4192 u26 26) u90 90),(R (R Z7729 u108 108) u119 119),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u56 56),Z5958,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6801,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4559,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1445 u84 84),(R (R Z5403 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2262,(R Z6130 u28 28),Z2262,Z2262⟩,⟨Z3339,(R Z6988 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z621 u14 14),Z4863,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1715,Z5602,Z1715,Z1715⟩,⟨Z2456,Z6406,Z2456,Z2456⟩,⟨Z3575,(R (R Z7424 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5176 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,Z5712,Z1879,Z1879⟩,⟨Z2722,(R Z6560 u28 28),Z2722,Z2722⟩,⟨Z3764,(R Z7574 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4272 u26 26) u90 90),(R (R Z7750 u28 28) u108 108),Z162⟩,⟨Z1199,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1199,Z1199⟩,⟨(R u57 Z2089 57),Z5996,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6834,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4719 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u29 Z1566 29),(R Z5439 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z5065 u84 84),Z705,Z705⟩,⟨Z1753,Z5632,Z1753,Z1753⟩,⟨(R (R Z2505 u80 80) u108 108),Z6440,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3635,(R Z7465 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z971,(R (R Z5207 u26 26) u90 90),Z971,Z971⟩,⟨Z1925,(R Z5748 u117 117),Z1925,Z1925⟩,⟨Z2843,Z6610,Z2843,Z2843⟩,⟨Z3823,Z7606,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7663 u108 108),(R u1 Z13 1)⟩,⟨Z1079,(R Z5254 u117 117),Z1079,Z1079⟩,⟨(R Z1973 u118 118),Z5821,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2951 121),Z6664,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4324,(R Z7787 u108 108),(R Z269 u14 14)⟩,⟨Z1341,(R (R Z5361 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2157,Z6050,Z2157,Z2157⟩,⟨(R (R Z3235 u61 61) u64 64),Z6864,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4787 u26 26) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1634,Z5467,Z1634,Z1634⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z6334 u80 80) u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3475,(R Z7316 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R Z781 u14 14),(R Z5092 u84 84),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u107 Z1805 107),Z5664,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2589 116),(R Z6496 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3689,Z7514,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4024,Z7706,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1125 u118 118),Z5285,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2010 71),Z5852,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4475,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u75 Z1381 75),(R (R Z5381 u26 26) u90 90),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z6086 u108 108),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3317,(R Z6940 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z559,(R Z4834 u117 117),Z559,Z559⟩,⟨(R u65 Z1689 65),(R Z5505 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2434 107),Z6376,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,(R Z7366 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z859,(R Z5152 u84 84),Z859,Z859⟩,⟨Z1845,Z5693,Z1845,Z1845⟩,⟨(R Z2665 u119 119),(R Z6536 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3735,Z7541,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,(R Z7736 u28 28),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z5306,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2062 120),(R Z5972 u80 80),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3057 121),Z6812,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u29 Z1464 29),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2304,(R Z6154 u108 108),Z2304,Z2304⟩,⟨Z3353,(R Z6996 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z683 78),Z4882,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1729,Z5607,Z1729,Z1729⟩,⟨Z2463,Z6414,Z2463,Z2463⟩,⟨Z3593,(R (R Z7444 u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨Z924,(R Z5192 u84 84),Z924,Z924⟩,⟨Z1897,Z5725,Z1897,Z1897⟩,⟨(R Z2743 u61 61),Z6576,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3778,(R Z7584 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4281 u26 26) u90 90),(R (R Z7755 u28 28) u108 108),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1207 u56 56),(R (R Z5341 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6004,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6841 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4755 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1586,Z5446,Z1586,Z1586⟩,⟨Z2347,Z6284,Z2347,Z2347⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5069 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5637,Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R (R Z7475 u80 80) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5215,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1929,Z5763,Z1929,Z1929⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6620,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3833,Z7620,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R Z7674 u108 108),(R u1 Z17 1)⟩,⟨Z1088,Z5260,Z1088,Z1088⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6678,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4364,Z7798,(R u78 Z288 78)⟩,⟨(R Z1363 u28 28),(R (R Z5366 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨(R Z3261 u119 119),(R Z6870 u108 108),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4792 u26 26) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1653 u80 80),Z5482,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2404,Z6350,Z2404,Z2404⟩,⟨Z3500,Z7338,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z5117 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5668 u117 117),Z1819,Z1819⟩,⟨Z2613,Z6504,Z2613,Z2613⟩,⟨Z3694,(R Z7518 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4127 u26 26) u84 84) u90 90),Z7713,(R u1 Z38 1)⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z5865 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),(R Z6788 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4488,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1426,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1426,Z1426⟩,⟨Z2254,(R Z6100 u119 119),Z2254,Z2254⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z572 u28 28),Z4842,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1698 65),Z5591,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2440 107),Z6384,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3534,(R Z7384 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z883,(R Z5166 u84 84),Z883,Z883⟩,⟨Z1851,(R Z5698 u117 117),Z1851,Z1851⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6545 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3750,Z7552,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4229,(R Z7741 u28 28),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2070 120),Z5980,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3071,Z6821,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4648,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R Z5414 u26 26) u90 90) u117 117),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2318 u61 61),Z6240,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z695 78),Z4893,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1740,(R Z5613 u117 117),Z1740,Z1740⟩,⟨(R Z2477 u64 64),Z6424,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z942,(R (R Z5197 u26 26) u90 90),Z942,Z942⟩,⟨Z1908,Z5732,Z1908,Z1908⟩,⟨(R u62 Z2781 62),(R Z6586 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3784,(R Z7591 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4291 u26 26) u90 90),(R (R Z7762 u28 28) u119 119),(R (R Z192 u67 67) u84 84)⟩,⟨Z1222,(R (R Z5346 u26 26) u90 90),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6012,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),(R Z6845 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4767 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1598,(R Z5450 u117 117),Z1598,Z1598⟩,⟨(R u62 Z2356 62),(R Z6300 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3434,(R (R Z7133 u28 28) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,Z5645,Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z6462,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7489,Z3651,Z3651⟩⟩,⟨⟨(R u29 Z1032 29),Z5235,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1937,Z5769,Z1937,Z1937⟩,⟨(R u120 (R (R Z2928 u118 118) u119 119) 120),Z6634,(R u120 (R (R Z2928 u118 118) u119 119) 120),(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩,⟨Z3854,(R (R Z7629 u108 108) u119 119),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R Z7688 u28 28),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),Z5266,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),(R Z6690 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4437,(R Z7812 u108 108),(R u78 Z293 78)⟩,⟨(R u75 Z1370 75),(R (R Z5371 u26 26) u90 90),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2186 u108 108),Z6070,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3293 126),(R Z6877 u119 119),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u75 Z525 75),(R (R Z4797 u26 26) u90 90),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R Z1657 u80 80),Z5489,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2425,Z6358,Z2425,Z2425⟩,⟨Z3506,Z7347,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5134 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z5681,Z1825,Z1825⟩,⟨(R Z2634 u52 52),Z6512,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,(R (R Z7527 u28 28) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4171 u84 84),Z7720,(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z5294 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,Z5942,Z2035,Z2035⟩,⟨(R u57 Z3031 57),Z6797,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4524,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5398 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2258,Z6116,Z2258,Z2258⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩,⟨⟨Z586,Z4848,Z586,Z586⟩,⟨(R u65 Z1704 65),Z5597,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2446 107),(R Z6398 u119 119),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3548,(R Z7402 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z909,(R Z5171 u84 84),Z909,Z909⟩,⟨(R u116 Z1860 116),Z5707,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6552 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3759,(R Z7568 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4255 u26 26) u90 90),(R Z7745 u28 28),Z141⟩,⟨Z1187,(R (R Z5319 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u120 Z2075 120),Z5988,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6829 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4671,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,Z5435,Z1553,Z1553⟩,⟨Z2332,(R Z6256 u28 28),Z2332,Z2332⟩,⟨Z3378,(R Z7027 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1749,Z5626,Z1749,Z1749⟩,⟨(R Z2501 u108 108),Z6430,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3618,(R (R Z7457 u80 80) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5202 u26 26) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1921 u117 117),(R Z5739 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,Z6602,Z2836,Z2836⟩,⟨Z3801,(R (R Z7596 u28 28) u119 119),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4297 u26 26) u90 90) u117 117),Z7769,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5351 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),(R Z6026 u119 119),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),Z6850,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4774,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1603 u93 93),Z5456,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2377 126),(R (R Z6312 u28 28) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7146,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z5652,Z1771,Z1771⟩,⟨(R Z2556 u117 117),Z6472,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,Z7495,Z3663,Z3663⟩⟩,⟨⟨Z1050,Z5240,Z1050,Z1050⟩,⟨Z1951,Z5777,Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z6642,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3861,(R Z7643 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,Z7654,(R u1 Z7 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5247,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1965,Z5788,Z1965,Z1965⟩,⟨(R (R u57 Z2948 57) u61 61),Z6656,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4311 u26 26) u90 90),Z7782,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5357 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2147,(R Z6044 u80 80),Z2147,Z2147⟩,⟨(R (R Z3232 u61 61) u64 64),Z6858,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4783,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5463,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6328 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7310 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z778,(R (R (R Z5086 u26 26) u84 84) u90 90),Z778,Z778⟩,⟨(R u107 Z1793 107),(R Z5659 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2584 u52 52),(R Z6490 u119 119),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3672,Z7506,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3983,Z7699,(R u65 Z31 65)⟩,⟨Z1113,(R Z5273 u117 117),Z1113,Z1113⟩,⟨(R u7 Z1996 7),Z5846,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6725,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4467,(R Z7843 u108 108),(R u7 Z308 7)⟩,⟨(R u75 Z1377 75),(R (R Z5377 u26 26) u90 90),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6080,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6926,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4828,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u1 Z1672 1),Z5498,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,Z6368,Z2430,Z2430⟩,⟨Z3519,(R (R Z7361 u28 28) u119 119),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R Z5142 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R Z5689 u117 117),Z1836,Z1836⟩,⟨(R u116 Z2643 116),(R Z6530 u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3727,(R Z7535 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R Z7733 u28 28),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z5302,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u56 56),Z5960,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3048 121),(R Z6802 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,Z4587,Z334,Z334⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),Z6134,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3341,(R Z6992 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z629 78),(R Z4864 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨Z2458,Z6408,Z2458,Z2458⟩,⟨Z3579,(R Z7428 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R Z915 u90 90),(R Z5177 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,(R Z5713 u117 117),Z1893,Z1893⟩,⟨Z2735,(R (R Z6566 u28 28) u119 119),Z2735,Z2735⟩,⟨Z3765,(R Z7578 u28 28),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4273 u26 26) u90 90),(R Z7751 u28 28),Z163⟩,⟨Z1203,(R (R Z5325 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u57 Z2091 57),Z5998,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4751 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1572,Z5441,Z1572,Z1572⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z5066 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,Z5633,Z1755,Z1755⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6446 u119 119),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3637,(R Z7469 u80 80),Z3637,Z3637⟩⟩,⟨⟨Z973,Z5209,Z973,Z973⟩,⟨Z1926,(R Z5749 u117 117),Z1926,Z1926⟩,⟨(R Z2848 u56 56),(R Z6614 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,Z7612,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,Z7667,(R u1 Z14 1)⟩,⟨Z1080,Z5256,Z1080,Z1080⟩,⟨(R Z1974 u118 118),Z5822,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2952 121),(R Z6670 u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z270,Z4332,Z7788,Z270⟩,⟨Z1352,(R (R Z5362 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2159,Z6052,Z2159,Z2159⟩,⟨(R Z3258 u119 119),(R Z6865 u108 108),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4788 u26 26) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1637,Z5468,Z1637,Z1637⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6338 u80 80),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3489,(R Z7322 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z782 u14 14),(R Z5094 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u107 Z1808 107),Z5665,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2590 116),Z6498,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3690,Z7515,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R Z4121 u84 84),Z7707,Z35⟩,⟨(R Z1126 u118 118),Z5286,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2012 71),Z5856,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6783 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4476,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u75 Z1384 75),(R (R Z5390 u26 26) u90 90),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6090,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3318,(R Z6949 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z561,Z4836,Z561,Z561⟩,⟨(R u65 Z1692 65),Z5508,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2437,Z6378,Z2437,Z2437⟩,⟨Z3525,Z7371,Z3525,Z3525⟩⟩,⟨⟨Z864,(R (R Z5153 u84 84) u117 117),Z864,Z864⟩,⟨(R u116 Z1847 116),(R Z5694 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6538 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3737,(R Z7542 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,(R (R Z7737 u28 28) u108 108),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R Z5308 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2064 120),Z5974,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6813,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4628,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z5410 u26 26) u90 90),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2310,(R Z6168 u119 119),Z2310,Z2310⟩,⟨Z3355,(R (R Z6997 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z684 78),Z4883,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1734,Z5609,Z1734,Z1734⟩,⟨Z2469,Z6416,Z2469,Z2469⟩,⟨Z3594,(R (R Z7446 u28 28) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z926,(R (R Z5193 u26 26) u90 90),Z926,Z926⟩,⟨Z1898,(R Z5728 u117 117),Z1898,Z1898⟩,⟨(R Z2744 u61 61),Z6577,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3780,(R Z7588 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4283 u26 26) u90 90),(R (R Z7758 u28 28) u119 119),(R Z189 u67 67)⟩,⟨Z1210,(R (R Z5342 u26 26) u90 90),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z6006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),(R Z6842 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4756 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1588,Z5447,Z1588,Z1588⟩,⟨Z2348,(R Z6292 u119 119),Z2348,Z2348⟩,⟨Z3413,(R Z7114 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R Z5071 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R Z5639 u117 117),Z1759,Z1759⟩,⟨(R u57 Z2518 57),(R Z6454 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7476 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5218 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1930,Z5766,Z1930,Z1930⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6626 u119 119),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3835,(R Z7622 u119 119),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R Z7678 u108 108),(R u1 Z18 1)⟩,⟨Z1089,Z5261,Z1089,Z1089⟩,⟨(R u7 Z1981 7),Z5831,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6680,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,Z4367,(R Z7799 u108 108),Z289⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5367 u26 26) u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2180,Z6060,Z2180,Z2180⟩,⟨(R Z3263 u119 119),Z6871,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4793 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1654,Z5486,Z1654,Z1654⟩,⟨Z2409,Z6352,Z2409,Z2409⟩,⟨Z3501,(R Z7339 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R Z5119 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z5670,Z1820,Z1820⟩,⟨Z2626,Z6506,Z2626,Z2626⟩,⟨Z3696,(R Z7522 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7714 u108 108),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),Z5291,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u119 119),(R Z5871 u117 117),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z3020 57),(R (R Z6789 u80 80) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4508,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1427,(R (R Z5395 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2255,Z6108,Z2255,Z2255⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩,⟨⟨(R u75 Z574 75),Z4843,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u65 Z1700 65),Z5592,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,(R Z6386 u108 108),Z2441,Z2441⟩,⟨Z3545,Z7385,Z3545,Z3545⟩⟩,⟨⟨Z887,(R Z5167 u84 84),Z887,Z887⟩,⟨(R u116 Z1854 116),Z5701,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6546 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3752,(R Z7556 u119 119),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4240 u117 117),(R Z7742 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1177 u119 119),(R (R Z5315 u26 26) u90 90),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u120 Z2072 120),Z5982,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6822,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4652,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1541 126),(R (R Z5417 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2319 u61 61),Z6244,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3373,(R Z7018 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z696 78),Z4897,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1743,Z5615,Z1743,Z1743⟩,⟨(R Z2480 u64 64),Z6425,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3614,(R (R (R Z7452 u28 28) u80 80) u119 119),Z3614,Z3614⟩⟩,⟨⟨Z943,(R (R Z5198 u26 26) u90 90),Z943,Z943⟩,⟨(R Z1918 u117 117),(R Z5734 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u62 Z2789 62),(R Z6588 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,(R Z7592 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4292 u26 26) u90 90),(R (R Z7763 u28 28) u108 108),Z194⟩,⟨(R u120 Z1223 120),(R (R Z5347 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6014 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),(R (R Z6847 u28 28) u119 119),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4768 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u93 93),Z5452,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2360 62),(R Z6304 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,Z7139,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,Z5646,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6464,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,(R Z7491 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u29 Z1038 29),Z5236,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1945,Z5772,Z1945,Z1945⟩,⟨(R u57 Z2933 57),Z6636,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3858,(R Z7633 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7691 u28 28),(R u65 Z23 65)⟩,⟨(R Z1102 u30 30),Z5267,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5839 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z6692 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4439,(R Z7823 u108 108),Z296⟩,⟨Z1372,(R (R Z5372 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2187,Z6072,Z2187,Z2187⟩,⟨(R u126 Z3294 126),(R Z6878 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z4798 u26 26) u90 90),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R Z1658 u80 80),Z5492,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2426 u43 43),Z6360,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3509,(R Z7353 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z845 65),(R Z5136 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5683 u117 117),Z1827,Z1827⟩,⟨(R Z2635 u52 52),Z6516,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,(R Z7528 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4184 u84 84),(R Z7722 u119 119),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z5296,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,(R Z5950 u119 119),Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z6798,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4528,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2259,Z6118,Z2259,Z2259⟩,⟨Z3328,(R Z6978 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4857,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1706,Z5598,Z1706,Z1706⟩,⟨Z2451,(R Z6400 u119 119),Z2451,Z2451⟩,⟨Z3550,(R Z7405 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5172 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1863 116),Z5709,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2706 116),(R (R Z6554 u28 28) u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3760,Z7570,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4263 u26 26) u90 90),(R (R Z7747 u28 28) u119 119),Z157⟩,⟨Z1193,(R (R Z5320 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u120 Z2076 120),(R Z5990 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u116 Z3106 116),Z6831,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4691,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u29 Z1554 29),Z5436,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2334,Z6260,Z2334,Z2334⟩,⟨Z3380,(R (R Z7033 u108 108) u119 119),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5060 u84 84),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1750,Z5627,Z1750,Z1750⟩,⟨(R (R Z2502 u80 80) u108 108),Z6432,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3619,(R Z7458 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5203 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1922 u117 117),Z5741,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,Z6604,Z2837,Z2837⟩,⟨Z3803,Z7599,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4299 u26 26) u90 90) u117 117),Z7770,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R (R Z5352 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2136,(R Z6028 u119 119),Z2136,Z2136⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6851,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4777,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1604,Z5457,Z1604,Z1604⟩,⟨(R u126 Z2380 126),(R Z6316 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7158,Z3445,Z3445⟩⟩,⟨⟨Z764,(R (R (R Z5081 u26 26) u84 84) u90 90),Z764,Z764⟩,⟨(R Z1787 u43 43),Z5653,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,Z6474,Z2560,Z2560⟩,⟨Z3665,(R Z7497 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R Z1070 u93 93),Z5241,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1954,Z5778,Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z6644,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3862,(R Z7646 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,Z7660,(R u1 Z9 1)⟩,⟨Z1076,Z5248,Z1076,Z1076⟩,⟨Z1968,Z5818,Z1968,Z1968⟩,⟨(R u121 Z2949 121),(R Z6658 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,(R (R Z4312 u26 26) u90 90),(R Z7783 u108 108),Z247⟩,⟨(R u121 Z1277 121),(R (R Z5358 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2149,Z6046,Z2149,Z2149⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6859 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4784 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5465,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6330 u80 80),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3472,Z7311,Z3472,Z3472⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1796 107),Z5661,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2585,(R Z6492 u119 119),Z2585,Z2585⟩,⟨Z3675,(R Z7508 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3988 u26 26) u90 90),Z7700,(R u65 Z32 65)⟩,⟨Z1114,Z5275,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5848 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6727 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4472,(R (R Z7845 u108 108) u119 119),(R u7 Z314 7)⟩,⟨Z1378,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1378,Z1378⟩,⟨(R u107 Z2232 107),Z6082,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6929,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z546,Z4831,Z546,Z546⟩,⟨(R u1 Z1677 1),Z5501,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2432 107),Z6370,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,Z7364,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),(R Z5146 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u52 52),Z5691,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2647 116),(R Z6532 u119 119),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3729,(R Z7538 u119 119),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4207,(R Z7734 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R Z5303 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2059 120),Z5968,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3055 121),(R Z6808 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4623,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1459 29),(R (R Z5406 u26 26) u90 90),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3351,(R Z6993 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z632 78),Z4866,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1724,(R Z5604 u117 117),Z1724,Z1724⟩,⟨Z2459,(R Z6410 u28 28),Z2459,Z2459⟩,⟨Z3589,(R (R Z7430 u80 80) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5188 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,Z5715,Z1894,Z1894⟩,⟨(R Z2740 u61 61),(R (R Z6568 u28 28) u119 119),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3775,Z7581,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4275 u26 26) u90 90),(R (R Z7753 u28 28) u119 119),Z164⟩,⟨(R Z1205 u56 56),(R (R Z5326 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2093 57),Z6000,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3191 62),(R Z6839 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1584,Z5443,Z1584,Z1584⟩,⟨Z2345,Z6276,Z2345,Z2345⟩,⟨Z3388,Z7101,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),(R Z5067 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R Z5634 u117 117),Z1756,Z1756⟩,⟨Z2507,(R Z6448 u119 119),Z2507,Z2507⟩,⟨Z3641,(R (R Z7470 u80 80) u108 108),Z3641,Z3641⟩⟩,⟨⟨Z976,Z5210,Z976,Z976⟩,⟨Z1927,Z5752,Z1927,Z1927⟩,⟨(R Z2849 u56 56),(R Z6616 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3825,Z7618,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R Z7669 u108 108),(R u1 Z15 1)⟩,⟨Z1082,Z5257,Z1082,Z1082⟩,⟨(R Z1975 u118 118),Z5823,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2953 121),(R Z6672 u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4344,(R Z7790 u119 119),(R Z271 u14 14)⟩,⟨Z1359,(R (R Z5363 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2161,Z6054,Z2161,Z2161⟩,⟨(R Z3259 u119 119),(R Z6868 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4789 u26 26) u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1641,Z5471,Z1641,Z1641⟩,⟨Z2401,(R Z6340 u80 80),Z2401,Z2401⟩,⟨Z3491,Z7326,Z3491,Z3491⟩⟩,⟨⟨Z783,(R Z5100 u84 84),Z783,Z783⟩,⟨(R Z1814 u67 67),Z5666,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 Z2602 116),Z6500,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3691,Z7516,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4123 u84 84),(R Z7708 u108 108),(R u1 Z36 1)⟩,⟨(R Z1127 u118 118),Z5287,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),(R Z5858 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6786 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4485,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u75 Z1386 75),(R (R Z5391 u26 26) u90 90),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6092,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3319,Z6952,Z3319,Z3319⟩⟩,⟨⟨Z564,Z4837,Z564,Z564⟩,⟨(R u65 Z1694 65),Z5588,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2438 107),Z6380,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3528,Z7377,Z3528,Z3528⟩⟩,⟨⟨Z871,(R Z5155 u84 84),Z871,Z871⟩,⟨Z1848,Z5696,Z1848,Z1848⟩,⟨(R u116 Z2694 116),(R Z6542 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3739,Z7547,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R Z7738 u28 28),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R Z5309 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,Z5976,Z2067,Z2067⟩,⟨(R u121 Z3059 121),(R Z6814 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4636 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z5411 u26 26) u90 90),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2313,(R Z6236 u80 80),Z2313,Z2313⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z686 78),Z4884,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1735,Z5610,Z1735,Z1735⟩,⟨Z2472,Z6418,Z2472,Z2472⟩,⟨Z3595,(R (R Z7447 u28 28) u80 80),Z3595,Z3595⟩⟩,⟨⟨Z938,(R (R Z5195 u26 26) u90 90),Z938,Z938⟩,⟨Z1899,Z5730,Z1899,Z1899⟩,⟨(R u62 Z2777 62),Z6580,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3782,(R Z7589 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4284 u26 26) u90 90),(R (R Z7759 u28 28) u108 108),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1212 120),(R (R Z5344 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),Z6008,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),(R Z6843 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4757 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1589,Z5448,Z1589,Z1589⟩,⟨(R u62 Z2351 62),(R Z6294 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,Z7122,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z5072 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,Z5642,Z1760,Z1760⟩,⟨(R u57 Z2521 57),(R Z6456 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,(R (R Z7479 u80 80) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z1023,Z5220,Z1023,Z1023⟩,⟨Z1931,Z5767,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6628 u119 119),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3839,(R Z7623 u108 108),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7682 u108 108),(R u65 Z20 65)⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨(R u7 Z1984 7),(R Z5834 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),(R Z6686 u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4424,Z7803,(R u78 Z290 78)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R Z5368 u26 26) u90 90),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R Z2183 u108 108),(R Z6062 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3291 126),(R Z6873 u119 119),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u75 Z522 75),(R (R Z4794 u26 26) u90 90),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R Z1655 u80 80),Z5487,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2417,Z6354,Z2417,Z2417⟩,⟨Z3503,Z7340,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),(R Z5120 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨Z2631,Z6508,Z2631,Z2631⟩,⟨Z3707,(R Z7525 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4161 u84 84),Z7718,(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z5890,Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4511,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1430,(R (R Z5396 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2256,(R Z6112 u80 80),Z2256,Z2256⟩,⟨Z3323,(R Z6972 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u75 Z575 75),(R Z4845 u117 117),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u65 Z1701 65),Z5593,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2443,Z6390,Z2443,Z2443⟩,⟨Z3546,(R Z7388 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5168 u84 84) u117 117),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u116 Z1856 116),(R Z5703 u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2700 116),(R Z6548 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3754,(R Z7557 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R Z7743 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R Z5316 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u120 Z2073 120),Z5984,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6823,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4659 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5431,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2320 u61 61),Z6248,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3375,Z7022,Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4899 u117 117),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1744,Z5616,Z1744,Z1744⟩,⟨Z2482,Z6426,Z2482,Z2482⟩,⟨Z3615,(R Z7455 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z958,(R (R Z5200 u26 26) u90 90),Z958,Z958⟩,⟨Z1919,Z5736,Z1919,Z1919⟩,⟨(R u62 Z2790 62),Z6592,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3787,(R (R Z7593 u28 28) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4295 u26 26) u90 90),(R (R (R Z7765 u28 28) u108 108) u119 119),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1224 120),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6016 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),Z6848,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4771,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1601 u93 93),Z5453,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u62 Z2362 62),(R Z6308 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3439,Z7140,Z3439,Z3439⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1764,(R Z5648 u117 117),Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z6468,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,Z7492,Z3658,Z3658⟩⟩,⟨⟨(R u29 Z1041 29),Z5237,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1949,Z5773,Z1949,Z1949⟩,⟨(R u57 Z2936 57),(R Z6638 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3859,Z7637,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R (R Z7693 u28 28) u108 108),(R u65 Z28 65)⟩,⟨Z1103,Z5269,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R (R Z6698 u108 108) u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4443,(R Z7826 u119 119),(R u7 Z302 7)⟩,⟨(R u75 Z1373 75),(R (R Z5374 u26 26) u90 90),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2188 u108 108),Z6074,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6880 u108 108) u119 119),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4800,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1659,Z5493,Z1659,Z1659⟩,⟨(R Z2427 u43 43),(R Z6362 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3510,(R Z7356 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z847 65),(R Z5137 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,Z5685,Z1829,Z1829⟩,⟨(R Z2636 u52 52),(R Z6518 u108 108),(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3713,(R (R Z7530 u28 28) u119 119),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4187 u84 84),(R Z7723 u108 108),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),Z5297,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z5954,Z2052,Z2052⟩,⟨(R Z3043 u43 43),Z6799,(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4540 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1443 u90 90),(R (R Z5401 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2260,Z6124,Z2260,Z2260⟩,⟨Z3333,Z6979,Z3333,Z3333⟩⟩,⟨⟨Z599,Z4861,Z599,Z599⟩,⟨Z1712,Z5600,Z1712,Z1712⟩,⟨Z2454,Z6402,Z2454,Z2454⟩,⟨Z3572,(R (R Z7413 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5173 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1866 u108 108),Z5710,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6556 u28 28) u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3762,Z7572,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4269 u26 26) u90 90),(R Z7748 u28 28),Z158⟩,⟨Z1194,(R (R Z5321 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2078,(R Z5992 u28 28),Z2078,Z2078⟩,⟨(R u116 Z3115 116),Z6832,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4707,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u29 Z1557 29),Z5437,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2336,Z6264,Z2336,Z2336⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z703 78),(R Z5062 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1751,Z5630,Z1751,Z1751⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6434 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3620,(R Z7462 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5204 u26 26) u90 90) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1923 u117 117),Z5742,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,Z6606,Z2839,Z2839⟩,⟨Z3805,Z7600,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4300 u26 26) u90 90) u117 117),Z7771,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5353 u26 26) u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2140,Z6030,Z2140,Z2140⟩,⟨Z3211,(R Z6852 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),Z4778,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1605 u93 93),Z5458,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2382 126),(R Z6318 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,(R Z7159 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z768,(R (R (R Z5082 u26 26) u84 84) u90 90),Z768,Z768⟩,⟨Z1788,Z5655,Z1788,Z1788⟩,⟨Z2566,Z6476,Z2566,Z2566⟩,⟨Z3666,(R Z7502 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R Z1072 u117 117),Z5242,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,Z5782,Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6652 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3863,(R (R Z7648 u28 28) u108 108),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39639 ok39639)
